package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

/** Constructor specification within a registered algebraic datatype sort. */
class DatatypeConstructorSpec(
    /** Constructor symbol name. */
    val name: String,
    /** Field sort identifiers in declaration order. */
    val fieldSorts: IntArray,
    /** Selector symbol names corresponding 1-to-1 with [fieldSorts]. */
    val selectorNames: List<String>,
) {
    init {
        require(fieldSorts.size == selectorNames.size) {
            "constructor '$name' field count (${fieldSorts.size}) differs from selector count (${selectorNames.size})"
        }
    }
}

/** Snapshot of constructor and selector applications captured at a satisfying leaf. */
class DatatypeModelSnapshot internal constructor(
    private val repConstructorApp: MutableIntObjectMap<ConstructorAppRecord>,
    /** All recorded selector applications `(resultNode, sortId, ctorIndex, fieldIndex, argNode)`. */
    internal val selectorApplications: List<SelectorAppRecord>,
) {
    /** Constructor application representative `(ctorIndex, argNodes)` for E-class [representative], or `null`. */
    internal fun constructorForRep(representative: Int): ConstructorAppRecord? = repConstructorApp[representative]
}

internal data class ConstructorAppRecord(
    val term: Int,
    val sortId: Int,
    val ctorIndex: Int,
    val args: IntArray,
)

internal data class SelectorAppRecord(
    val term: Int,
    val sortId: Int,
    val ctorIndex: Int,
    val fieldIndex: Int,
    val arg: Int,
)

/**
 * Live CDCL(T) algebraic datatype theory [SearchComponent] layered over [CongruenceClosureComponent].
 *
 * Implements the Barrett-Shikanian-Tinelli (2007) decision procedure via permanent dynamic lemmas on
 * [SearchContext.addLemma]: constructor clash, constructor injectivity, on-demand iterative acyclicity
 * (occurs check) with minimal proof-forest conflict clauses, selector projection with total
 * uninterpreted wrong-constructor selectors, tester exhaustiveness/mutual-exclusion/congruence, and
 * constructor collapse with exact finite-datatype cardinalities.
 *
 * @param cc Backing congruence-closure component owning datatype and field terms.
 * @param equalityLiteralProvider Supplies canonical equality literals (for example from
 *   [EqualitySharingComponent.equalityLiteral] when fields are shared with arithmetic).
 * @param onNewTerm Optional callback notified whenever collapse or constructor registration creates a
 *   fresh term of a given sort.
 * @param isFiniteNonDatatypeSort Predicate reporting whether a non-datatype sort has finite domain
 *   cardinality (for example `Bool`, or an `Array` whose index and element sorts are both finite).
 */
class DatatypeTheoryComponent(
    private val cc: CongruenceClosureComponent,
    private val equalityLiteralProvider: (SearchContext, Int, Int) -> Int? = { ctx, a, b ->
        cc.equalityLiteral(ctx, a, b)
    },
    private val onNewTerm: ((term: Int, sort: Int) -> Unit)? = null,
    private val isFiniteNonDatatypeSort: (sort: Int) -> Boolean = { false },
) : SearchComponent {
    private var arrays: ArrayTheoryComponent? = null

    internal fun attachArrays(arrayTheory: ArrayTheoryComponent) {
        arrays = arrayTheory
        recursiveCache.clear()
    }
    private val sorts = MutableIntObjectMap<DatatypeSortSpec>()
    private val recursiveCache = MutableIntIntMap()

    private val constructorApps = ArrayList<ConstructorAppRecord>()
    private val constructorAppByTerm = MutableIntObjectMap<ConstructorAppRecord>()
    private val selectorApps = ArrayList<SelectorAppRecord>()
    private val selectorIntern = MutableLongIntMap()

    private val trackedTerms = ArrayList<TrackedTerm>()
    private val trackedTermIndex = MutableIntIntMap()

    // Per-term array of allocated tester literals (length = constructor count, -1 if unallocated).
    private val termTesters = MutableIntObjectMap<IntArray>()
    private val termsWithTesters = IntArrayList()
    private val exhaustivenessEmitted = IntHashSet()

    private var nextDistinctGroup = INITIAL_DISTINCT_GROUP

    /**
     * Register a mutually declared group of well-founded algebraic datatype sorts.
     *
     * Each entry pairs a unique `sortId` with its non-empty constructor list.
     */
    fun registerDatatypeGroup(group: List<Pair<Int, List<DatatypeConstructorSpec>>>) {
        require(group.isNotEmpty()) { "datatype group must not be empty" }
        val groupIds = IntHashSet(group.size)
        for ((sortId, ctors) in group) {
            require(sorts[sortId] == null) { "datatype sort $sortId is already registered" }
            require(ctors.isNotEmpty()) { "datatype sort $sortId must have at least one constructor" }
            require(groupIds.add(sortId)) { "duplicate datatype sort $sortId in group" }
        }
        // Verify inductive well-foundedness via least fixpoint over the group.
        val founded = IntHashSet(group.size)
        var progress = true
        while (progress) {
            progress = false
            for ((sortId, ctors) in group) {
                if (sortId in founded) continue
                val hasBase = ctors.any { ctor ->
                    ctor.fieldSorts.all { fieldSort ->
                        val target = unwrapArrayElementSort(fieldSort)
                        target !in groupIds || target in founded
                    }
                }
                if (hasBase) {
                    founded.add(sortId)
                    progress = true
                }
            }
        }
        require(founded.size == groupIds.size) { "datatype group is not well founded" }

        for ((sortId, ctors) in group) {
            val distinctGroup = nextDistinctGroup++
            val ctorSymbols = IntArray(ctors.size)
            val nullaryNodes = IntArray(ctors.size) { -1 }
            val selectorSymbols = Array(ctors.size) { c ->
                IntArray(ctors[c].fieldSorts.size) { cc.addFunctionSymbol() }
            }
            for (c in ctors.indices) {
                if (ctors[c].fieldSorts.isEmpty()) {
                    val node = cc.addConstant(sort = sortId)
                    cc.markDistinctConstant(node, distinctGroup)
                    ctorSymbols[c] = node
                    nullaryNodes[c] = node
                } else {
                    ctorSymbols[c] = cc.addFunctionSymbol()
                }
            }
            val spec = DatatypeSortSpec(
                sortId = sortId,
                constructors = ctors.toList(),
                ctorSymbols = ctorSymbols,
                nullaryNodes = nullaryNodes,
                selectorSymbols = selectorSymbols,
            )
            sorts.put(sortId, spec)
            for (c in ctors.indices) {
                val node = nullaryNodes[c]
                if (node >= 0) {
                    val record = ConstructorAppRecord(node, sortId, c, IntArray(0))
                    constructorApps.add(record)
                    constructorAppByTerm.put(node, record)
                }
            }
        }
        recursiveCache.clear()
    }

    /** True when [sortId] has been registered as an algebraic datatype sort. */
    fun isDatatypeSort(sortId: Int): Boolean = sorts[sortId] != null

    /** True when [sortId] can reach itself through constructor field sorts. */
    fun isRecursiveSort(sortId: Int): Boolean {
        if (sorts[sortId] == null) return false
        val cached = recursiveCache.getOrDefault(sortId, -1)
        if (cached >= 0) return cached == 1
        val visited = IntHashSet()
        val stack = IntArrayList()
        stack.add(sortId)
        while (stack.size > 0) {
            val cur = stack[stack.size - 1]
            stack.truncateTo(stack.size - 1)
            val spec = sorts[cur] ?: continue
            for (ctor in spec.constructors) {
                for (fSort in ctor.fieldSorts) {
                    val target = unwrapArrayElementSort(fSort)
                    if (target == sortId) {
                        recursiveCache.put(sortId, 1)
                        return true
                    }
                    if (sorts[target] != null && visited.add(target)) stack.add(target)
                }
            }
        }
        recursiveCache.put(sortId, 0)
        return false
    }

    /** True when [sortId] is a non-recursive datatype sort whose fields all have finite sorts. */
    fun isFiniteSort(sortId: Int): Boolean {
        if (sorts[sortId] == null) return isFiniteNonDatatypeSort(sortId)
        if (isRecursiveSort(sortId)) return false
        val visited = IntHashSet()
        val stack = IntArrayList()
        visited.add(sortId)
        stack.add(sortId)
        while (stack.size > 0) {
            val cur = stack[stack.size - 1]
            stack.truncateTo(stack.size - 1)
            val spec = sorts[cur] ?: continue
            if (isRecursiveSort(cur)) return false
            for (ctor in spec.constructors) {
                for (fSort in ctor.fieldSorts) {
                    if (sorts[fSort] != null) {
                        if (visited.add(fSort)) stack.add(fSort)
                    } else if (!isFiniteNonDatatypeSort(fSort)) {
                        return false
                    }
                }
            }
        }
        return true
    }

    /**
     * Register [term] of datatype sort [sortId] for tester splitting and collapse reasoning.
     *
     * User-originated terms and terms of non-recursive datatype sorts participate in tester
     * splitting; collapse-synthesized terms of recursive sorts do not split on their own so
     * collapse always terminates.
     */
    fun registerTerm(term: Int, sortId: Int, userTerm: Boolean = true) {
        val spec = sorts[sortId] ?: return
        val existingIdx = trackedTermIndex.getOrDefault(term, -1)
        val shouldSplit = userTerm || !isRecursiveSort(spec.sortId)
        if (existingIdx >= 0) {
            if (shouldSplit) trackedTerms[existingIdx].needsSplit = true
            return
        }
        trackedTermIndex.put(term, trackedTerms.size)
        trackedTerms.add(TrackedTerm(term = term, sortId = sortId, needsSplit = shouldSplit))
    }

    private fun specWithConstructor(sortId: Int, ctorIndex: Int): DatatypeSortSpec {
        val spec = sorts[sortId] ?: error("unregistered datatype sort $sortId")
        require(ctorIndex in spec.constructors.indices) {
            "constructor index $ctorIndex out of bounds for datatype sort $sortId"
        }
        return spec
    }

    /** Intern constructor application `C(args...)` in [cc] and return its term id. */
    fun addConstructor(sortId: Int, ctorIndex: Int, args: IntArray, userTerm: Boolean = true): Int {
        val spec = specWithConstructor(sortId, ctorIndex)
        val ctor = spec.constructors[ctorIndex]
        require(args.size == ctor.fieldSorts.size) {
            "constructor '${ctor.name}' expects ${ctor.fieldSorts.size} arguments, got ${args.size}"
        }
        if (args.isEmpty()) return spec.nullaryNodes[ctorIndex]
        val before = cc.termCount
        val term = cc.addApplication(spec.ctorSymbols[ctorIndex], args, sort = sortId)
        if (constructorAppByTerm[term] == null) {
            val record = ConstructorAppRecord(term, sortId, ctorIndex, args.copyOf())
            constructorApps.add(record)
            constructorAppByTerm.put(term, record)
        }
        if (term >= before) onNewTerm?.invoke(term, sortId)
        if (userTerm) {
            for (i in args.indices) {
                val fSort = ctor.fieldSorts[i]
                if (sorts[fSort] != null) registerTerm(args[i], fSort, userTerm = true)
            }
        }
        return term
    }

    /** Intern selector application `sel(arg)` in [cc] and return its term id. */
    fun addSelector(sortId: Int, ctorIndex: Int, fieldIndex: Int, arg: Int, userTerm: Boolean = true): Int {
        val spec = specWithConstructor(sortId, ctorIndex)
        val ctor = spec.constructors[ctorIndex]
        require(fieldIndex in ctor.fieldSorts.indices) {
            "field index $fieldIndex out of bounds for constructor '${ctor.name}'"
        }
        val selSymbol = spec.selectorSymbols[ctorIndex][fieldIndex]
        val fieldSort = ctor.fieldSorts[fieldIndex]
        val key = CongruenceClosure.packPair(selSymbol, arg)
        if (userTerm) registerTerm(arg, sortId, userTerm = true)
        val existing = selectorIntern.getOrDefault(key, -1)
        if (existing >= 0) {
            if (userTerm && sorts[fieldSort] != null) registerTerm(existing, fieldSort, userTerm = true)
            return existing
        }
        val before = cc.termCount
        val term = cc.addApplication(selSymbol, intArrayOf(arg), sort = fieldSort)
        selectorIntern.put(key, term)
        val record = SelectorAppRecord(term, sortId, ctorIndex, fieldIndex, arg)
        selectorApps.add(record)
        val directCtor = constructorAppByTerm[arg]
        if (directCtor != null && directCtor.sortId == sortId && directCtor.ctorIndex == ctorIndex) {
            cc.addUnconditionalEquality(term, directCtor.args[fieldIndex])
        }
        if (term >= before) onNewTerm?.invoke(term, fieldSort)
        if (userTerm && sorts[fieldSort] != null) registerTerm(term, fieldSort, userTerm = true)
        return term
    }

    /**
     * Return the canonical tester literal `is_C(term)` if already registered, or bind [allocateLiteral]
     * as the canonical tester literal for `(term, ctorIndex)` and mark [term] for tester reasoning.
     */
    fun getOrRegisterTesterLiteral(
        sortId: Int,
        ctorIndex: Int,
        term: Int,
        allocateLiteral: () -> Int,
    ): Int {
        val spec = specWithConstructor(sortId, ctorIndex)
        registerTerm(term, sortId, userTerm = true)
        val table = testerTableFor(term, spec.constructors.size)
        val existing = table[ctorIndex]
        if (existing >= 0) return existing
        val lit = allocateLiteral()
        table[ctorIndex] = lit
        return lit
    }

    /** Capture constructor and selector assignments for model reconstruction at a satisfying leaf. */
    fun snapshotModel(): DatatypeModelSnapshot {
        val repCtor = MutableIntObjectMap<ConstructorAppRecord>()
        for (app in constructorApps) {
            val rep = cc.representative(app.term)
            if (repCtor[rep] == null) repCtor.put(rep, app)
        }
        return DatatypeModelSnapshot(repCtor, selectorApps.toList())
    }

    override fun check(context: SearchContext): ComponentCheck {
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val ccCheck = cc.check(context)
        if (ccCheck !is ComponentCheck.Feasible) return ccCheck

        // Index constructor applications by current congruence representative.
        val repCtor = MutableIntObjectMap<ConstructorAppRecord>()
        val repList = IntArrayList()
        for (app in constructorApps) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val rep = cc.representative(app.term)
            val anchor = repCtor[rep]
            if (anchor == null) {
                repCtor.put(rep, app)
                repList.add(rep)
            } else {
                // Rule 1: Constructor clash.
                if (anchor.ctorIndex != app.ctorIndex) {
                    val proof = cc.explainEquality(anchor.term, app.term) ?: return ComponentCheck.Indeterminate
                    return injectLemma(context, proof)
                }
                // Rule 2: Constructor injectivity.
                for (f in anchor.args.indices) {
                    val a = anchor.args[f]
                    val b = app.args[f]
                    if (cc.areEqual(a, b)) continue
                    val eqArg = equalityLiteralProvider(context, a, b) ?: return ComponentCheck.Indeterminate
                    val proof = cc.explainEquality(anchor.term, app.term) ?: return ComponentCheck.Indeterminate
                    return injectLemma(context, proof + eqArg)
                }
            }
        }

        // Rule 3: On-demand acyclicity (occurs check) over constructor-backed equivalence classes.
        checkAcyclicity(context, repCtor, repList)?.let { return it }

        // Rule 4: Selector projection when argument belongs to a matching constructor class.
        for (sel in selectorApps) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val ctorApp = repCtor[cc.representative(sel.arg)] ?: continue
            if (ctorApp.sortId != sel.sortId || ctorApp.ctorIndex != sel.ctorIndex) continue
            val fieldVal = ctorApp.args[sel.fieldIndex]
            if (cc.areEqual(sel.term, fieldVal)) continue
            val eqVal = equalityLiteralProvider(context, sel.term, fieldVal) ?: return ComponentCheck.Indeterminate
            val proof = cc.explainEquality(sel.arg, ctorApp.term) ?: return ComponentCheck.Indeterminate
            return injectLemma(context, proof + eqVal)
        }

        // Rule 5: Tester consistency with constructors, mutual exclusion, and tester congruence.
        val repTrueTester = MutableIntObjectMap<TrueTester>()
        for (idx in 0 until termsWithTesters.size) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val term = termsWithTesters[idx]
            val lits = termTesters[term] ?: continue
            val sortId = cc.sortOf(term)
            val spec = sorts[sortId] ?: continue

            // Check pairwise mutual exclusion and all-false exhaustiveness for assigned testers.
            var firstTrueCtor = -1
            var allFalse = true
            for (c in lits.indices) {
                val lit = lits[c]
                if (lit < 0) {
                    allFalse = false
                    continue
                }
                if (literalTrue(context, lit)) {
                    allFalse = false
                    if (firstTrueCtor >= 0) {
                        return injectLemma(context, intArrayOf(lits[firstTrueCtor] xor 1, lit xor 1))
                    }
                    firstTrueCtor = c
                } else if (!literalFalse(context, lit)) {
                    allFalse = false
                }
            }
            if (allFalse) {
                return injectLemma(context, IntArray(lits.size) { lits[it] })
            }

            val rep = cc.representative(term)
            val ctorApp = repCtor[rep]
            if (ctorApp != null) {
                val c = ctorApp.ctorIndex
                val proof = cc.explainEquality(term, ctorApp.term) ?: return ComponentCheck.Indeterminate
                val matchLit = lits[c]
                if (matchLit >= 0 && !literalTrue(context, matchLit)) {
                    return injectLemma(context, proof + matchLit)
                }
                for (j in lits.indices) {
                    if (j == c) continue
                    val otherLit = lits[j]
                    if (otherLit >= 0 && !literalFalse(context, otherLit)) {
                        return injectLemma(context, proof + (otherLit xor 1))
                    }
                }
                continue
            }

            // Ensure all testers exist and exhaustiveness is emitted for terms already carrying a tester.
            ensureExhaustiveness(context, term, spec)?.let { return it }

            val anchorTester = repTrueTester[rep]
            if (firstTrueCtor >= 0) {
                val trueLit = lits[firstTrueCtor]
                if (anchorTester == null) {
                    repTrueTester.put(rep, TrueTester(term, firstTrueCtor, trueLit))
                } else if (anchorTester.ctorIndex != firstTrueCtor) {
                    val proof = cc.explainEquality(anchorTester.term, term) ?: return ComponentCheck.Indeterminate
                    return injectLemma(context, proof + intArrayOf(anchorTester.lit xor 1, trueLit xor 1))
                }
            } else if (anchorTester != null) {
                val targetLit = lits[anchorTester.ctorIndex]
                if (targetLit >= 0 && !literalTrue(context, targetLit)) {
                    val proof = cc.explainEquality(anchorTester.term, term) ?: return ComponentCheck.Indeterminate
                    return injectLemma(context, proof + intArrayOf(anchorTester.lit xor 1, targetLit))
                }
            }
        }

        // Second pass for tester congruence when an earlier term in the same class lacked a true tester.
        for (idx in 0 until termsWithTesters.size) {
            val term = termsWithTesters[idx]
            val rep = cc.representative(term)
            val anchorTester = repTrueTester[rep] ?: continue
            if (anchorTester.term == term) continue
            val lits = termTesters[term] ?: continue
            val targetLit = lits[anchorTester.ctorIndex]
            if (targetLit >= 0 && !literalTrue(context, targetLit)) {
                val proof = cc.explainEquality(anchorTester.term, term) ?: return ComponentCheck.Indeterminate
                return injectLemma(context, proof + intArrayOf(anchorTester.lit xor 1, targetLit))
            }
        }

        // Rule 6: Allocate tester exhaustiveness for any split-eligible class without a constructor.
        for (i in 0 until trackedTerms.size) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val tracked = trackedTerms[i]
            if (!tracked.needsSplit) continue
            val rep = cc.representative(tracked.term)
            if (repCtor[rep] != null) continue
            if (repTrueTester[rep] != null) continue
            val spec = sorts[tracked.sortId] ?: continue
            ensureExhaustiveness(context, tracked.term, spec)?.let { return it }
        }

        // Rule 7: Collapse/instantiate any class whose tester is true but lacks a constructor witness.
        for (idx in 0 until termsWithTesters.size) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentCheck.Indeterminate
            val term = termsWithTesters[idx]
            val rep = cc.representative(term)
            if (repCtor[rep] != null) continue
            val lits = termTesters[term] ?: continue
            val sortId = cc.sortOf(term)
            val spec = sorts[sortId] ?: continue
            var chosenCtor = -1
            for (c in lits.indices) {
                val lit = lits[c]
                if (lit >= 0 && literalTrue(context, lit)) {
                    chosenCtor = c
                    break
                }
            }
            if (chosenCtor < 0) continue
            val ctor = spec.constructors[chosenCtor]
            val witness = if (ctor.fieldSorts.isEmpty()) {
                spec.nullaryNodes[chosenCtor]
            } else {
                val fields = IntArray(ctor.fieldSorts.size) { f ->
                    addSelector(sortId, chosenCtor, f, term, userTerm = false)
                }
                addConstructor(sortId, chosenCtor, fields, userTerm = false)
            }
            if (cc.areEqual(term, witness)) continue
            val eqLit = equalityLiteralProvider(context, term, witness) ?: return ComponentCheck.Indeterminate
            return injectLemma(context, intArrayOf(lits[chosenCtor] xor 1, eqLit))
        }

        return ComponentCheck.Feasible
    }

    private fun unwrapArrayElementSort(sortId: Int): Int {
        val arrayTheory = arrays ?: return sortId
        var current = sortId
        while (arrayTheory.isArraySort(current)) {
            val element = arrayTheory.elementSortOf(current)
            if (element < 0 || element == current) break
            current = element
        }
        return current
    }

    private fun buildRelevantArraySelects(
        context: SearchContext,
    ): MutableIntObjectMap<ArrayList<ArraySelectEdge>>? {
        val arrayTheory = arrays ?: return MutableIntObjectMap()
        val count = arrayTheory.selectCount
        if (count == 0) return MutableIntObjectMap()
        val selectsByArrayRep = MutableIntObjectMap<ArrayList<ArraySelectEdge>>()
        for (i in 0 until count) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return null
            val term = arrayTheory.selectTerm(i)
            val termSort = cc.sortOf(term)
            if (sorts[termSort] == null && !arrayTheory.isArraySort(termSort)) continue
            val array = arrayTheory.selectArray(i)
            val arrRep = cc.representative(array)
            val list = selectsByArrayRep[arrRep]
                ?: ArrayList<ArraySelectEdge>(2).also { selectsByArrayRep.put(arrRep, it) }
            list.add(ArraySelectEdge(array = array, term = term))
        }
        return selectsByArrayRep
    }

    private fun checkAcyclicity(
        context: SearchContext,
        repCtor: MutableIntObjectMap<ConstructorAppRecord>,
        repList: IntArrayList,
    ): ComponentCheck? {
        if (repList.isEmpty()) return null
        val selectsByArrayRep = buildRelevantArraySelects(context)
            ?: return ComponentCheck.Indeterminate
        // 0 = unvisited, 1 = on active DFS stack, 2 = finished.
        val color = MutableIntIntMap()
        val stackNode = IntArrayList()
        val stackEdgeIdx = IntArrayList()
        val stackEdgeFrom = IntArrayList()
        val stackEdgeTo = IntArrayList()

        for (i in 0 until repList.size) {
            val start = repList[i]
            if (color.getOrDefault(start, 0) != 0) continue
            val startApp = repCtor[start] ?: continue
            if (startApp.args.isEmpty()) {
                color.put(start, 2)
                continue
            }
            color.put(start, 1)
            stackNode.add(start)
            stackEdgeIdx.add(0)
            stackEdgeFrom.add(-1)
            stackEdgeTo.add(-1)

            while (stackNode.size > 0) {
                context.executionControls.cancellation.charge(1L)
                if (context.cancelled()) return ComponentCheck.Indeterminate
                val depth = stackNode.size - 1
                val curRep = stackNode[depth]
                val edgeIdx = stackEdgeIdx[depth]
                val app = repCtor[curRep]
                val fromTerm: Int
                val toTerm: Int
                if (app != null) {
                    if (edgeIdx >= app.args.size) {
                        stackNode.truncateTo(depth)
                        stackEdgeIdx.truncateTo(depth)
                        stackEdgeFrom.truncateTo(depth)
                        stackEdgeTo.truncateTo(depth)
                        color.put(curRep, 2)
                        continue
                    }
                    stackEdgeIdx[depth] = edgeIdx + 1
                    fromTerm = app.term
                    toTerm = app.args[edgeIdx]
                } else {
                    val edges = selectsByArrayRep[curRep]
                    if (edges == null || edgeIdx >= edges.size) {
                        stackNode.truncateTo(depth)
                        stackEdgeIdx.truncateTo(depth)
                        stackEdgeFrom.truncateTo(depth)
                        stackEdgeTo.truncateTo(depth)
                        color.put(curRep, 2)
                        continue
                    }
                    stackEdgeIdx[depth] = edgeIdx + 1
                    fromTerm = edges[edgeIdx].array
                    toTerm = edges[edgeIdx].term
                }

                val targetSort = cc.sortOf(toTerm)
                val nextRep = cc.representative(toTerm)
                val arrayTheory = arrays
                val hasOutgoing = when {
                    sorts[targetSort] != null -> repCtor[nextRep] != null
                    arrayTheory != null && arrayTheory.isArraySort(targetSort) -> selectsByArrayRep[nextRep] != null
                    else -> false
                }
                if (!hasOutgoing) continue

                stackEdgeFrom[depth] = fromTerm
                stackEdgeTo[depth] = toTerm

                when (color.getOrDefault(nextRep, 0)) {
                    0 -> {
                        color.put(nextRep, 1)
                        stackNode.add(nextRep)
                        stackEdgeIdx.add(0)
                        stackEdgeFrom.add(-1)
                        stackEdgeTo.add(-1)
                    }

                    1 -> {
                        // Cycle found from stack position where stackNode[pos] == nextRep through depth.
                        var startPos = depth
                        while (startPos >= 0 && stackNode[startPos] != nextRep) startPos--
                        val clause = IntHashSet()
                        for (pos in startPos..depth) {
                            val nextPos = if (pos == depth) startPos else pos + 1
                            if (!cc.addEqualityProof(clause, stackEdgeTo[pos], stackEdgeFrom[nextPos])) {
                                return ComponentCheck.Indeterminate
                            }
                        }
                        return injectLemma(context, clause.toIntArray())
                    }
                }
            }
        }
        return null
    }

    private class ArraySelectEdge(val array: Int, val term: Int)

    private fun ensureExhaustiveness(
        context: SearchContext,
        term: Int,
        spec: DatatypeSortSpec,
    ): ComponentCheck? {
        if (term in exhaustivenessEmitted) return null
        val m = spec.constructors.size
        val table = testerTableFor(term, m)
        for (c in 0 until m) {
            if (table[c] < 0) {
                val variable = context.allocateBoolean() ?: return ComponentCheck.Indeterminate
                table[c] = variable shl 1
            }
        }
        val exhaustClause = IntArray(m) { table[it] }
        val exhaustResult = injectLemma(context, exhaustClause)
        if (exhaustResult !is ComponentCheck.Feasible) return exhaustResult
        if (m in 2..MAX_EAGER_MUTEX_CONSTRUCTORS) {
            for (i in 0 until m) {
                for (j in i + 1 until m) {
                    val mutexResult = injectLemma(context, intArrayOf(table[i] xor 1, table[j] xor 1))
                    if (mutexResult !is ComponentCheck.Feasible) return mutexResult
                }
            }
        }
        exhaustivenessEmitted.add(term)
        return null
    }

    private fun testerTableFor(term: Int, count: Int): IntArray {
        termTesters[term]?.let { return it }
        val table = IntArray(count) { -1 }
        termTesters.put(term, table)
        termsWithTesters.add(term)
        return table
    }

    private fun literalTrue(context: SearchContext, literal: Int): Boolean {
        val assigned = context.boolValue(literal ushr 1) ?: return false
        return if ((literal and 1) == 0) assigned else !assigned
    }

    private fun literalFalse(context: SearchContext, literal: Int): Boolean {
        val assigned = context.boolValue(literal ushr 1) ?: return false
        return if ((literal and 1) == 0) !assigned else assigned
    }

    private class DatatypeSortSpec(
        val sortId: Int,
        val constructors: List<DatatypeConstructorSpec>,
        val ctorSymbols: IntArray,
        val nullaryNodes: IntArray,
        val selectorSymbols: Array<IntArray>,
    )

    private class TrackedTerm(
        val term: Int,
        val sortId: Int,
        var needsSplit: Boolean,
    )

    private class TrueTester(
        val term: Int,
        val ctorIndex: Int,
        val lit: Int,
    )

    private companion object {
        const val INITIAL_DISTINCT_GROUP = 10_000
        const val MAX_EAGER_MUTEX_CONSTRUCTORS = 16
    }
}
