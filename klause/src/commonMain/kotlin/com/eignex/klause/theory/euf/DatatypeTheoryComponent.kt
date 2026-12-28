package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.theory.LateEntry
import com.eignex.klause.theory.retractLate
import com.eignex.klause.util.pollStop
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
 * Implements the Barrett-Shikanian-Tinelli (2007) decision procedure via incremental propagation and
 * on-demand leaf reasoning: constructor clash, constructor injectivity, on-demand iterative acyclicity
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
        acyclicityDirty = true
    }

    private val sorts = MutableIntObjectMap<DatatypeSortSpec>()
    private val recursiveCache = MutableIntIntMap()

    private val constructorApps = ArrayList<ConstructorAppRecord>()
    private val nonNullaryCtorApps = IntArrayList()
    private val constructorAppByTerm = MutableIntObjectMap<ConstructorAppRecord>()
    private val selectorApps = ArrayList<SelectorAppRecord>()
    private val selectorIntern = MutableLongIntMap()

    private val trackedTerms = ArrayList<TrackedTerm>()
    private val trackedTermIndex = MutableIntIntMap()
    private val splitTrackedTerms = IntArrayList()

    // Per-term array of allocated tester literals (length = constructor count, -1 if unallocated).
    private val termTesters = MutableIntObjectMap<IntArray>()
    private val allocatedTesterCount = MutableIntIntMap()
    private val termsWithTesters = IntArrayList()
    private val testerWatchesByBoolVar = MutableIntObjectMap<ArrayList<TesterWatch>>()
    private val exhaustivenessEmitted = IntHashSet()

    // Incremental per-E-class and per-trail indices restored in strict LIFO order on cc retraction.
    private val repCtor = MutableIntIntMap()
    private val selectorsByRep = MutableIntObjectMap<IntArrayList>()
    private val testersByRep = MutableIntObjectMap<IntArrayList>()
    private val repTrueTesterTerm = MutableIntIntMap()
    private val trueTesterOfTerm = MutableIntIntMap()
    private val activeTrueTesterTerms = IntArrayList()

    private val undoStack = ArrayList<Undo>()
    private val lateCtors = ArrayList<LateEntryIndex>()
    private val lateSelectors = ArrayList<LateEntryIndex>()
    private val lateTesterTerms = ArrayList<LateEntryIndex>()

    // Trailed cursors avoid rescanning already-resolved terms on deeper branches.
    private var collapseCursor = 0
    private var splitCursor = 0

    // Incremental worklists filtered by decision level on retraction.
    private val pendingCtorMerges = IntPairLevelQueue()
    private val pendingTesterConflicts = IntPairLevelQueue()
    private val pendingMutexTerms = IntLevelQueue()
    private val pendingCtorTesterTerms = IntLevelQueue()
    private val pendingCongruenceTerms = IntLevelQueue()
    private val pendingSelectorIndices = IntLevelQueue()
    private val pendingExhaustTerms = IntLevelQueue()

    private var pendingConflict: SearchExplanation? = null
    private var context: SearchContext? = null
    private var acyclicityDirty = false
    private var lastAcyclicitySelectCount = 0

    // Reusable DFS scratchpads for acyclicity checks.
    private val acycColor = MutableIntIntMap()
    private val acycStackNode = IntArrayList()
    private val acycStackEdgeIdx = IntArrayList()
    private val acycStackEdgeFrom = IntArrayList()
    private val acycStackEdgeTo = IntArrayList()

    private var ccListenersAttached = false

    private fun ensureCcListenersAttached() {
        if (ccListenersAttached) return
        ccListenersAttached = true
        cc.addMergeListener { absorbedRep, survivingRep ->
            val level = context?.decisionLevel ?: 0
            onClassMerge(absorbedRep, survivingRep, level)
        }
        cc.addRetractListener { decisionLevel ->
            onCcRetract(decisionLevel)
        }
    }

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

        ensureCcListenersAttached()
        for ((sortId, ctors) in group) {
            val distinctGroup = cc.allocateDistinctGroup()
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
            val level = context?.decisionLevel ?: 0
            for (c in ctors.indices) {
                val node = nullaryNodes[c]
                if (node >= 0) {
                    val ctorIdx = constructorApps.size
                    val record = ConstructorAppRecord(node, sortId, c, IntArray(0))
                    constructorApps.add(record)
                    constructorAppByTerm.put(node, record)
                    indexConstructorAtLevel(ctorIdx, level)
                    if (level > 0) lateCtors.add(LateEntryIndex(ctorIdx, minSeenLevel = level))
                }
            }
        }
        recursiveCache.clear()
    }

    /** True when [sortId] has been registered as an algebraic datatype sort. */
    fun isDatatypeSort(sortId: Int): Boolean = sorts[sortId] != null

    internal fun nullaryNodeOf(sortId: Int, ctorIndex: Int): Int {
        val nodes = sorts[sortId]?.nullaryNodes ?: return -1
        return if (ctorIndex in nodes.indices) nodes[ctorIndex] else -1
    }

    internal fun constructorIndexOf(term: Int, sortId: Int): Int {
        val app = constructorAppByTerm[term] ?: return -1
        return if (app.sortId == sortId) app.ctorIndex else -1
    }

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
            val existing = trackedTerms[existingIdx]
            if (shouldSplit && !existing.needsSplit) {
                existing.needsSplit = true
                splitTrackedTerms.add(term)
            }
            return
        }
        trackedTermIndex.put(term, trackedTerms.size)
        trackedTerms.add(TrackedTerm(term = term, sortId = sortId, needsSplit = shouldSplit))
        if (shouldSplit) splitTrackedTerms.add(term)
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
            val ctorIdx = constructorApps.size
            val record = ConstructorAppRecord(term, sortId, ctorIndex, args.copyOf())
            constructorApps.add(record)
            nonNullaryCtorApps.add(ctorIdx)
            constructorAppByTerm.put(term, record)
            val level = context?.decisionLevel ?: 0
            indexConstructorAtLevel(ctorIdx, level)
            if (level > 0) lateCtors.add(LateEntryIndex(ctorIdx, minSeenLevel = level))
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
        val selIdx = selectorApps.size
        val record = SelectorAppRecord(term, sortId, ctorIndex, fieldIndex, arg)
        selectorApps.add(record)
        val directCtor = constructorAppByTerm[arg]
        if (directCtor != null && directCtor.sortId == sortId && directCtor.ctorIndex == ctorIndex) {
            cc.addUnconditionalEquality(term, directCtor.args[fieldIndex])
        }
        val level = context?.decisionLevel ?: 0
        indexSelectorAtLevel(selIdx, level)
        if (level > 0) lateSelectors.add(LateEntryIndex(selIdx, minSeenLevel = level))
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
        bindTesterLiteral(term, ctorIndex, lit, table)
        return lit
    }

    /** Capture constructor and selector assignments for model reconstruction at a satisfying leaf. */
    fun snapshotModel(): DatatypeModelSnapshot {
        val snapshot = MutableIntObjectMap<ConstructorAppRecord>()
        repCtor.forEach { rep, ctorIdx ->
            snapshot.put(rep, constructorApps[ctorIdx])
        }
        return DatatypeModelSnapshot(snapshot, selectorApps.toList())
    }

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        if (context.cancelled()) return ComponentResult.Indeterminate
        val level = context.decisionLevel
        for (idx in 0 until termsWithTesters.size) {
            val term = termsWithTesters[idx]
            val lits = termTesters[term] ?: continue
            for (c in lits.indices) {
                val lit = lits[c]
                if (lit < 0) continue
                val assigned = context.boolValue(lit ushr 1) ?: continue
                val assignedLit = if (assigned) (lit ushr 1) shl 1 else ((lit ushr 1) shl 1) or 1
                val conflict = onTesterLiteralAssigned(assignedLit, level)
                if (conflict != null) return ComponentResult.Conflict(conflict)
            }
        }
        return propagate(context)
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        this.context = context
        if (decision !is SearchDecision.Bool || testerWatchesByBoolVar.size == 0) return ComponentResult.Consistent
        val bucket = testerWatchesByBoolVar[decision.literal ushr 1] ?: return ComponentResult.Consistent
        if (context.executionControls.cancellation.pollStop()) return ComponentResult.Indeterminate
        val conflict = onTesterLiteralBucket(bucket, decision.literal, context.decisionLevel)
        if (conflict != null) return ComponentResult.Conflict(conflict)
        return ComponentResult.Consistent
    }

    override fun retract(decisionLevel: Int) {
        if (sorts.size == 0) return
        pendingConflict = null
        dropPendingAbove(decisionLevel)
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (pendingConflict == null && !hasPendingWork()) return ComponentResult.Consistent
        if (context.cancelled()) return ComponentResult.Indeterminate
        takePendingConflict()?.let { return it }
        while (hasPendingWork()) {
            if (context.cancelled()) return ComponentResult.Indeterminate
            drainPendingCtorMerges(context).let { if (it !is ComponentResult.Consistent) return it }
            drainPendingTesterConflicts(context).let { if (it !is ComponentResult.Consistent) return it }
            drainPendingMutexTerms(context).let { if (it !is ComponentResult.Consistent) return it }
            drainPendingCtorTesterChecks(context).let { if (it !is ComponentResult.Consistent) return it }
            drainPendingTesterCongruence(context).let { if (it !is ComponentResult.Consistent) return it }
            drainPendingSelectorChecks(context).let { if (it !is ComponentResult.Consistent) return it }
            drainPendingExhaustiveness(context).let { if (it !is ComponentResult.Consistent) return it }
        }
        return ComponentResult.Consistent
    }

    override fun check(context: SearchContext): ComponentCheck {
        this.context = context
        if (sorts.size == 0) return ComponentCheck.Feasible
        if (context.cancelled()) return ComponentCheck.Indeterminate
        val ccCheck = cc.check(context)
        if (ccCheck !is ComponentCheck.Feasible) return ccCheck

        var madeProgress = false
        if (hasPendingWork() || pendingConflict != null) {
            when (val prop = propagate(context)) {
                ComponentResult.Consistent -> madeProgress = true
                is ComponentResult.Conflict -> return ComponentCheck.Infeasible(prop.explanation)
                ComponentResult.Indeterminate -> return ComponentCheck.Indeterminate
            }
            if (madeProgress) return ComponentCheck.Feasible
        }

        // Rule 3: On-demand acyclicity (occurs check) when recursive constructor graph may have changed.
        if (nonNullaryCtorApps.size > 0) {
            val selectCount = arrays?.selectCount ?: 0
            if (acyclicityDirty || selectCount != lastAcyclicitySelectCount) {
                checkAcyclicity(context)?.let { return it }
                acyclicityDirty = false
                lastAcyclicitySelectCount = selectCount
            }
        }

        // Rule 7: Collapse active true-tester classes lacking a constructor before splitting new classes.
        collapseActiveTrueTesters(context)?.let { return it }

        // Rule 6: Ensure constructor exhaustiveness for split-eligible classes lacking a constructor or true tester.
        splitNextTrackedClass(context)?.let { return it }

        return ComponentCheck.Feasible
    }

    private fun collapseActiveTrueTesters(context: SearchContext): ComponentCheck? {
        if (collapseCursor >= activeTrueTesterTerms.size) return null
        val level = context.decisionLevel
        val startCursor = collapseCursor
        val collapsedReps = IntHashSet()
        var impliedAny = false
        var cursor = startCursor
        while (cursor < activeTrueTesterTerms.size) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) {
                commitCollapseCursor(startCursor, cursor, level)
                return ComponentCheck.Indeterminate
            }
            val term = activeTrueTesterTerms[cursor]
            val rep = cc.representative(term)
            if (repCtor.getOrDefault(rep, -1) >= 0 || !collapsedReps.add(rep)) {
                cursor++
                continue
            }
            val chosenCtor = trueTesterOfTerm.getOrDefault(term, -1)
            if (chosenCtor < 0) {
                cursor++
                continue
            }
            val sortId = cc.sortOf(term)
            val spec = sorts[sortId]
            val lits = termTesters[term]
            if (spec == null || lits == null || lits[chosenCtor] < 0) {
                cursor++
                continue
            }
            val witness = constructorWitness(term, sortId, spec, chosenCtor)
            if (!cc.areEqual(term, witness)) {
                val eqLit = equalityLiteralProvider(context, term, witness) ?: run {
                    commitCollapseCursor(startCursor, cursor, level)
                    return ComponentCheck.Indeterminate
                }
                val assigned = context.boolValue(eqLit ushr 1)
                val positive = (eqLit and 1) == 0
                if (assigned == positive) {
                    context.requestPropagation()
                    impliedAny = true
                } else {
                    val res = context.implyProven(
                        eqLit,
                        intArrayOf(lits[chosenCtor] xor 1),
                        falsified = assigned != null,
                    )
                    if (res !is ComponentResult.Consistent) {
                        commitCollapseCursor(startCursor, cursor, level)
                        return res.toCheck()
                    }
                    impliedAny = true
                }
            }
            cursor++
        }
        commitCollapseCursor(startCursor, cursor, level)
        return if (impliedAny) ComponentCheck.Feasible else null
    }

    private fun commitCollapseCursor(startCursor: Int, newCursor: Int, level: Int) {
        if (newCursor > startCursor) {
            collapseCursor = newCursor
            if (level > 0) undoStack.add(Undo.CollapseCursor(level, startCursor))
        }
    }

    private fun splitNextTrackedClass(context: SearchContext): ComponentCheck? {
        if (splitCursor >= splitTrackedTerms.size) return null
        val level = context.decisionLevel
        val startCursor = splitCursor
        var cursor = startCursor
        var collapsedSingleCtor = false
        val collapsedSingleReps = IntHashSet()
        while (cursor < splitTrackedTerms.size) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) {
                commitSplitCursor(startCursor, cursor, level)
                return ComponentCheck.Indeterminate
            }
            val term = splitTrackedTerms[cursor]
            val rep = cc.representative(term)
            if (repCtor.getOrDefault(rep, -1) >= 0 || repTrueTesterTerm.getOrDefault(rep, -1) >= 0) {
                cursor++
                continue
            }
            val sortId = cc.sortOf(term)
            val spec = sorts[sortId]
            if (spec == null) {
                cursor++
                continue
            }
            if (spec.constructors.size == 1) {
                if (!collapsedSingleReps.add(rep)) {
                    cursor++
                    continue
                }
                val table = termTesters[term]
                if (table != null && table[0] >= 0 && !literalTrue(context, table[0])) {
                    val res = injectLemma(context, intArrayOf(table[0]))
                    if (res !is ComponentCheck.Feasible) {
                        commitSplitCursor(startCursor, cursor, level)
                        return res
                    }
                    collapsedSingleCtor = true
                }
                val witness = constructorWitness(term, sortId, spec, 0)
                if (!cc.areEqual(term, witness)) {
                    val eqLit = equalityLiteralProvider(context, term, witness) ?: run {
                        commitSplitCursor(startCursor, cursor, level)
                        return ComponentCheck.Indeterminate
                    }
                    val assigned = context.boolValue(eqLit ushr 1)
                    val positive = (eqLit and 1) == 0
                    if (assigned == positive) {
                        context.requestPropagation()
                        collapsedSingleCtor = true
                    } else {
                        val res = injectLemma(context, intArrayOf(eqLit))
                        if (res !is ComponentCheck.Feasible) {
                            commitSplitCursor(startCursor, cursor, level)
                            return res
                        }
                        collapsedSingleCtor = true
                    }
                }
                cursor++
                continue
            }
            val target = selectExhaustivenessTarget(term, rep)
            if (target in exhaustivenessEmitted) {
                cursor++
                continue
            }
            val emitCheck = ensureExhaustiveness(context, target, spec)
            if (emitCheck != null) {
                commitSplitCursor(startCursor, cursor, level)
                return emitCheck
            }
            cursor++
            commitSplitCursor(startCursor, cursor, level)
            // Return after emitting one branching exhaustiveness clause so search resolves this class first.
            return ComponentCheck.Feasible
        }
        commitSplitCursor(startCursor, cursor, level)
        return if (collapsedSingleCtor) ComponentCheck.Feasible else null
    }

    private fun commitSplitCursor(startCursor: Int, newCursor: Int, level: Int) {
        if (newCursor > startCursor) {
            splitCursor = newCursor
            if (level > 0) undoStack.add(Undo.SplitCursor(level, startCursor))
        }
    }

    // Prefer a term in `rep` that already carries exhaustiveness or tester literals to avoid duplicate Booleans.
    private fun selectExhaustivenessTarget(fallback: Int, rep: Int): Int {
        if (fallback in exhaustivenessEmitted) return fallback
        val classTesters = testersByRep[rep] ?: return fallback
        var best = fallback
        var bestCount = allocatedTesterCount.getOrDefault(fallback, 0)
        for (i in 0 until classTesters.size) {
            val candidate = classTesters[i]
            if (candidate in exhaustivenessEmitted) return candidate
            val count = allocatedTesterCount.getOrDefault(candidate, 0)
            if (count > bestCount) {
                best = candidate
                bestCount = count
            }
        }
        return best
    }

    private fun constructorWitness(term: Int, sortId: Int, spec: DatatypeSortSpec, ctorIndex: Int): Int {
        val ctor = spec.constructors[ctorIndex]
        return if (ctor.fieldSorts.isEmpty()) {
            spec.nullaryNodes[ctorIndex]
        } else {
            val fields = IntArray(ctor.fieldSorts.size) { f ->
                addSelector(sortId, ctorIndex, f, term, userTerm = false)
            }
            addConstructor(sortId, ctorIndex, fields, userTerm = false)
        }
    }

    private fun drainPendingCtorMerges(context: SearchContext): ComponentResult {
        while (pendingCtorMerges.isNotEmpty()) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentResult.Indeterminate
            val idxA = pendingCtorMerges.firstAtHead()
            val idxB = pendingCtorMerges.secondAtHead()
            val appA = constructorApps[idxA]
            val appB = constructorApps[idxB]
            if (!cc.areEqual(appA.term, appB.term)) {
                pendingCtorMerges.advance()
                continue
            }
            // Rule 1: Constructor clash.
            if (appA.ctorIndex != appB.ctorIndex) {
                val proof = cc.explainEquality(appA.term, appB.term) ?: return ComponentResult.Indeterminate
                return ComponentResult.Conflict(SearchExplanation(proof))
            }
            // Rule 2: Constructor injectivity across all fields in one pass.
            var cachedProof: IntArray? = null
            for (f in appA.args.indices) {
                val a = appA.args[f]
                val b = appB.args[f]
                if (cc.areEqual(a, b)) continue
                val eqArg = equalityLiteralProvider(context, a, b) ?: return ComponentResult.Indeterminate
                val assigned = context.boolValue(eqArg ushr 1)
                val positive = (eqArg and 1) == 0
                if (assigned == positive) {
                    context.requestPropagation()
                    continue
                }
                val proof = cachedProof
                    ?: cc.explainEquality(appA.term, appB.term)?.also { cachedProof = it }
                    ?: return ComponentResult.Indeterminate
                val res = context.implyProven(eqArg, proof, falsified = assigned != null)
                if (res !is ComponentResult.Consistent) return res
            }
            pendingCtorMerges.advance()
        }
        pendingCtorMerges.clear()
        return ComponentResult.Consistent
    }

    private fun drainPendingTesterConflicts(context: SearchContext): ComponentResult {
        while (pendingTesterConflicts.isNotEmpty()) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentResult.Indeterminate
            val termA = pendingTesterConflicts.firstAtHead()
            val termB = pendingTesterConflicts.secondAtHead()
            if (!cc.areEqual(termA, termB)) {
                pendingTesterConflicts.advance()
                continue
            }
            val ctorA = trueTesterOfTerm.getOrDefault(termA, -1)
            val ctorB = trueTesterOfTerm.getOrDefault(termB, -1)
            if (ctorA >= 0 && ctorB >= 0 && ctorA != ctorB) {
                val litA = termTesters[termA]?.get(ctorA) ?: -1
                val litB = termTesters[termB]?.get(ctorB) ?: -1
                if (litA >= 0 && litB >= 0) {
                    val proof = cc.explainEquality(termA, termB) ?: return ComponentResult.Indeterminate
                    return ComponentResult.Conflict(SearchExplanation(proof + intArrayOf(litA xor 1, litB xor 1)))
                }
            }
            pendingTesterConflicts.advance()
        }
        pendingTesterConflicts.clear()
        return ComponentResult.Consistent
    }

    private fun drainPendingMutexTerms(context: SearchContext): ComponentResult {
        while (pendingMutexTerms.isNotEmpty()) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentResult.Indeterminate
            val term = pendingMutexTerms.atHead()
            val chosenCtor = trueTesterOfTerm.getOrDefault(term, -1)
            val lits = termTesters[term]
            if (chosenCtor < 0 || lits == null || lits[chosenCtor] < 0) {
                pendingMutexTerms.advance()
                continue
            }
            val trueLit = lits[chosenCtor]
            val negTrueLit = intArrayOf(trueLit xor 1)
            // Rule 5a: Propagate mutual exclusion to all other allocated testers on this term.
            for (j in lits.indices) {
                if (j == chosenCtor) continue
                val otherLit = lits[j]
                if (otherLit < 0) continue
                val res = implyTesterLiteral(context, otherLit xor 1, negTrueLit)
                if (res !is ComponentResult.Consistent) return res
            }
            // Eagerly collapse nullary constructors since their witness node already exists.
            val spec = sorts[cc.sortOf(term)]
            if (spec != null && spec.constructors[chosenCtor].fieldSorts.isEmpty()) {
                val witness = spec.nullaryNodes[chosenCtor]
                if (!cc.areEqual(term, witness)) {
                    val eqLit = equalityLiteralProvider(context, term, witness)
                        ?: return ComponentResult.Indeterminate
                    val assigned = context.boolValue(eqLit ushr 1)
                    val positive = (eqLit and 1) == 0
                    if (assigned == positive) {
                        context.requestPropagation()
                    } else {
                        val res = context.implyProven(eqLit, negTrueLit, falsified = assigned != null)
                        if (res !is ComponentResult.Consistent) return res
                    }
                }
            }
            pendingMutexTerms.advance()
        }
        pendingMutexTerms.clear()
        return ComponentResult.Consistent
    }

    private fun drainPendingCtorTesterChecks(context: SearchContext): ComponentResult {
        while (pendingCtorTesterTerms.isNotEmpty()) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentResult.Indeterminate
            val term = pendingCtorTesterTerms.atHead()
            val rep = cc.representative(term)
            val ctorIdx = repCtor.getOrDefault(rep, -1)
            val lits = termTesters[term]
            if (ctorIdx < 0 || lits == null) {
                pendingCtorTesterTerms.advance()
                continue
            }
            val ctorApp = constructorApps[ctorIdx]
            val c = ctorApp.ctorIndex
            var cachedProof: IntArray? = null
            val matchLit = lits[c]
            if (matchLit >= 0 && !literalTrue(context, matchLit)) {
                val proof = cc.explainEquality(term, ctorApp.term) ?: return ComponentResult.Indeterminate
                cachedProof = proof
                val res = implyTesterLiteral(context, matchLit, proof)
                if (res !is ComponentResult.Consistent) return res
            }
            for (j in lits.indices) {
                if (j == c) continue
                val otherLit = lits[j]
                if (otherLit < 0 || literalFalse(context, otherLit)) continue
                val proof = cachedProof
                    ?: cc.explainEquality(term, ctorApp.term)?.also { cachedProof = it }
                    ?: return ComponentResult.Indeterminate
                val res = implyTesterLiteral(context, otherLit xor 1, proof)
                if (res !is ComponentResult.Consistent) return res
            }
            pendingCtorTesterTerms.advance()
        }
        pendingCtorTesterTerms.clear()
        return ComponentResult.Consistent
    }

    private fun drainPendingTesterCongruence(context: SearchContext): ComponentResult {
        while (pendingCongruenceTerms.isNotEmpty()) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentResult.Indeterminate
            val term = pendingCongruenceTerms.atHead()
            val rep = cc.representative(term)
            val anchor = repTrueTesterTerm.getOrDefault(rep, -1)
            if (anchor < 0 || anchor == term) {
                pendingCongruenceTerms.advance()
                continue
            }
            val anchorCtor = trueTesterOfTerm.getOrDefault(anchor, -1)
            val anchorLit = if (anchorCtor >= 0) termTesters[anchor]?.get(anchorCtor) ?: -1 else -1
            val lits = termTesters[term]
            if (anchorLit < 0 || lits == null) {
                pendingCongruenceTerms.advance()
                continue
            }
            var cachedPremise: IntArray? = null
            val targetLit = lits[anchorCtor]
            if (targetLit >= 0) {
                if (!literalTrue(context, targetLit)) {
                    val proof = cc.explainEquality(anchor, term) ?: return ComponentResult.Indeterminate
                    val premise = proof + (anchorLit xor 1)
                    cachedPremise = premise
                    val res = implyTesterLiteral(context, targetLit, premise)
                    if (res !is ComponentResult.Consistent) return res
                }
            } else {
                for (j in lits.indices) {
                    if (j == anchorCtor) continue
                    val otherLit = lits[j]
                    if (otherLit < 0 || literalFalse(context, otherLit)) continue
                    val premise = cachedPremise ?: run {
                        val proof = cc.explainEquality(anchor, term) ?: return ComponentResult.Indeterminate
                        (proof + (anchorLit xor 1)).also { cachedPremise = it }
                    }
                    val res = implyTesterLiteral(context, otherLit xor 1, premise)
                    if (res !is ComponentResult.Consistent) return res
                }
            }
            pendingCongruenceTerms.advance()
        }
        pendingCongruenceTerms.clear()
        return ComponentResult.Consistent
    }

    private fun drainPendingSelectorChecks(context: SearchContext): ComponentResult {
        while (pendingSelectorIndices.isNotEmpty()) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentResult.Indeterminate
            val selIdx = pendingSelectorIndices.atHead()
            val sel = selectorApps[selIdx]
            val ctorIdx = repCtor.getOrDefault(cc.representative(sel.arg), -1)
            if (ctorIdx < 0) {
                pendingSelectorIndices.advance()
                continue
            }
            val ctorApp = constructorApps[ctorIdx]
            if (ctorApp.sortId != sel.sortId || ctorApp.ctorIndex != sel.ctorIndex) {
                pendingSelectorIndices.advance()
                continue
            }
            val fieldVal = ctorApp.args[sel.fieldIndex]
            if (cc.areEqual(sel.term, fieldVal)) {
                pendingSelectorIndices.advance()
                continue
            }
            val eqVal = equalityLiteralProvider(context, sel.term, fieldVal)
                ?: return ComponentResult.Indeterminate
            val assigned = context.boolValue(eqVal ushr 1)
            val positive = (eqVal and 1) == 0
            if (assigned == positive) {
                context.requestPropagation()
                pendingSelectorIndices.advance()
                continue
            }
            val proof = cc.explainEquality(sel.arg, ctorApp.term) ?: return ComponentResult.Indeterminate
            val res = context.implyProven(eqVal, proof, falsified = assigned != null)
            if (res !is ComponentResult.Consistent) return res
            pendingSelectorIndices.advance()
        }
        pendingSelectorIndices.clear()
        return ComponentResult.Consistent
    }

    private fun drainPendingExhaustiveness(context: SearchContext): ComponentResult {
        while (pendingExhaustTerms.isNotEmpty()) {
            context.executionControls.cancellation.charge(1L)
            if (context.cancelled()) return ComponentResult.Indeterminate
            val term = pendingExhaustTerms.atHead()
            if (term in exhaustivenessEmitted) {
                pendingExhaustTerms.advance()
                continue
            }
            val spec = sorts[cc.sortOf(term)]
            val lits = termTesters[term]
            if (spec == null || lits == null || allocatedTesterCount.getOrDefault(term, 0) != spec.constructors.size) {
                pendingExhaustTerms.advance()
                continue
            }
            var falseCount = 0
            var hasTrue = false
            for (c in lits.indices) {
                val lit = lits[c]
                if (literalTrue(context, lit)) {
                    hasTrue = true
                    break
                } else if (literalFalse(context, lit)) {
                    falseCount++
                }
            }
            if (!hasTrue && falseCount >= lits.size - 1) {
                val check = ensureExhaustiveness(context, term, spec)
                if (check != null) {
                    if (check is ComponentCheck.Infeasible) {
                        return ComponentResult.Conflict(check.explanation)
                    }
                    return ComponentResult.Indeterminate
                }
            }
            pendingExhaustTerms.advance()
        }
        pendingExhaustTerms.clear()
        return ComponentResult.Consistent
    }

    private fun implyTesterLiteral(context: SearchContext, literal: Int, proof: IntArray): ComponentResult {
        val assigned = context.boolValue(literal ushr 1)
        val positive = (literal and 1) == 0
        if (assigned == positive) return ComponentResult.Consistent
        val res = context.implyProven(literal, proof, falsified = assigned != null)
        if (res !is ComponentResult.Consistent) return res
        // SearchSession skips self-delivery of implied literals, so update local tester state immediately.
        val conflict = onTesterLiteralAssigned(literal, context.decisionLevel)
        if (conflict != null) return ComponentResult.Conflict(conflict)
        return ComponentResult.Consistent
    }

    private fun onTesterLiteralAssigned(literal: Int, level: Int): SearchExplanation? {
        val bucket = testerWatchesByBoolVar[literal ushr 1] ?: return null
        return onTesterLiteralBucket(bucket, literal, level)
    }

    private fun onTesterLiteralBucket(
        bucket: ArrayList<TesterWatch>,
        literal: Int,
        level: Int,
    ): SearchExplanation? {
        for (i in 0 until bucket.size) {
            val watch = bucket[i]
            val term = watch.term
            val ctorIndex = watch.ctorIndex
            if (literal == watch.lit) {
                val existing = trueTesterOfTerm.getOrDefault(term, -1)
                if (existing == ctorIndex) continue
                if (existing >= 0) {
                    val table = termTesters[term]!!
                    return SearchExplanation(intArrayOf(table[existing] xor 1, literal xor 1))
                }
                trueTesterOfTerm.put(term, ctorIndex)
                activeTrueTesterTerms.add(term)
                if (level > 0) undoStack.add(Undo.TermTrueTester(level, term))
                enqueueMutexTerm(term, level)
                val rep = cc.representative(term)
                if (repCtor.getOrDefault(rep, -1) >= 0) {
                    enqueueCtorTesterCheck(term, level)
                }
                val anchor = repTrueTesterTerm.getOrDefault(rep, -1)
                if (anchor < 0) {
                    repTrueTesterTerm.put(rep, term)
                    if (level > 0) undoStack.add(Undo.RepTrueTesterIndex(level, rep))
                    val classTesters = testersByRep[rep]
                    if (classTesters != null && classTesters.size > 1) {
                        for (k in 0 until classTesters.size) {
                            val other = classTesters[k]
                            if (other != term) enqueueTesterCongruence(other, level)
                        }
                    }
                } else if (anchor != term) {
                    enqueueTesterClassConflict(anchor, term, level)
                }
            } else if (literal == (watch.lit xor 1)) {
                if (term in exhaustivenessEmitted) continue
                val spec = sorts[cc.sortOf(term)] ?: continue
                if (allocatedTesterCount.getOrDefault(term, 0) == spec.constructors.size) {
                    enqueueExhaustivenessCheck(term, level)
                }
            }
        }
        return null
    }

    private fun indexConstructorAtLevel(ctorIdx: Int, level: Int) {
        val app = constructorApps[ctorIdx]
        if (app.args.isNotEmpty() && isRecursiveSort(app.sortId)) acyclicityDirty = true
        val rep = cc.representative(app.term)
        val existingIdx = repCtor.getOrDefault(rep, -1)
        if (existingIdx < 0) {
            repCtor.put(rep, ctorIdx)
            if (level > 0) undoStack.add(Undo.CtorIndex(level, rep))
            selectorsByRep[rep]?.let { sels ->
                for (i in 0 until sels.size) enqueueSelectorCheck(sels[i], level)
            }
            testersByRep[rep]?.let { testers ->
                for (i in 0 until testers.size) enqueueCtorTesterCheck(testers[i], level)
            }
        } else if (existingIdx != ctorIdx) {
            enqueueCtorMerge(existingIdx, ctorIdx, level)
        }
        if (hasPendingWork()) context?.requestPropagation()
    }

    private fun indexSelectorAtLevel(selIdx: Int, level: Int) {
        val sel = selectorApps[selIdx]
        val rep = cc.representative(sel.arg)
        val list = selectorsByRep[rep] ?: IntArrayList(2).also { selectorsByRep.put(rep, it) }
        list.add(selIdx)
        if (level > 0) undoStack.add(Undo.SelectorIndex(level, rep))
        if (repCtor.getOrDefault(rep, -1) >= 0) {
            enqueueSelectorCheck(selIdx, level)
            context?.requestPropagation()
        }
    }

    private fun indexTesterTermAtLevel(term: Int, level: Int) {
        val rep = cc.representative(term)
        val list = testersByRep[rep] ?: IntArrayList(2).also { testersByRep.put(rep, it) }
        list.add(term)
        if (level > 0) undoStack.add(Undo.TesterTermIndex(level, rep))
        if (repCtor.getOrDefault(rep, -1) >= 0) {
            enqueueCtorTesterCheck(term, level)
        }
        val anchor = repTrueTesterTerm.getOrDefault(rep, -1)
        if (anchor >= 0 && anchor != term) {
            enqueueTesterCongruence(term, level)
        }
        if (hasPendingWork()) context?.requestPropagation()
    }

    private fun onClassMerge(absorbedRep: Int, survivingRep: Int, level: Int) {
        val sortA = cc.sortOf(absorbedRep)
        val sortB = cc.sortOf(survivingRep)
        val arr = arrays
        if (isRecursiveSort(sortB) || isRecursiveSort(sortA) ||
            (arr != null && (arr.isArraySort(sortB) || arr.isArraySort(sortA)))
        ) {
            acyclicityDirty = true
        }

        val ctorA = repCtor.getOrDefault(absorbedRep, -1)
        val ctorB = repCtor.getOrDefault(survivingRep, -1)
        val trueA = repTrueTesterTerm.getOrDefault(absorbedRep, -1)
        val trueB = repTrueTesterTerm.getOrDefault(survivingRep, -1)

        if (ctorA >= 0) {
            repCtor.remove(absorbedRep)
            if (ctorB >= 0) {
                enqueueCtorMerge(ctorB, ctorA, level)
            } else {
                repCtor.put(survivingRep, ctorA)
            }
            if (level > 0) {
                undoStack.add(Undo.CtorMove(level, absorbedRep, survivingRep, ctorA, ctorB))
            }
        }

        val selsA = selectorsByRep[absorbedRep]
        val selsB = selectorsByRep[survivingRep]
        val oldSelsSizeB = selsB?.size ?: 0
        if (selsA != null && selsA.size > 0) {
            val targetB = selsB ?: IntArrayList(selsA.size).also { selectorsByRep.put(survivingRep, it) }
            for (i in 0 until selsA.size) {
                val selIdx = selsA[i]
                targetB.add(selIdx)
                if (ctorB >= 0 && ctorA < 0) enqueueSelectorCheck(selIdx, level)
            }
            if (level > 0) {
                undoStack.add(Undo.SelectorMerge(level, survivingRep, oldSelsSizeB))
            }
        }
        if (ctorA >= 0 && ctorB < 0 && oldSelsSizeB > 0 && selsB != null) {
            for (i in 0 until oldSelsSizeB) {
                enqueueSelectorCheck(selsB[i], level)
            }
        }

        val testersA = testersByRep[absorbedRep]
        val testersB = testersByRep[survivingRep]
        val oldTestersSizeB = testersB?.size ?: 0
        if (testersA != null && testersA.size > 0) {
            val targetB = testersB ?: IntArrayList(testersA.size).also { testersByRep.put(survivingRep, it) }
            for (i in 0 until testersA.size) {
                val term = testersA[i]
                targetB.add(term)
                if (ctorB >= 0 && ctorA < 0) enqueueCtorTesterCheck(term, level)
                if (trueB >= 0 && trueA < 0) enqueueTesterCongruence(term, level)
            }
            if (level > 0) {
                undoStack.add(Undo.TesterTermMerge(level, survivingRep, oldTestersSizeB))
            }
        }
        if (ctorA >= 0 && ctorB < 0 && oldTestersSizeB > 0 && testersB != null) {
            for (i in 0 until oldTestersSizeB) {
                enqueueCtorTesterCheck(testersB[i], level)
            }
        }
        if (trueA >= 0) {
            repTrueTesterTerm.remove(absorbedRep)
            if (trueB >= 0) {
                enqueueTesterClassConflict(trueB, trueA, level)
            } else {
                repTrueTesterTerm.put(survivingRep, trueA)
                if (oldTestersSizeB > 0 && testersB != null) {
                    for (i in 0 until oldTestersSizeB) {
                        enqueueTesterCongruence(testersB[i], level)
                    }
                }
            }
            if (level > 0) {
                undoStack.add(Undo.RepTrueTesterMove(level, absorbedRep, survivingRep, trueA, trueB))
            }
        }

        if (hasPendingWork()) context?.requestPropagation()
    }

    private fun onCcRetract(decisionLevel: Int) {
        pendingConflict = null
        dropPendingAbove(decisionLevel)
        while (undoStack.isNotEmpty() && undoStack.last().level > decisionLevel) {
            when (val undo = undoStack.removeAt(undoStack.lastIndex)) {
                is Undo.CtorIndex -> repCtor.remove(undo.rep)

                is Undo.CtorMove -> {
                    if (undo.previousB < 0) {
                        repCtor.remove(undo.survivingRep)
                    } else {
                        repCtor.put(undo.survivingRep, undo.previousB)
                    }
                    repCtor.put(undo.absorbedRep, undo.movedCtor)
                }

                is Undo.SelectorIndex -> {
                    val list = selectorsByRep[undo.rep]
                    if (list != null && list.size > 0) list.truncateTo(list.size - 1)
                }

                is Undo.SelectorMerge -> selectorsByRep[undo.survivingRep]?.truncateTo(undo.oldSizeB)

                is Undo.TesterTermIndex -> {
                    val list = testersByRep[undo.rep]
                    if (list != null && list.size > 0) list.truncateTo(list.size - 1)
                }

                is Undo.TesterTermMerge -> testersByRep[undo.survivingRep]?.truncateTo(undo.oldSizeB)

                is Undo.TermTrueTester -> {
                    trueTesterOfTerm.remove(undo.term)
                    if (activeTrueTesterTerms.size > 0) {
                        activeTrueTesterTerms.truncateTo(activeTrueTesterTerms.size - 1)
                    }
                }

                is Undo.RepTrueTesterIndex -> repTrueTesterTerm.remove(undo.rep)

                is Undo.RepTrueTesterMove -> {
                    if (undo.previousB < 0) {
                        repTrueTesterTerm.remove(undo.survivingRep)
                    } else {
                        repTrueTesterTerm.put(undo.survivingRep, undo.previousB)
                    }
                    repTrueTesterTerm.put(undo.absorbedRep, undo.movedTerm)
                }

                is Undo.CollapseCursor -> collapseCursor = undo.previousCursor

                is Undo.SplitCursor -> splitCursor = undo.previousCursor
            }
        }
        lateCtors.retractLate(decisionLevel) { indexConstructorAtLevel(it.index, decisionLevel) }
        lateSelectors.retractLate(decisionLevel) { indexSelectorAtLevel(it.index, decisionLevel) }
        lateTesterTerms.retractLate(decisionLevel) { indexTesterTermAtLevel(it.index, decisionLevel) }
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

    private fun checkAcyclicity(context: SearchContext): ComponentCheck? {
        val selectsByArrayRep = buildRelevantArraySelects(context)
            ?: return ComponentCheck.Indeterminate
        // 0 = unvisited, 1 = on active DFS stack, 2 = finished.
        val color = acycColor.also { it.clear() }
        val stackNode = acycStackNode.also { it.clear() }
        val stackEdgeIdx = acycStackEdgeIdx.also { it.clear() }
        val stackEdgeFrom = acycStackEdgeFrom.also { it.clear() }
        val stackEdgeTo = acycStackEdgeTo.also { it.clear() }

        for (i in 0 until nonNullaryCtorApps.size) {
            val startApp = constructorApps[nonNullaryCtorApps[i]]
            if (!isRecursiveSort(startApp.sortId)) continue
            val start = cc.representative(startApp.term)
            if (color.getOrDefault(start, 0) != 0) continue
            val startCtorIdx = repCtor.getOrDefault(start, -1)
            if (startCtorIdx < 0) continue
            if (constructorApps[startCtorIdx].args.isEmpty()) {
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
                val ctorIdx = repCtor.getOrDefault(curRep, -1)
                val app = if (ctorIdx >= 0) constructorApps[ctorIdx] else null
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
                    sorts[targetSort] != null -> repCtor.getOrDefault(nextRep, -1) >= 0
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
                        return ComponentCheck.Infeasible(SearchExplanation(clause.toIntArray()))
                    }
                }
            }
        }
        return null
    }

    private fun ensureExhaustiveness(
        context: SearchContext,
        term: Int,
        spec: DatatypeSortSpec,
    ): ComponentCheck? {
        if (term in exhaustivenessEmitted) return null
        val m = spec.constructors.size
        val table = testerTableFor(term, m)
        for (c in 0 until m) {
            val nullary = spec.nullaryNodes[c]
            if (table[c] < 0) {
                val lit = if (nullary >= 0 && term != nullary) {
                    equalityLiteralProvider(context, term, nullary) ?: return ComponentCheck.Indeterminate
                } else {
                    val variable = context.allocateBoolean() ?: return ComponentCheck.Indeterminate
                    variable shl 1
                }
                bindTesterLiteral(term, c, lit, table)
                takePendingConflict()?.let { return it.toCheck() }
            }
            if (nullary >= 0 && term != nullary && cc.areDisequal(term, nullary)) {
                val lit = table[c]
                val assigned = context.boolValue(lit ushr 1)
                val positive = (lit and 1) == 0
                if (assigned == null || assigned == positive) {
                    val proof = cc.explainDisequality(term, nullary) ?: return ComponentCheck.Indeterminate
                    val res = implyTesterLiteral(context, lit xor 1, proof)
                    if (res !is ComponentResult.Consistent) return res.toCheck()
                }
            }
        }
        val exhaustClause = IntArray(m) { table[it] }
        val exhaustResult = injectLemma(context, exhaustClause)
        if (exhaustResult is ComponentCheck.Indeterminate) return exhaustResult
        if (exhaustResult !is ComponentCheck.Feasible) {
            // Keep level-0 conflicts retryable across repeated checkSat calls; deeper conflicts backtrack cleanly.
            if (context.decisionLevel > 0) exhaustivenessEmitted.add(term)
            return exhaustResult
        }
        exhaustivenessEmitted.add(term)
        return null
    }

    private fun testerTableFor(term: Int, count: Int): IntArray {
        termTesters[term]?.let { return it }
        val table = IntArray(count) { -1 }
        termTesters.put(term, table)
        termsWithTesters.add(term)
        val level = context?.decisionLevel ?: 0
        indexTesterTermAtLevel(term, level)
        if (level > 0) lateTesterTerms.add(LateEntryIndex(term, minSeenLevel = level))
        return table
    }

    private fun bindTesterLiteral(term: Int, ctorIndex: Int, lit: Int, table: IntArray) {
        table[ctorIndex] = lit
        allocatedTesterCount.put(term, allocatedTesterCount.getOrDefault(term, 0) + 1)
        val boolVar = lit ushr 1
        val bucket = testerWatchesByBoolVar[boolVar]
            ?: ArrayList<TesterWatch>(1).also { testerWatchesByBoolVar.put(boolVar, it) }
        bucket.add(TesterWatch(term, ctorIndex, lit))
        val level = context?.decisionLevel ?: 0
        val rep = cc.representative(term)
        if (repCtor.getOrDefault(rep, -1) >= 0) enqueueCtorTesterCheck(term, level)
        val anchor = repTrueTesterTerm.getOrDefault(rep, -1)
        if (anchor >= 0 && anchor != term) enqueueTesterCongruence(term, level)
        if (trueTesterOfTerm.getOrDefault(term, -1) >= 0) enqueueMutexTerm(term, level)
        val ctx = context
        if (ctx != null) {
            val assigned = ctx.boolValue(boolVar)
            if (assigned != null) {
                val assignedLit = if (assigned) boolVar shl 1 else (boolVar shl 1) or 1
                val conflict = onTesterLiteralAssigned(assignedLit, level)
                if (conflict != null) pendingConflict = conflict
            }
            if (hasPendingWork() || pendingConflict != null) ctx.requestPropagation()
        }
    }

    private fun takePendingConflict(): ComponentResult? {
        val conflict = pendingConflict ?: return null
        pendingConflict = null
        return ComponentResult.Conflict(conflict)
    }

    private fun hasPendingWork(): Boolean =
        pendingCtorMerges.isNotEmpty() ||
            pendingTesterConflicts.isNotEmpty() ||
            pendingMutexTerms.isNotEmpty() ||
            pendingCtorTesterTerms.isNotEmpty() ||
            pendingCongruenceTerms.isNotEmpty() ||
            pendingSelectorIndices.isNotEmpty() ||
            pendingExhaustTerms.isNotEmpty()

    private fun enqueueCtorMerge(ctorA: Int, ctorB: Int, level: Int) =
        pendingCtorMerges.add(ctorA, ctorB, level)

    private fun enqueueTesterClassConflict(termA: Int, termB: Int, level: Int) =
        pendingTesterConflicts.add(termA, termB, level)

    private fun enqueueMutexTerm(term: Int, level: Int) = pendingMutexTerms.add(term, level)

    private fun enqueueCtorTesterCheck(term: Int, level: Int) = pendingCtorTesterTerms.add(term, level)

    private fun enqueueTesterCongruence(term: Int, level: Int) = pendingCongruenceTerms.add(term, level)

    private fun enqueueSelectorCheck(selIdx: Int, level: Int) = pendingSelectorIndices.add(selIdx, level)

    private fun enqueueExhaustivenessCheck(term: Int, level: Int) = pendingExhaustTerms.add(term, level)

    private fun dropPendingAbove(decisionLevel: Int) {
        pendingCtorMerges.retractAbove(decisionLevel)
        pendingTesterConflicts.retractAbove(decisionLevel)
        pendingMutexTerms.retractAbove(decisionLevel)
        pendingCtorTesterTerms.retractAbove(decisionLevel)
        pendingCongruenceTerms.retractAbove(decisionLevel)
        pendingSelectorIndices.retractAbove(decisionLevel)
        pendingExhaustTerms.retractAbove(decisionLevel)
    }

    private class IntLevelQueue {
        private val items = IntArrayList()
        private val levels = IntArrayList()
        private var head = 0

        fun isNotEmpty(): Boolean = head < items.size
        fun atHead(): Int = items[head]
        fun advance() {
            head++
        }

        fun add(item: Int, level: Int) {
            items.add(item)
            levels.add(level)
        }

        fun clear() {
            items.clear()
            levels.clear()
            head = 0
        }

        fun retractAbove(decisionLevel: Int) {
            var end = items.size
            while (end > head && levels[end - 1] > decisionLevel) end--
            if (end < items.size) {
                items.truncateTo(end)
                levels.truncateTo(end)
            }
            if (items.size == head) clear()
        }
    }

    private class IntPairLevelQueue {
        private val first = IntArrayList()
        private val second = IntArrayList()
        private val levels = IntArrayList()
        private var head = 0

        fun isNotEmpty(): Boolean = head < first.size
        fun firstAtHead(): Int = first[head]
        fun secondAtHead(): Int = second[head]
        fun advance() {
            head++
        }

        fun add(a: Int, b: Int, level: Int) {
            first.add(a)
            second.add(b)
            levels.add(level)
        }

        fun clear() {
            first.clear()
            second.clear()
            levels.clear()
            head = 0
        }

        fun retractAbove(decisionLevel: Int) {
            var end = first.size
            while (end > head && levels[end - 1] > decisionLevel) end--
            if (end < first.size) {
                first.truncateTo(end)
                second.truncateTo(end)
                levels.truncateTo(end)
            }
            if (first.size == head) clear()
        }
    }

    private fun literalTrue(context: SearchContext, literal: Int): Boolean {
        val assigned = context.boolValue(literal ushr 1) ?: return false
        return if ((literal and 1) == 0) assigned else !assigned
    }

    private fun literalFalse(context: SearchContext, literal: Int): Boolean {
        val assigned = context.boolValue(literal ushr 1) ?: return false
        return if ((literal and 1) == 0) !assigned else assigned
    }

    private class ArraySelectEdge(val array: Int, val term: Int)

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

    private class TesterWatch(
        val term: Int,
        val ctorIndex: Int,
        val lit: Int,
    )

    private class LateEntryIndex(
        val index: Int,
        override var minSeenLevel: Int,
    ) : LateEntry

    private sealed interface Undo {
        val level: Int

        class CtorIndex(override val level: Int, val rep: Int) : Undo
        class CtorMove(
            override val level: Int,
            val absorbedRep: Int,
            val survivingRep: Int,
            val movedCtor: Int,
            val previousB: Int,
        ) : Undo

        class SelectorIndex(override val level: Int, val rep: Int) : Undo
        class SelectorMerge(override val level: Int, val survivingRep: Int, val oldSizeB: Int) : Undo
        class TesterTermIndex(override val level: Int, val rep: Int) : Undo
        class TesterTermMerge(override val level: Int, val survivingRep: Int, val oldSizeB: Int) : Undo
        class TermTrueTester(override val level: Int, val term: Int) : Undo
        class RepTrueTesterIndex(override val level: Int, val rep: Int) : Undo
        class RepTrueTesterMove(
            override val level: Int,
            val absorbedRep: Int,
            val survivingRep: Int,
            val movedTerm: Int,
            val previousB: Int,
        ) : Undo

        class CollapseCursor(override val level: Int, val previousCursor: Int) : Undo
        class SplitCursor(override val level: Int, val previousCursor: Int) : Undo
    }
}
