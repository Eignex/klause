package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap

/** Immutable equivalence-class snapshot produced by [CongruenceClosureComponent.snapshotModel]. */
class CongruenceModel internal constructor(
    private val representatives: IntArray,
    private val sorts: IntArray,
) {
    /** Number of terms represented in this snapshot. */
    val termCount: Int get() = representatives.size

    /** Canonical equivalence-class representative of [term]. */
    fun representative(term: Int): Int = representatives[term]

    /** Sort identifier recorded for [term]. */
    fun sortOf(term: Int): Int = sorts[term]

    /** True when [a] and [b] belong to the same equivalence class in this model. */
    fun areEqual(a: Int, b: Int): Boolean = representatives[a] == representatives[b]
}

/**
 * Live, backtrackable, proof-producing congruence-closure [SearchComponent] for uninterpreted
 * functions and equality.
 *
 * Terms and function symbols are allocated permanently and survive backtracking and restarts.
 * Asserted equality and disequality literals propagate implied equalities and produce minimal
 * proof-forest conflict clauses for shared CDCL learning.
 */
class CongruenceClosureComponent : SearchComponent {
    private val cc = CongruenceClosure()
    private val termSorts = IntArrayList()
    private val termHeadSymbol = IntArrayList()
    private val termArgLists = ArrayList<IntArray?>()
    private val eqWatchesByRep = ArrayList<IntArrayList>()
    private val diseqsByRep = ArrayList<IntArrayList>()

    private val eqWatches = ArrayList<EqualityWatch>()
    private val eqWatchesByBoolVar = MutableIntObjectMap<ArrayList<Int>>()
    private val canonicalEqLiterals = MutableLongIntMap()
    private val lateEqWatches = ArrayList<LateEqWatch>()

    private val activeDiseqs = ArrayList<ActiveDiseq>()
    private val unconditionalEqualities = ArrayList<UnconditionalEdge>()
    private val unconditionalDisequalities = ArrayList<UnconditionalEdge>()

    // Distinct interpreted constants per group: if two distinct terms in the same group merge, conflict.
    private val distinctGroupOfTerm = MutableIntIntMap()
    private val distinctRepByGroup = MutableIntObjectMap<MutableIntIntMap>()
    private val lateDistinctConstants = ArrayList<LateDistinct>()
    private val watchUndoStack = ArrayList<WatchUndo>()

    private val pendingPropLits = IntArrayList()
    private val pendingPropA = IntArrayList()
    private val pendingPropB = IntArrayList()
    private var pendingConflict: SearchExplanation? = null

    private val mergeListeners = ArrayList<(absorbedRep: Int, survivingRep: Int) -> Unit>()
    private val retractListeners = ArrayList<(decisionLevel: Int) -> Unit>()
    private var context: SearchContext? = null
    private var pendingLateRecheck = false

    /** Number of allocated E-graph nodes (including internal curried application nodes). */
    val termCount: Int get() = cc.nodeCount

    /** Allocate a fresh uninterpreted constant of [sort] and return its term id. */
    fun addConstant(sort: Int = 0): Int {
        val id = cc.addConstant()
        registerNodeMetadata(id, sort, headSymbol = -1, args = null)
        return id
    }

    /** Allocate a fresh uninterpreted function head symbol id for use with [addApplication]. */
    fun addFunctionSymbol(): Int {
        val id = cc.addConstant()
        registerNodeMetadata(id, sort = FUNCTION_HEAD_SORT, headSymbol = id, args = null)
        return id
    }

    /**
     * Intern an n-ary application `symbol(args...)` of [sort] through curried binary nodes and return
     * its term id.
     */
    fun addApplication(symbol: Int, args: IntArray, sort: Int = 0): Int {
        require(symbol in 0 until cc.nodeCount) { "function symbol $symbol out of range" }
        if (args.isEmpty()) return symbol
        var current = symbol
        for (i in args.indices) {
            val arg = args[i]
            require(arg in 0 until cc.nodeCount) { "argument $arg out of range" }
            val isFinal = i == args.lastIndex
            val before = cc.nodeCount
            val next = cc.addApp(current, arg)
            if (next >= before) {
                registerNodeMetadata(
                    next,
                    sort = if (isFinal) sort else PARTIAL_APP_SORT,
                    headSymbol = if (isFinal) symbol else -1,
                    args = if (isFinal) args.copyOf() else null,
                )
            }
            current = next
        }
        if (cc.hasPendingMerges()) context?.requestPropagation()
        return current
    }

    /** Intern a higher-order binary application `func(arg)` of [sort] and return its term id. */
    fun addApply(func: Int, arg: Int, sort: Int = 0): Int {
        require(func in 0 until cc.nodeCount && arg in 0 until cc.nodeCount) { "apply operand out of range" }
        val before = cc.nodeCount
        val id = cc.addApp(func, arg)
        if (id >= before) {
            registerNodeMetadata(id, sort = sort, headSymbol = -1, args = null)
        }
        if (cc.hasPendingMerges()) context?.requestPropagation()
        return id
    }

    /**
     * Mark [term] as a distinct interpreted value within [group]. Merging any two distinct terms in the
     * same group produces an immediate proof-forest conflict.
     */
    fun markDistinctConstant(term: Int, group: Int = 0) {
        require(term in 0 until cc.nodeCount) { "term $term out of range" }
        require(group >= 0) { "distinct group must be non-negative" }
        distinctGroupOfTerm.put(term, group)
        val level = context?.decisionLevel ?: 0
        indexDistinctAtLevel(term, group, level)
        if (level > 0) lateDistinctConstants.add(LateDistinct(term, group, level))
    }

    private fun indexDistinctAtLevel(term: Int, group: Int, level: Int) {
        val rep = cc.find(term)
        val groupMap = distinctRepByGroup[group]
            ?: MutableIntIntMap().also { distinctRepByGroup.put(group, it) }
        val existing = groupMap.getOrDefault(rep, -1)
        if (existing < 0) {
            groupMap.put(rep, term)
            if (level > 0) watchUndoStack.add(WatchUndo.DistinctIndex(level, group, rep))
        } else if (existing != term) {
            val proof = cc.explainEquality(existing, term) ?: IntArray(0)
            pendingConflict = SearchExplanation(proof)
            context?.requestPropagation()
        }
    }

    /**
     * Bind Boolean [literal] to `lhs = rhs`. When [literal] holds, [lhs] and [rhs] are merged.
     * When [reified] is true, asserting `literal xor 1` enforces `lhs != rhs` and deriving `lhs = rhs`
     * by congruence or transitivity propagates [literal] with a proof-forest reason.
     */
    fun addEqualityLiteral(literal: Int, lhs: Int, rhs: Int, reified: Boolean = true): Boolean {
        if (literal < 0 || lhs !in 0 until cc.nodeCount || rhs !in 0 until cc.nodeCount) return false
        val index = eqWatches.size
        val watch = EqualityWatch(literal, lhs, rhs, reified)
        eqWatches.add(watch)
        val boolVar = literal ushr 1
        val bucket = eqWatchesByBoolVar[boolVar]
            ?: ArrayList<Int>().also { eqWatchesByBoolVar.put(boolVar, it) }
        bucket.add(index)
        val level = context?.decisionLevel ?: 0
        if (reified) {
            indexEqWatchAtLevel(index, level)
        }
        if (level > 0) lateEqWatches.add(LateEqWatch(index, level))
        val ctx = context
        if (ctx != null) {
            activateEqWatchIfAssigned(watch, ctx)
            if (reified && cc.areEqual(lhs, rhs)) {
                val value = ctx.boolValue(boolVar)
                val positive = (literal and 1) == 0
                if (value == null || value != positive) {
                    queuePropagation(literal, lhs, rhs)
                    ctx.requestPropagation()
                }
            }
        }
        return true
    }

    /**
     * Return or allocate a canonical Boolean literal for `lhs = rhs`, bound with `reified = true`.
     *
     * Returns `null` when dynamic Boolean allocation is unavailable or either term id is invalid.
     */
    fun equalityLiteral(context: SearchContext, lhs: Int, rhs: Int): Int? {
        if (lhs !in 0 until cc.nodeCount || rhs !in 0 until cc.nodeCount) return null
        val key = CongruenceClosure.unorderedPair(lhs, rhs)
        val existing = canonicalEqLiterals.getOrDefault(key, -1)
        if (existing >= 0) return existing
        val variable = context.allocateBoolean() ?: return null
        val literal = variable shl 1
        if (!addEqualityLiteral(literal, lhs, rhs, reified = true)) return null
        canonicalEqLiterals.put(key, literal)
        return literal
    }

    /** Add an unconditional root-valid equality `lhs = rhs`. */
    fun addUnconditionalEquality(lhs: Int, rhs: Int): Boolean {
        if (lhs !in 0 until cc.nodeCount || rhs !in 0 until cc.nodeCount) return false
        unconditionalEqualities.add(UnconditionalEdge(lhs, rhs, appliedLevel = -1))
        context?.requestPropagation()
        return true
    }

    /** Add an unconditional root-valid disequality `lhs != rhs`. */
    fun addUnconditionalDisequality(lhs: Int, rhs: Int): Boolean {
        if (lhs !in 0 until cc.nodeCount || rhs !in 0 until cc.nodeCount) return false
        unconditionalDisequalities.add(UnconditionalEdge(lhs, rhs, appliedLevel = -1))
        context?.requestPropagation()
        return true
    }

    /** Sort identifier recorded for [term]. */
    fun sortOf(term: Int): Int = termSorts[term]

    /** Head function symbol recorded for an n-ary application [term], or `-1` if not an n-ary application. */
    fun headSymbolOf(term: Int): Int = termHeadSymbol[term]

    /** Defensive copy of the argument ids recorded for an n-ary application [term], or `null` otherwise. */
    fun argumentsOf(term: Int): IntArray? = termArgLists[term]?.copyOf()

    /** Current canonical equivalence-class representative of [term]. */
    fun representative(term: Int): Int = cc.find(term)

    /** True when [a] and [b] are currently in the same equivalence class. */
    fun areEqual(a: Int, b: Int): Boolean = cc.areEqual(a, b)

    /** True when an active disequality or distinct-constant axiom separates [a] and [b]. */
    fun areDisequal(a: Int, b: Int): Boolean =
        findActiveDisequality(a, b) != null || findDistinctConflictPair(a, b) != null

    /** Members currently in [term]'s equivalence class. */
    fun classMembers(term: Int): IntArray {
        val list = cc.classMembersOf(cc.find(term))
        return IntArray(list.size) { list[it] }
    }

    /**
     * Negated premise literals justifying `a == b`, or `null` when [a] and [b] are not currently equal.
     */
    fun explainEquality(a: Int, b: Int): IntArray? = cc.explainEquality(a, b, ::chargeContext)

    /**
     * Negated premise literals justifying `a != b`, or `null` when no active disequality or distinct
     * constant separates [a] and [b].
     */
    fun explainDisequality(a: Int, b: Int): IntArray? {
        val diseq = findActiveDisequality(a, b)
        if (diseq != null) {
            val lits = IntHashSet()
            if (diseq.literal >= 0) lits.add(diseq.literal xor 1)
            val repA = cc.find(a)
            val lhsMatch = cc.find(diseq.lhs) == repA
            val p1 = cc.explainEquality(a, if (lhsMatch) diseq.lhs else diseq.rhs, ::chargeContext) ?: return null
            val p2 = cc.explainEquality(b, if (lhsMatch) diseq.rhs else diseq.lhs, ::chargeContext) ?: return null
            for (lit in p1) lits.add(lit)
            for (lit in p2) lits.add(lit)
            return lits.toIntArray()
        }
        val distinctPair = findDistinctConflictPair(a, b) ?: return null
        val lits = IntHashSet()
        val p1 = cc.explainEquality(a, distinctPair.first, ::chargeContext) ?: return null
        val p2 = cc.explainEquality(b, distinctPair.second, ::chargeContext) ?: return null
        for (lit in p1) lits.add(lit)
        for (lit in p2) lits.add(lit)
        return lits.toIntArray()
    }

    /** Capture an immutable equivalence-class snapshot of the current consistent state. */
    fun snapshotModel(): CongruenceModel {
        val count = cc.nodeCount
        val reps = IntArray(count) { cc.find(it) }
        val sorts = IntArray(count) { termSorts[it] }
        return CongruenceModel(reps, sorts)
    }

    internal fun addMergeListener(listener: (absorbedRep: Int, survivingRep: Int) -> Unit) {
        mergeListeners.add(listener)
    }

    internal fun addRetractListener(listener: (decisionLevel: Int) -> Unit) {
        retractListeners.add(listener)
    }

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        if (context.cancelled()) return ComponentResult.Indeterminate
        if (eqWatches.isNotEmpty()) pendingLateRecheck = true
        return propagate(context)
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        this.context = context
        if (context.cancelled()) return ComponentResult.Indeterminate
        if (decision !is SearchDecision.Bool) return ComponentResult.Consistent
        syncLevel(context.decisionLevel)
        val conflict = applyBoolLiteral(decision.literal, context.decisionLevel)
        return if (conflict != null) ComponentResult.Conflict(conflict) else ComponentResult.Consistent
    }

    override fun retract(decisionLevel: Int) {
        pendingConflict = null
        clearPendingPropagations()
        while (watchUndoStack.isNotEmpty() && watchUndoStack.last().level > decisionLevel) {
            when (val undo = watchUndoStack.removeAt(watchUndoStack.lastIndex)) {
                is WatchUndo.EqWatchIndex -> {
                    if (undo.repR >= 0) eqWatchesByRep[undo.repR].truncateTo(eqWatchesByRep[undo.repR].size - 1)
                    eqWatchesByRep[undo.repL].truncateTo(eqWatchesByRep[undo.repL].size - 1)
                }

                is WatchUndo.EqWatchMerge -> eqWatchesByRep[undo.repB].truncateTo(undo.oldSizeB)

                is WatchUndo.DiseqAdd -> {
                    diseqsByRep[undo.repR].truncateTo(diseqsByRep[undo.repR].size - 1)
                    diseqsByRep[undo.repL].truncateTo(diseqsByRep[undo.repL].size - 1)
                }

                is WatchUndo.DiseqMerge -> diseqsByRep[undo.repB].truncateTo(undo.oldSizeB)

                is WatchUndo.DistinctIndex -> distinctRepByGroup[undo.group]?.remove(undo.rep)

                is WatchUndo.DistinctMove -> {
                    val map = distinctRepByGroup[undo.group]
                    if (map != null) {
                        if (undo.previousValueB < 0) {
                            map.remove(undo.repB)
                        } else {
                            map.put(undo.repB, undo.previousValueB)
                        }
                        map.put(undo.repA, undo.movedTerm)
                    }
                }
            }
        }
        while (activeDiseqs.isNotEmpty() && activeDiseqs.last().level > decisionLevel) {
            activeDiseqs.removeAt(activeDiseqs.lastIndex)
        }
        if (cc.currentLevel > decisionLevel) cc.retract(decisionLevel)
        for (edge in unconditionalEqualities) {
            if (edge.appliedLevel > decisionLevel) edge.appliedLevel = -1
        }
        for (edge in unconditionalDisequalities) {
            if (edge.appliedLevel > decisionLevel) edge.appliedLevel = -1
        }
        if (lateEqWatches.isNotEmpty()) {
            var write = 0
            for (index in lateEqWatches.indices) {
                val late = lateEqWatches[index]
                if (late.minSeenLevel > decisionLevel) {
                    late.minSeenLevel = decisionLevel
                    if (eqWatches[late.watchIndex].reified) {
                        indexEqWatchAtLevel(late.watchIndex, decisionLevel)
                    }
                    pendingLateRecheck = true
                }
                if (late.minSeenLevel > 0) lateEqWatches[write++] = late
            }
            while (lateEqWatches.size > write) lateEqWatches.removeAt(lateEqWatches.lastIndex)
        }
        if (lateDistinctConstants.isNotEmpty()) {
            var write = 0
            for (index in lateDistinctConstants.indices) {
                val late = lateDistinctConstants[index]
                if (late.minSeenLevel > decisionLevel) {
                    late.minSeenLevel = decisionLevel
                    indexDistinctAtLevel(late.term, late.group, decisionLevel)
                }
                if (late.minSeenLevel > 0) lateDistinctConstants[write++] = late
            }
            while (lateDistinctConstants.size > write) {
                lateDistinctConstants.removeAt(lateDistinctConstants.lastIndex)
            }
        }
        for (listener in retractListeners) listener(decisionLevel)
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (context.cancelled()) return ComponentResult.Indeterminate
        pendingConflict?.let { conflict ->
            pendingConflict = null
            return ComponentResult.Conflict(conflict)
        }
        syncLevel(context.decisionLevel)
        if (pendingLateRecheck) {
            pendingLateRecheck = false
            recheckAssignedEqWatches(context)
            pendingConflict?.let { conflict ->
                pendingConflict = null
                return ComponentResult.Conflict(conflict)
            }
        }
        for (edge in unconditionalEqualities) {
            if (edge.appliedLevel < 0) {
                cc.enqueueEquality(edge.lhs, edge.rhs, CongruenceClosure.ROOT_REASON)
                edge.appliedLevel = context.decisionLevel
            }
        }
        for (edge in unconditionalDisequalities) {
            if (edge.appliedLevel < 0) {
                val conflict = assertDisequality(
                    edge.lhs,
                    edge.rhs,
                    CongruenceClosure.ROOT_REASON,
                    context.decisionLevel,
                )
                if (conflict != null) return ComponentResult.Conflict(conflict)
                edge.appliedLevel = context.decisionLevel
            }
        }
        while (cc.hasPendingMerges() || pendingPropLits.size > 0) {
            if (cc.hasPendingMerges()) {
                val ok = cc.propagate(
                    charge = ::chargeContext,
                    cancelled = context::cancelled,
                    onMerge = { repA, repB -> handleMerge(repA, repB, context.decisionLevel) },
                )
                if (!ok) {
                    pendingConflict?.let { conflict ->
                        pendingConflict = null
                        return ComponentResult.Conflict(conflict)
                    }
                    return ComponentResult.Indeterminate
                }
            }
            if (pendingPropLits.size > 0) {
                val drained = drainPropagations(context)
                if (drained !is ComponentResult.Consistent) return drained
            }
        }
        return ComponentResult.Consistent
    }

    override fun check(context: SearchContext): ComponentCheck {
        this.context = context
        if (context.cancelled()) return ComponentCheck.Indeterminate
        return when (val propagated = propagate(context)) {
            ComponentResult.Consistent -> ComponentCheck.Feasible
            is ComponentResult.Conflict -> ComponentCheck.Infeasible(propagated.explanation)
            ComponentResult.Indeterminate -> ComponentCheck.Indeterminate
        }
    }

    private fun registerNodeMetadata(id: Int, sort: Int, headSymbol: Int, args: IntArray?) {
        termSorts.add(sort)
        termHeadSymbol.add(headSymbol)
        termArgLists.add(args)
        eqWatchesByRep.add(IntArrayList(2))
        diseqsByRep.add(IntArrayList(2))
        check(termSorts.size == id + 1)
    }

    private fun syncLevel(level: Int) {
        if (level > cc.currentLevel) cc.setLevel(level)
    }

    private fun chargeContext(work: Long) {
        context?.executionControls?.cancellation?.charge(work)
    }

    private fun indexEqWatchAtLevel(watchIndex: Int, level: Int) {
        val watch = eqWatches[watchIndex]
        val repL = cc.find(watch.lhs)
        val repR = cc.find(watch.rhs)
        eqWatchesByRep[repL].add(watchIndex)
        if (repR != repL) eqWatchesByRep[repR].add(watchIndex)
        if (level > 0) {
            watchUndoStack.add(WatchUndo.EqWatchIndex(level, repL, if (repR != repL) repR else -1))
        }
    }

    private fun activateEqWatchIfAssigned(watch: EqualityWatch, context: SearchContext) {
        val value = context.boolValue(watch.literal ushr 1) ?: return
        val positive = (watch.literal and 1) == 0
        syncLevel(context.decisionLevel)
        if (value == positive) {
            cc.enqueueEquality(watch.lhs, watch.rhs, watch.literal)
            context.requestPropagation()
        } else if (watch.reified) {
            val conflict = assertDisequality(watch.lhs, watch.rhs, watch.literal xor 1, context.decisionLevel)
            if (conflict != null) pendingConflict = conflict
            context.requestPropagation()
        }
    }

    private fun recheckAssignedEqWatches(context: SearchContext) {
        for (watch in eqWatches) {
            val value = context.boolValue(watch.literal ushr 1)
            val positive = (watch.literal and 1) == 0
            if (value == null) {
                if (watch.reified && cc.areEqual(watch.lhs, watch.rhs)) {
                    queuePropagation(watch.literal, watch.lhs, watch.rhs)
                }
            } else if (value == positive) {
                if (!cc.areEqual(watch.lhs, watch.rhs)) {
                    cc.enqueueEquality(watch.lhs, watch.rhs, watch.literal)
                }
            } else if (watch.reified) {
                if (!hasExactActiveDiseq(watch.lhs, watch.rhs, watch.literal xor 1)) {
                    val conflict = assertDisequality(watch.lhs, watch.rhs, watch.literal xor 1, context.decisionLevel)
                    if (conflict != null) {
                        pendingConflict = conflict
                        return
                    }
                }
            }
        }
    }

    private fun hasExactActiveDiseq(lhs: Int, rhs: Int, lit: Int): Boolean {
        for (d in activeDiseqs) {
            if (d.literal == lit && d.lhs == lhs && d.rhs == rhs) return true
        }
        return false
    }

    private fun assertDisequality(lhs: Int, rhs: Int, literal: Int, level: Int): SearchExplanation? {
        if (cc.areEqual(lhs, rhs)) {
            return buildDiseqConflict(lhs, rhs, literal)
        }
        val index = activeDiseqs.size
        activeDiseqs.add(ActiveDiseq(lhs, rhs, literal, level))
        val repL = cc.find(lhs)
        val repR = cc.find(rhs)
        diseqsByRep[repL].add(index)
        diseqsByRep[repR].add(index)
        watchUndoStack.add(WatchUndo.DiseqAdd(level, repL, repR))
        return null
    }

    private fun handleMerge(repA: Int, repB: Int, level: Int): Boolean {
        // 1. Check distinct interpreted constants across all registered groups.
        var distinctConflict = false
        distinctRepByGroup.forEach { group, groupMap ->
            if (distinctConflict) return@forEach
            val termA = groupMap.getOrDefault(repA, -1)
            if (termA >= 0) {
                val termB = groupMap.getOrDefault(repB, -1)
                if (termB >= 0 && termB != termA) {
                    val proof = cc.explainEquality(termA, termB, ::chargeContext) ?: IntArray(0)
                    pendingConflict = SearchExplanation(proof)
                    distinctConflict = true
                } else {
                    groupMap.remove(repA)
                    groupMap.put(repB, termA)
                    watchUndoStack.add(WatchUndo.DistinctMove(level, group, repA, repB, termA, termB))
                }
            }
        }
        if (distinctConflict) return false

        // 2. Check active disequalities attached to the absorbed class.
        val diseqsA = diseqsByRep[repA]
        val diseqsB = diseqsByRep[repB]
        val oldDiseqSizeB = diseqsB.size
        for (i in 0 until diseqsA.size) {
            val idx = diseqsA[i]
            val diseq = activeDiseqs[idx]
            if (cc.areEqual(diseq.lhs, diseq.rhs)) {
                pendingConflict = buildDiseqConflict(diseq.lhs, diseq.rhs, diseq.literal)
                diseqsB.truncateTo(oldDiseqSizeB)
                return false
            }
            diseqsB.add(idx)
        }
        if (diseqsB.size != oldDiseqSizeB) {
            watchUndoStack.add(WatchUndo.DiseqMerge(level, repB, oldDiseqSizeB))
        }

        // 3. Check watched equality literals attached to the absorbed class.
        val watchesA = eqWatchesByRep[repA]
        val watchesB = eqWatchesByRep[repB]
        val oldWatchSizeB = watchesB.size
        for (i in 0 until watchesA.size) {
            val idx = watchesA[i]
            val watch = eqWatches[idx]
            if (cc.areEqual(watch.lhs, watch.rhs)) {
                queuePropagation(watch.literal, watch.lhs, watch.rhs)
            } else {
                watchesB.add(idx)
            }
        }
        if (watchesB.size != oldWatchSizeB) {
            watchUndoStack.add(WatchUndo.EqWatchMerge(level, repB, oldWatchSizeB))
        }

        // 4. Notify peer components (equality sharing, arrays, etc.).
        for (listener in mergeListeners) listener(repA, repB)
        return true
    }

    private fun buildDiseqConflict(lhs: Int, rhs: Int, diseqLiteral: Int): SearchExplanation {
        val eqProof = cc.explainEquality(lhs, rhs, ::chargeContext) ?: IntArray(0)
        if (diseqLiteral < 0) return SearchExplanation(eqProof)
        val negDiseq = diseqLiteral xor 1
        for (lit in eqProof) {
            if (lit == negDiseq) return SearchExplanation(eqProof)
        }
        val combined = IntArray(eqProof.size + 1)
        eqProof.copyInto(combined)
        combined[eqProof.size] = negDiseq
        return SearchExplanation(combined)
    }

    private fun queuePropagation(literal: Int, lhs: Int, rhs: Int) {
        pendingPropLits.add(literal)
        pendingPropA.add(lhs)
        pendingPropB.add(rhs)
    }

    private fun clearPendingPropagations() {
        pendingPropLits.clear()
        pendingPropA.clear()
        pendingPropB.clear()
    }

    private fun applyBoolLiteral(literal: Int, level: Int): SearchExplanation? {
        val bucket = eqWatchesByBoolVar[literal ushr 1] ?: return null
        for (watchIdx in bucket) {
            val watch = eqWatches[watchIdx]
            if (literal == watch.literal) {
                cc.enqueueEquality(watch.lhs, watch.rhs, watch.literal)
            } else if (watch.reified && literal == (watch.literal xor 1)) {
                val conflict = assertDisequality(watch.lhs, watch.rhs, literal, level)
                if (conflict != null) return conflict
            }
        }
        return null
    }

    private fun drainPropagations(context: SearchContext): ComponentResult {
        var index = 0
        while (index < pendingPropLits.size) {
            if (context.cancelled()) {
                clearPendingPropagations()
                return ComponentResult.Indeterminate
            }
            val literal = pendingPropLits[index]
            val lhs = pendingPropA[index]
            val rhs = pendingPropB[index]
            index++
            val assigned = context.boolValue(literal ushr 1)
            val positive = (literal and 1) == 0
            if (assigned == positive) continue
            val proof = cc.explainEquality(lhs, rhs, ::chargeContext) ?: continue
            if (assigned != null) {
                val conflict = if (literal in proof) proof else IntArray(proof.size + 1).also {
                    proof.copyInto(it)
                    it[proof.size] = literal
                }
                clearPendingPropagations()
                return ComponentResult.Conflict(SearchExplanation(conflict))
            }
            val clause = IntArray(proof.size + 1)
            proof.copyInto(clause)
            clause[proof.size] = literal
            val res = context.imply(literal, SearchExplanation(clause))
            if (res !is ComponentResult.Consistent) {
                clearPendingPropagations()
                return res
            }
            // SearchSession skips self-delivery of implied literals, so activate peer watches on this variable.
            val peerConflict = applyBoolLiteral(literal, context.decisionLevel)
            if (peerConflict != null) {
                clearPendingPropagations()
                return ComponentResult.Conflict(peerConflict)
            }
        }
        clearPendingPropagations()
        return ComponentResult.Consistent
    }

    private fun findActiveDisequality(a: Int, b: Int): ActiveDiseq? {
        val repA = cc.find(a)
        val repB = cc.find(b)
        if (repA == repB) return null
        val list = if (diseqsByRep[repA].size <= diseqsByRep[repB].size) diseqsByRep[repA] else diseqsByRep[repB]
        for (i in 0 until list.size) {
            val diseq = activeDiseqs[list[i]]
            val dl = cc.find(diseq.lhs)
            val dr = cc.find(diseq.rhs)
            if ((dl == repA && dr == repB) || (dl == repB && dr == repA)) return diseq
        }
        return null
    }

    private fun findDistinctConflictPair(a: Int, b: Int): Pair<Int, Int>? {
        val repA = cc.find(a)
        val repB = cc.find(b)
        if (repA == repB) return null
        var found: Pair<Int, Int>? = null
        distinctRepByGroup.forEach { _, groupMap ->
            if (found != null) return@forEach
            val termA = groupMap.getOrDefault(repA, -1)
            val termB = groupMap.getOrDefault(repB, -1)
            if (termA >= 0 && termB >= 0 && termA != termB) {
                found = termA to termB
            }
        }
        return found
    }

    private data class EqualityWatch(val literal: Int, val lhs: Int, val rhs: Int, val reified: Boolean)
    private class LateEqWatch(val watchIndex: Int, var minSeenLevel: Int)
    private class LateDistinct(val term: Int, val group: Int, var minSeenLevel: Int)
    private data class ActiveDiseq(val lhs: Int, val rhs: Int, val literal: Int, val level: Int)
    private class UnconditionalEdge(val lhs: Int, val rhs: Int, var appliedLevel: Int)

    private sealed interface WatchUndo {
        val level: Int

        class EqWatchIndex(override val level: Int, val repL: Int, val repR: Int) : WatchUndo
        class EqWatchMerge(override val level: Int, val repB: Int, val oldSizeB: Int) : WatchUndo
        class DiseqAdd(override val level: Int, val repL: Int, val repR: Int) : WatchUndo
        class DiseqMerge(override val level: Int, val repB: Int, val oldSizeB: Int) : WatchUndo
        class DistinctIndex(override val level: Int, val group: Int, val rep: Int) : WatchUndo
        class DistinctMove(
            override val level: Int,
            val group: Int,
            val repA: Int,
            val repB: Int,
            val movedTerm: Int,
            val previousValueB: Int,
        ) : WatchUndo
    }

    private companion object {
        const val FUNCTION_HEAD_SORT = -1
        const val PARTIAL_APP_SORT = -2
    }
}
