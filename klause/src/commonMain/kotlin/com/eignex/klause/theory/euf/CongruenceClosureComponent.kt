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
    private val eqWatchesByRep = ArrayList<IntArrayList>()
    private val diseqsByRep = ArrayList<IntArrayList>()

    private val eqWatches = ArrayList<EqualityWatch>()
    private val eqWatchesByBoolVar = MutableIntObjectMap<ArrayList<Int>>()
    private val canonicalEqLiterals = MutableLongIntMap()
    private val lateEqWatches = ArrayList<LateEqWatch>()
    private val pendingRecheckWatches = IntArrayList()

    private val activeDiseqs = ArrayList<ActiveDiseq>()
    private val unconditionalEqualities = ArrayList<UnconditionalEdge>()

    // Distinct interpreted constants per group: if two distinct terms in the same group merge, conflict.
    private val distinctRepByGroup = MutableIntObjectMap<MutableIntIntMap>()
    private val distinctGroupsByRep = ArrayList<IntArrayList>()
    private val lateDistinctConstants = ArrayList<LateDistinct>()
    private var nextAutoDistinctGroup = INITIAL_AUTO_DISTINCT_GROUP
    private val watchUndoLevel = IntArrayList()
    private val watchUndoKind = IntArrayList()
    private val watchUndoA = IntArrayList()
    private val watchUndoB = IntArrayList()
    private val watchUndoC = IntArrayList()
    private val watchUndoD = IntArrayList()
    private val watchUndoE = IntArrayList()
    private var pendingUnconditionalCount = 0

    private val pendingPropLits = IntArrayList()
    private val pendingPropA = IntArrayList()
    private val pendingPropB = IntArrayList()
    private var pendingConflict: SearchExplanation? = null
    private var rootDistinctConflict: SearchExplanation? = null

    private val mergeListeners = ArrayList<(absorbedRep: Int, survivingRep: Int) -> Unit>()
    private val retractListeners = ArrayList<(decisionLevel: Int) -> Unit>()
    private val diseqListeners = ArrayList<(lhs: Int, rhs: Int, level: Int) -> Unit>()
    private val distinctConstantListeners = ArrayList<(term: Int, group: Int) -> Unit>()
    private val applicationListeners = ArrayList<(symbol: Int, args: IntArray) -> Unit>()
    private var context: SearchContext? = null
    private var pendingInitRecheck = false

    /** Number of allocated E-graph nodes (including internal curried application nodes). */
    val termCount: Int get() = cc.nodeCount

    /** Allocate a fresh uninterpreted constant of [sort] and return its term id. */
    fun addConstant(sort: Int = 0): Int {
        val id = cc.addConstant()
        registerNodeMetadata(id, sort)
        return id
    }

    /** Allocate a fresh uninterpreted function head symbol id for use with [addApplication]. */
    fun addFunctionSymbol(): Int {
        val id = cc.addConstant()
        registerNodeMetadata(id, FUNCTION_HEAD_SORT)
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
            if (next >= before) registerNodeMetadata(next, if (isFinal) sort else PARTIAL_APP_SORT)
            current = next
        }
        if (cc.hasPendingMerges()) context?.requestPropagation()
        for (i in 0 until applicationListeners.size) applicationListeners[i](symbol, args)
        return current
    }

    internal fun allocateDistinctGroup(): Int = nextAutoDistinctGroup++

    /**
     * Mark [term] as a distinct interpreted value within [group]. Merging any two distinct terms in the
     * same group produces an immediate proof-forest conflict.
     */
    fun markDistinctConstant(term: Int, group: Int = 0) {
        require(term in 0 until cc.nodeCount) { "term $term out of range" }
        require(group >= 0) { "distinct group must be non-negative" }
        if (group >= nextAutoDistinctGroup) nextAutoDistinctGroup = group + 1
        val level = context?.decisionLevel ?: 0
        indexDistinctAtLevel(term, group, level)
        if (level > 0) lateDistinctConstants.add(LateDistinct(term, group, level))
        for (i in 0 until distinctConstantListeners.size) distinctConstantListeners[i](term, group)
    }

    private fun indexDistinctAtLevel(term: Int, group: Int, level: Int) {
        val rep = cc.find(term)
        val groupMap = distinctRepByGroup[group]
            ?: MutableIntIntMap().also { distinctRepByGroup.put(group, it) }
        val existing = groupMap.getOrDefault(rep, -1)
        if (existing < 0) {
            groupMap.put(rep, term)
            distinctGroupsByRep[rep].add(group)
            if (level > 0) pushWatchUndo(level, WATCH_UNDO_DISTINCT_INDEX, group, rep)
        } else if (existing != term) {
            val proof = cc.explainEquality(existing, term) ?: IntArray(0)
            val explanation = SearchExplanation(proof)
            pendingConflict = explanation
            if (level == 0) rootDistinctConflict = explanation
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
            activateEqWatchIfAssigned(index, watch, ctx)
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
        pendingUnconditionalCount++
        context?.requestPropagation()
        return true
    }

    /** Sort identifier recorded for [term]. */
    fun sortOf(term: Int): Int = termSorts[term]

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
        val lits = IntHashSet()
        val diseq = findActiveDisequality(a, b)
        val (sideOfA, sideOfB) = if (diseq != null) {
            lits.add(diseq.literal xor 1)
            if (cc.find(diseq.lhs) == cc.find(a)) diseq.lhs to diseq.rhs else diseq.rhs to diseq.lhs
        } else {
            findDistinctConflictPair(a, b) ?: return null
        }
        if (!addEqualityProof(lits, a, sideOfA) || !addEqualityProof(lits, b, sideOfB)) return null
        return lits.toIntArray()
    }

    // Adds the literals of `explainEquality(a, b)`, or returns false when the two terms are not equal.
    internal fun addEqualityProof(literals: IntHashSet, a: Int, b: Int): Boolean {
        val proof = explainEquality(a, b) ?: return false
        for (literal in proof) literals.add(literal)
        return true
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

    internal fun addDisequalityListener(listener: (lhs: Int, rhs: Int, level: Int) -> Unit) {
        diseqListeners.add(listener)
    }

    internal fun addDistinctConstantListener(listener: (term: Int, group: Int) -> Unit) {
        distinctConstantListeners.add(listener)
    }

    internal fun addApplicationListener(listener: (symbol: Int, args: IntArray) -> Unit) {
        applicationListeners.add(listener)
    }

    internal fun forEachActiveDisequality(action: (lhs: Int, rhs: Int, level: Int) -> Unit) {
        for (i in 0 until activeDiseqs.size) {
            val diseq = activeDiseqs[i]
            action(diseq.lhs, diseq.rhs, diseq.level)
        }
    }

    internal fun forEachDistinctGroup(action: (group: Int, term: Int) -> Unit) {
        distinctRepByGroup.forEach { group, groupMap ->
            groupMap.forEach { _, term -> action(group, term) }
        }
    }

    internal fun forEachDistinctGroupTerm(group: Int, action: (term: Int) -> Unit) {
        distinctRepByGroup[group]?.forEach { _, term -> action(term) }
    }

    internal fun forEachApplicationArg(action: (symbol: Int, argIndex: Int, arg: Int) -> Unit) {
        cc.forEachApplicationArg(action)
    }

    override fun initialize(context: SearchContext): ComponentResult {
        this.context = context
        if (context.cancelled()) return ComponentResult.Indeterminate
        if (eqWatches.isNotEmpty()) pendingInitRecheck = true
        return propagate(context)
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        this.context = context
        if (decision !is SearchDecision.Bool) return ComponentResult.Consistent
        val bucket = eqWatchesByBoolVar[decision.literal ushr 1] ?: return ComponentResult.Consistent
        if (context.executionControls.cancellation.pollStop()) return ComponentResult.Indeterminate
        syncLevel(context.decisionLevel)
        val conflict = applyBoolLiteralBucket(bucket, decision.literal, context.decisionLevel)
        return if (conflict != null) ComponentResult.Conflict(conflict) else ComponentResult.Consistent
    }

    override fun retract(decisionLevel: Int) {
        pendingConflict = null
        clearPendingPropagations()
        var top = watchUndoLevel.size - 1
        while (top >= 0 && watchUndoLevel[top] > decisionLevel) {
            when (watchUndoKind[top]) {
                WATCH_UNDO_EQ_INDEX -> {
                    val repR = watchUndoB[top]
                    if (repR >= 0) eqWatchesByRep[repR].truncateTo(eqWatchesByRep[repR].size - 1)
                    val repL = watchUndoA[top]
                    eqWatchesByRep[repL].truncateTo(eqWatchesByRep[repL].size - 1)
                }

                WATCH_UNDO_EQ_MERGE -> eqWatchesByRep[watchUndoA[top]].truncateTo(watchUndoB[top])

                WATCH_UNDO_DISEQ_ADD -> {
                    val repR = watchUndoB[top]
                    val repL = watchUndoA[top]
                    diseqsByRep[repR].truncateTo(diseqsByRep[repR].size - 1)
                    diseqsByRep[repL].truncateTo(diseqsByRep[repL].size - 1)
                }

                WATCH_UNDO_DISEQ_MERGE -> diseqsByRep[watchUndoA[top]].truncateTo(watchUndoB[top])

                WATCH_UNDO_DISTINCT_INDEX -> {
                    val group = watchUndoA[top]
                    val rep = watchUndoB[top]
                    distinctRepByGroup[group]?.remove(rep)
                    val groups = distinctGroupsByRep[rep]
                    groups.truncateTo(groups.size - 1)
                }

                WATCH_UNDO_DISTINCT_MOVE -> {
                    val group = watchUndoA[top]
                    val repA = watchUndoB[top]
                    val repB = watchUndoC[top]
                    val movedTerm = watchUndoD[top]
                    val previousValueB = watchUndoE[top]
                    val map = distinctRepByGroup[group]
                    if (map != null) {
                        if (previousValueB < 0) {
                            map.remove(repB)
                            val groupsB = distinctGroupsByRep[repB]
                            groupsB.truncateTo(groupsB.size - 1)
                        } else {
                            map.put(repB, previousValueB)
                        }
                        map.put(repA, movedTerm)
                    }
                }
            }
            top--
        }
        val newUndoSize = top + 1
        if (newUndoSize < watchUndoLevel.size) {
            watchUndoLevel.truncateTo(newUndoSize)
            watchUndoKind.truncateTo(newUndoSize)
            watchUndoA.truncateTo(newUndoSize)
            watchUndoB.truncateTo(newUndoSize)
            watchUndoC.truncateTo(newUndoSize)
            watchUndoD.truncateTo(newUndoSize)
            watchUndoE.truncateTo(newUndoSize)
        }
        while (activeDiseqs.isNotEmpty() && activeDiseqs.last().level > decisionLevel) {
            val popped = activeDiseqs.removeAt(activeDiseqs.lastIndex)
            if (popped.watchIndex >= 0) eqWatches[popped.watchIndex].diseqActive = false
        }
        if (cc.currentLevel > decisionLevel) cc.retract(decisionLevel)
        if (unconditionalEqualities.isNotEmpty()) {
            for (edge in unconditionalEqualities) {
                if (edge.appliedLevel > decisionLevel) {
                    edge.appliedLevel = -1
                    pendingUnconditionalCount++
                }
            }
        }
        lateEqWatches.retractLate(decisionLevel) { late ->
            val watchIndex = late.watchIndex
            if (eqWatches[watchIndex].reified) indexEqWatchAtLevel(watchIndex, decisionLevel)
            queueWatchRecheck(watchIndex)
        }
        lateDistinctConstants.retractLate(decisionLevel) { indexDistinctAtLevel(it.term, it.group, decisionLevel) }
        for (listener in retractListeners) listener(decisionLevel)
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (pendingConflict == null && rootDistinctConflict == null && !pendingInitRecheck &&
            pendingRecheckWatches.size == 0 && pendingUnconditionalCount == 0 &&
            !cc.hasPendingMerges() && pendingPropLits.size == 0
        ) {
            return ComponentResult.Consistent
        }
        if (context.cancelled()) return ComponentResult.Indeterminate
        takePendingConflict()?.let { return it }
        rootDistinctConflict?.let { return ComponentResult.Conflict(it) }
        syncLevel(context.decisionLevel)
        if (pendingInitRecheck) {
            pendingInitRecheck = false
            recheckAllAssignedEqWatches(context)
            takePendingConflict()?.let { return it }
        }
        if (pendingRecheckWatches.size > 0) {
            recheckPendingEqWatches(context)
            takePendingConflict()?.let { return it }
        }
        if (pendingUnconditionalCount > 0) {
            for (edge in unconditionalEqualities) {
                if (edge.appliedLevel < 0) {
                    cc.enqueueEquality(edge.lhs, edge.rhs, CongruenceClosure.ROOT_REASON)
                    edge.appliedLevel = context.decisionLevel
                }
            }
            pendingUnconditionalCount = 0
        }
        while (cc.hasPendingMerges() || pendingPropLits.size > 0) {
            if (cc.hasPendingMerges()) {
                val ok = cc.propagate(
                    charge = ::chargeContext,
                    cancelled = context::cancelled,
                    onMerge = { repA, repB -> handleMerge(repA, repB, context.decisionLevel) },
                )
                if (!ok) {
                    takePendingConflict()?.let { return it }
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
        if (pendingConflict == null && !pendingInitRecheck && pendingRecheckWatches.size == 0 &&
            pendingUnconditionalCount == 0 && !cc.hasPendingMerges() && pendingPropLits.size == 0
        ) {
            return ComponentCheck.Feasible
        }
        if (context.cancelled()) return ComponentCheck.Indeterminate
        return propagate(context).toCheck()
    }

    private fun takePendingConflict(): ComponentResult? {
        val conflict = pendingConflict ?: return null
        pendingConflict = null
        return ComponentResult.Conflict(conflict)
    }

    private fun registerNodeMetadata(id: Int, sort: Int) {
        termSorts.add(sort)
        distinctGroupsByRep.add(IntArrayList(0))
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
            pushWatchUndo(level, WATCH_UNDO_EQ_INDEX, repL, if (repR != repL) repR else -1)
        }
    }

    private fun queueWatchRecheck(watchIndex: Int) {
        val watch = eqWatches[watchIndex]
        if (watch.pendingRecheck) return
        watch.pendingRecheck = true
        pendingRecheckWatches.add(watchIndex)
    }

    private fun activateEqWatchIfAssigned(watchIndex: Int, watch: EqualityWatch, context: SearchContext) {
        val value = context.boolValue(watch.literal ushr 1) ?: return
        val positive = (watch.literal and 1) == 0
        syncLevel(context.decisionLevel)
        if (value == positive) {
            cc.enqueueEquality(watch.lhs, watch.rhs, watch.literal)
            context.requestPropagation()
        } else if (watch.reified) {
            val conflict = assertDisequality(
                watch.lhs,
                watch.rhs,
                watch.literal xor 1,
                context.decisionLevel,
                watchIndex,
            )
            if (conflict != null) pendingConflict = conflict
            context.requestPropagation()
        }
    }

    private fun recheckAllAssignedEqWatches(context: SearchContext) {
        for (watchIndex in eqWatches.indices) {
            if (!recheckWatch(watchIndex, context)) return
        }
    }

    private fun recheckPendingEqWatches(context: SearchContext) {
        while (pendingRecheckWatches.size > 0) {
            val lastIdx = pendingRecheckWatches.size - 1
            val watchIndex = pendingRecheckWatches[lastIdx]
            pendingRecheckWatches.truncateTo(lastIdx)
            eqWatches[watchIndex].pendingRecheck = false
            if (!recheckWatch(watchIndex, context)) return
        }
    }

    private fun recheckWatch(watchIndex: Int, context: SearchContext): Boolean {
        val watch = eqWatches[watchIndex]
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
            if (!watch.diseqActive) {
                val conflict = assertDisequality(
                    watch.lhs,
                    watch.rhs,
                    watch.literal xor 1,
                    context.decisionLevel,
                    watchIndex,
                )
                if (conflict != null) {
                    pendingConflict = conflict
                    return false
                }
            }
        }
        return true
    }

    private fun assertDisequality(
        lhs: Int,
        rhs: Int,
        literal: Int,
        level: Int,
        watchIndex: Int = -1,
    ): SearchExplanation? {
        if (cc.areEqual(lhs, rhs)) {
            return buildDiseqConflict(lhs, rhs, literal)
        }
        if (watchIndex >= 0) {
            val watch = eqWatches[watchIndex]
            if (watch.diseqActive) return null
            watch.diseqActive = true
        }
        val index = activeDiseqs.size
        activeDiseqs.add(ActiveDiseq(lhs, rhs, literal, level, watchIndex))
        val repL = cc.find(lhs)
        val repR = cc.find(rhs)
        diseqsByRep[repL].add(index)
        diseqsByRep[repR].add(index)
        pushWatchUndo(level, WATCH_UNDO_DISEQ_ADD, repL, repR)
        for (i in 0 until diseqListeners.size) diseqListeners[i](lhs, rhs, level)
        return null
    }

    private fun handleMerge(repA: Int, repB: Int, level: Int): Boolean {
        // 1. Check distinct interpreted constants only for groups present in the absorbed class.
        val groupsA = distinctGroupsByRep[repA]
        if (groupsA.size > 0) {
            val groupsB = distinctGroupsByRep[repB]
            for (i in 0 until groupsA.size) {
                val group = groupsA[i]
                val groupMap = distinctRepByGroup[group] ?: continue
                val termA = groupMap.getOrDefault(repA, -1)
                if (termA < 0) continue
                val termB = groupMap.getOrDefault(repB, -1)
                if (termB >= 0 && termB != termA) {
                    val proof = cc.explainEquality(termA, termB, ::chargeContext) ?: IntArray(0)
                    pendingConflict = SearchExplanation(proof)
                    return false
                }
                groupMap.remove(repA)
                groupMap.put(repB, termA)
                if (termB < 0) groupsB.add(group)
                pushWatchUndo(level, WATCH_UNDO_DISTINCT_MOVE, group, repA, repB, termA, termB)
            }
        }

        // 2. Check active disequalities attached to the absorbed class.
        val diseqsA = diseqsByRep[repA]
        if (diseqsA.size > 0) {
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
                pushWatchUndo(level, WATCH_UNDO_DISEQ_MERGE, repB, oldDiseqSizeB)
            }
        }

        // 3. Check watched equality literals attached to the absorbed class.
        val watchesA = eqWatchesByRep[repA]
        if (watchesA.size > 0) {
            val ctx = context
            val watchesB = eqWatchesByRep[repB]
            val oldWatchSizeB = watchesB.size
            for (i in 0 until watchesA.size) {
                val idx = watchesA[i]
                val watch = eqWatches[idx]
                if (cc.areEqual(watch.lhs, watch.rhs)) {
                    if (ctx == null || ctx.boolValue(watch.literal ushr 1) != ((watch.literal and 1) == 0)) {
                        queuePropagation(watch.literal, watch.lhs, watch.rhs)
                    }
                } else {
                    watchesB.add(idx)
                }
            }
            if (watchesB.size != oldWatchSizeB) {
                pushWatchUndo(level, WATCH_UNDO_EQ_MERGE, repB, oldWatchSizeB)
            }
        }

        // 4. Notify peer components (equality sharing, arrays, etc.).
        for (i in mergeListeners.indices) mergeListeners[i](repA, repB)
        return true
    }

    private fun pushWatchUndo(
        level: Int,
        kind: Int,
        a: Int,
        b: Int,
        c: Int = 0,
        d: Int = 0,
        e: Int = 0,
    ) {
        watchUndoLevel.add(level)
        watchUndoKind.add(kind)
        watchUndoA.add(a)
        watchUndoB.add(b)
        watchUndoC.add(c)
        watchUndoD.add(d)
        watchUndoE.add(e)
    }

    private fun buildDiseqConflict(lhs: Int, rhs: Int, diseqLiteral: Int): SearchExplanation {
        val eqProof = cc.explainEquality(lhs, rhs, ::chargeContext) ?: IntArray(0)
        val negDiseq = diseqLiteral xor 1
        for (lit in eqProof) {
            if (lit == negDiseq) return SearchExplanation(eqProof)
        }
        return SearchExplanation(eqProof + negDiseq)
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
        return applyBoolLiteralBucket(bucket, literal, level)
    }

    private fun applyBoolLiteralBucket(bucket: ArrayList<Int>, literal: Int, level: Int): SearchExplanation? {
        for (i in bucket.indices) {
            val watchIndex = bucket[i]
            val watch = eqWatches[watchIndex]
            if (literal == watch.literal) {
                cc.enqueueEquality(watch.lhs, watch.rhs, watch.literal)
            } else if (watch.reified && literal == (watch.literal xor 1)) {
                val conflict = assertDisequality(watch.lhs, watch.rhs, literal, level, watchIndex)
                if (conflict != null) return conflict
            }
        }
        return null
    }

    private fun drainPropagations(context: SearchContext): ComponentResult {
        var index = 0
        while (index < pendingPropLits.size) {
            if ((index and EUF_CANCELLATION_POLL_MASK) == 0 && context.cancelled()) {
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
            val res = context.implyProven(literal, proof, falsified = assigned != null)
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
        val groupsA = distinctGroupsByRep[repA]
        val groupsB = distinctGroupsByRep[repB]
        if (groupsA.size == 0 || groupsB.size == 0) return null
        val smaller = if (groupsA.size <= groupsB.size) groupsA else groupsB
        for (i in 0 until smaller.size) {
            val groupMap = distinctRepByGroup[smaller[i]] ?: continue
            val termA = groupMap.getOrDefault(repA, -1)
            val termB = groupMap.getOrDefault(repB, -1)
            if (termA >= 0 && termB >= 0 && termA != termB) return termA to termB
        }
        return null
    }

    private class EqualityWatch(
        val literal: Int,
        val lhs: Int,
        val rhs: Int,
        val reified: Boolean,
        var diseqActive: Boolean = false,
        var pendingRecheck: Boolean = false,
    )
    private class LateEqWatch(val watchIndex: Int, override var minSeenLevel: Int) : LateEntry
    private class LateDistinct(val term: Int, val group: Int, override var minSeenLevel: Int) : LateEntry
    private data class ActiveDiseq(
        val lhs: Int,
        val rhs: Int,
        val literal: Int,
        val level: Int,
        val watchIndex: Int = -1,
    )
    private class UnconditionalEdge(val lhs: Int, val rhs: Int, var appliedLevel: Int)

    private companion object {
        const val FUNCTION_HEAD_SORT = -1
        const val PARTIAL_APP_SORT = -2
        const val INITIAL_AUTO_DISTINCT_GROUP = 1_000_000
        const val WATCH_UNDO_EQ_INDEX = 0
        const val WATCH_UNDO_EQ_MERGE = 1
        const val WATCH_UNDO_DISEQ_ADD = 2
        const val WATCH_UNDO_DISEQ_MERGE = 3
        const val WATCH_UNDO_DISTINCT_INDEX = 4
        const val WATCH_UNDO_DISTINCT_MOVE = 5
    }
}

internal fun injectLemma(context: SearchContext, literals: IntArray): ComponentCheck =
    context.addLemma(SearchExplanation(literals)).toCheck()

// `proof` negates the premises that imply `literal`; a literal already false makes them a conflict.
internal fun SearchContext.implyProven(literal: Int, proof: IntArray, falsified: Boolean): ComponentResult {
    if (!falsified) return imply(literal, SearchExplanation(proof + literal))
    return ComponentResult.Conflict(SearchExplanation(if (literal in proof) proof else proof + literal))
}
