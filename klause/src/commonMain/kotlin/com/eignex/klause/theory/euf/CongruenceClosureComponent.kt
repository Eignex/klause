package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.BooleanWatchHandle
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.litTruth
import com.eignex.klause.solver.search.toCheck
import com.eignex.klause.theory.LateEntry
import com.eignex.klause.theory.euf.CongruenceClosure.MergeResult
import com.eignex.klause.theory.retractLate
import com.eignex.klause.util.pollStop
import com.eignex.util.arrays.emptyIntArray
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
    private var diseqsByRep = emptyArray<DiseqList?>()

    private val eqWatches = ArrayList<EqualityWatch>()
    internal var watchedBooleans: BooleanWatchHandle? = null
    private val eqWatchesByBoolVar = MutableIntObjectMap<ArrayList<Int>>()
    private val canonicalEqLiterals = MutableLongIntMap()
    private val lateEqWatches = ArrayList<LateEqWatch>()
    private val pendingRecheckWatches = IntArrayList()
    private val mergeGroups = MergeCursor()
    private val mergeDiseqs = MergeCursor()
    private val mergeWatches = MergeCursor()

    private val activeDiseqWatches = IntArrayList()
    private val activeDiseqLevels = IntArrayList()
    private val unconditionalEqualities = ArrayList<UnconditionalEdge>()

    // Distinct interpreted constants per group: if two distinct terms in the same group merge, conflict.
    private val distinctRepByGroup = MutableIntObjectMap<MutableIntIntMap>()
    private val distinctGroupsByRep = ArrayList<IntArrayList>()
    private val lateDistinctConstants = ArrayList<LateDistinct>()
    private var nextAutoDistinctGroup = INITIAL_AUTO_DISTINCT_GROUP
    private var eqWatchTrailedLevel = emptyIntArray()
    private var eqWatchUndoData = emptyIntArray()
    private var eqWatchUndoCount = 0
    private var eqWatchUndoFrames = emptyIntArray()
    private var eqWatchUndoFrameCount = 0
    private var eqWatchUndoTopLevel = 0
    private val diseqUndo = DiseqUndo()
    private val watchUndoLevel = IntArrayList()
    private val watchUndoKind = IntArrayList()
    private val watchUndoA = IntArrayList()
    private val watchUndoB = IntArrayList()

    // Only distinct moves need these extra fields. They unwind in the same order as the watch trail.
    private val distinctDestinations = IntArrayList()
    private val distinctMovedTerms = IntArrayList()
    private val distinctPreviousTerms = IntArrayList()
    private var pendingUnconditionalCount = 0

    private val pendingPropLits = IntArrayList()
    private val pendingPropA = IntArrayList()
    private val pendingPropB = IntArrayList()
    private var nextPropagation = 0
    private val pendingBoolLits = IntArrayList()
    private val pendingBoolLevels = IntArrayList()
    private val pendingBoolNext = IntArrayList()
    private val pendingBoolEnds = IntArrayList()
    private var pendingBoolHead = 0
    private var pendingConflict: SearchExplanation? = null
    private var rootDistinctConflict: SearchExplanation? = null

    private val mergeListeners = ArrayList<(absorbedRep: Int, survivingRep: Int) -> Unit>()
    private val retractListeners = ArrayList<(decisionLevel: Int) -> Unit>()
    private val diseqListeners = ArrayList<(lhs: Int, rhs: Int, level: Int) -> Unit>()
    private val distinctConstantListeners = ArrayList<(term: Int, group: Int) -> Unit>()
    private val applicationListeners = ArrayList<(symbol: Int, args: IntArray) -> Unit>()
    private var context: SearchContext? = null
    private val chargeWork = CongruenceClosure.WorkCharger(::chargeContext)
    private val checkCancelled: () -> Boolean = { context?.cancelled() == true }
    private val mergeHandler = CongruenceClosure.MergeHandler { repA, repB ->
        handleMerge(repA, repB, checkNotNull(context))
    }
    private var pendingInitRecheck = false
    private var lastLookupCancelled = false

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
        // The closure may still be at an older level, where a merge found here would not be redone after a retraction.
        context?.let { syncLevel(it.decisionLevel) }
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
            ?: ArrayList<Int>().also {
                eqWatchesByBoolVar.put(boolVar, it)
                watchedBooleans?.watch(boolVar)
            }
        bucket.add(index)
        val level = context?.decisionLevel ?: 0
        if (reified) {
            indexEqWatchAtLevel(index, level)
        }
        if (level > 0) lateEqWatches.add(LateEqWatch(index, level))
        val ctx = context
        if (ctx != null) {
            activateEqWatchIfAssigned(index, watch, ctx)
            if (reified && cc.areEqual(lhs, rhs) && ctx.litTruth(literal) != true) {
                queuePropagation(literal, lhs, rhs)
                ctx.requestPropagation()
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
    fun areDisequal(a: Int, b: Int): Boolean = areDisequalOrNull(a, b) == true

    // Tri-state lookup for peer theories: null means cancellation interrupted the bucket scan.
    internal fun areDisequalOrNull(a: Int, b: Int): Boolean? {
        if (findActiveDisequality(a, b) != null) return true
        if (lastLookupCancelled) return null
        if (findDistinctConflictPair(a, b) != null) return true
        return if (lastLookupCancelled) null else false
    }

    /** Members currently in [term]'s equivalence class. */
    fun classMembers(term: Int): IntArray {
        val list = cc.classMembersOf(cc.find(term))
        return IntArray(list.size) { list[it] }
    }

    /**
     * Negated premise literals justifying `a == b`, or `null` when [a] and [b] are not currently equal.
     */
    fun explainEquality(a: Int, b: Int): IntArray? = cc.explainEquality(a, b, charge = chargeWork)

    /**
     * Negated premise literals justifying `a != b`, or `null` when no active disequality or distinct
     * constant separates [a] and [b].
     */
    fun explainDisequality(a: Int, b: Int): IntArray? {
        val lits = IntHashSet()
        val diseq = findActiveDisequality(a, b)
        val (sideOfA, sideOfB) = if (diseq != null) {
            lits.add(diseq.literal)
            if (cc.find(diseq.lhs) == cc.find(a)) diseq.lhs to diseq.rhs else diseq.rhs to diseq.lhs
        } else {
            if (lastLookupCancelled) return null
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
        for (i in 0 until activeDiseqWatches.size) {
            val watch = eqWatches[activeDiseqWatches[i]]
            action(watch.lhs, watch.rhs, activeDiseqLevels[i])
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

    internal fun forEachApplicationArg(
        fromNode: Int = 0,
        action: CongruenceClosure.ApplicationArgVisitor,
    ) {
        cc.forEachApplicationArg(fromNode, action)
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
        return applyBoolLiteral(decision.literal, context)
    }

    override fun assertBoolean(literal: Int, context: SearchContext): ComponentResult {
        this.context = context
        return applyBoolLiteral(literal, context)
    }

    override fun retract(decisionLevel: Int) {
        pendingConflict = null
        clearPendingPropagations()
        retractPendingBoolDeliveries(decisionLevel)
        if (eqWatchUndoTopLevel > decisionLevel) {
            retractEqWatchUndo(decisionLevel)
        }
        diseqUndo.retract(decisionLevel, diseqsByRep)
        var activeTop = activeDiseqLevels.size
        while (activeTop > 0 && activeDiseqLevels[activeTop - 1] > decisionLevel) {
            activeTop--
            eqWatches[activeDiseqWatches[activeTop]].diseqActive = false
        }
        if (activeTop < activeDiseqLevels.size) {
            activeDiseqWatches.truncateTo(activeTop)
            activeDiseqLevels.truncateTo(activeTop)
        }
        var top = watchUndoLevel.size - 1
        while (top >= 0 && watchUndoLevel[top] > decisionLevel) {
            when (watchUndoKind[top]) {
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
                    val move = distinctDestinations.size - 1
                    val repB = distinctDestinations[move]
                    val movedTerm = distinctMovedTerms[move]
                    val previousValueB = distinctPreviousTerms[move]
                    distinctDestinations.truncateTo(move)
                    distinctMovedTerms.truncateTo(move)
                    distinctPreviousTerms.truncateTo(move)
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
        }
        if (cc.currentLevel > decisionLevel) {
            resetMergeCursors()
            cc.retract(decisionLevel)
        }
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
        if (cc.hasPendingMerges() || pendingRecheckWatches.size > 0 || hasPendingBoolDeliveries()) {
            context?.requestPropagation()
        }
    }

    override fun propagate(context: SearchContext): ComponentResult {
        this.context = context
        if (pendingConflict == null && rootDistinctConflict == null && !pendingInitRecheck &&
            pendingRecheckWatches.size == 0 && pendingUnconditionalCount == 0 &&
            !hasPendingBoolDeliveries() && !cc.hasPendingMerges() && pendingPropLits.size == 0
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
        while (hasPendingBoolDeliveries() || cc.hasPendingMerges() || pendingPropLits.size > 0) {
            if (hasPendingBoolDeliveries()) {
                val delivered = drainPendingBoolDeliveries(context)
                if (delivered !is ComponentResult.Consistent) return delivered
            }
            if (cc.hasPendingMerges()) {
                val ok = cc.propagate(
                    charge = chargeWork,
                    cancelled = checkCancelled,
                    onMerge = mergeHandler,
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
            pendingUnconditionalCount == 0 && !hasPendingBoolDeliveries() &&
            !cc.hasPendingMerges() && pendingPropLits.size == 0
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
        if (id >= eqWatchTrailedLevel.size) {
            val capacity = maxOf(id + 1, eqWatchTrailedLevel.size shl 1)
            eqWatchTrailedLevel = eqWatchTrailedLevel.copyOf(capacity)
            diseqsByRep = diseqsByRep.copyOf(capacity)
        }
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
        val listL = eqWatchesByRep[repL]
        if (level > 0 && eqWatchTrailedLevel[repL] != level) {
            trailEqWatchList(repL, listL.size, level)
        }
        listL.add(watchIndex)
        if (repR != repL) {
            val listR = eqWatchesByRep[repR]
            if (level > 0 && eqWatchTrailedLevel[repR] != level) {
                trailEqWatchList(repR, listR.size, level)
            }
            listR.add(watchIndex)
        }
    }

    private fun queueWatchRecheck(watchIndex: Int) {
        val watch = eqWatches[watchIndex]
        if (watch.pendingRecheck) return
        watch.pendingRecheck = true
        pendingRecheckWatches.add(watchIndex)
    }

    private fun activateEqWatchIfAssigned(watchIndex: Int, watch: EqualityWatch, context: SearchContext) {
        val equal = context.litTruth(watch.literal) ?: return
        syncLevel(context.decisionLevel)
        if (equal) {
            cc.enqueueEquality(watch.lhs, watch.rhs, watch.literal)
            context.requestPropagation()
        } else if (watch.reified) {
            val conflict = assertDisequality(watchIndex, context.decisionLevel)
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
        val equal = context.litTruth(watch.literal)
        if (equal == null) {
            if (watch.reified && cc.areEqual(watch.lhs, watch.rhs)) {
                queuePropagation(watch.literal, watch.lhs, watch.rhs)
            }
        } else if (equal) {
            if (!cc.areEqual(watch.lhs, watch.rhs)) {
                cc.enqueueEquality(watch.lhs, watch.rhs, watch.literal)
            }
        } else if (watch.reified) {
            if (!watch.diseqActive) {
                val conflict = assertDisequality(watchIndex, context.decisionLevel)
                if (conflict != null) {
                    pendingConflict = conflict
                    return false
                }
            }
        }
        return true
    }

    private fun assertDisequality(watchIndex: Int, level: Int): SearchExplanation? {
        val watch = eqWatches[watchIndex]
        val lhs = watch.lhs
        val rhs = watch.rhs
        val repL = cc.find(lhs)
        val repR = cc.find(rhs)
        if (repL == repR) {
            return buildDiseqConflict(watch)
        }
        if (watch.diseqActive) return null
        watch.diseqActive = true
        appendDiseq(repL, rhs, watchIndex, level)
        appendDiseq(repR, lhs, watchIndex, level)
        activeDiseqWatches.add(watchIndex)
        activeDiseqLevels.add(level)
        for (i in 0 until diseqListeners.size) diseqListeners[i](lhs, rhs, level)
        return null
    }

    private fun appendDiseq(rep: Int, other: Int, watchIndex: Int, level: Int) {
        val list = diseqsByRep[rep] ?: DiseqList().also { diseqsByRep[rep] = it }
        if (level > 0 && list.trailedLevel != level) {
            diseqUndo.trailSize(list, list.size, level)
        }
        list.add(CongruenceClosure.packPair(other, watchIndex))
    }

    private fun moveDistinctGroup(group: Int, repA: Int, repB: Int, level: Int): SearchExplanation? {
        val groupMap = distinctRepByGroup[group] ?: return null
        val termA = groupMap.getOrDefault(repA, -1)
        if (termA < 0) return null
        val termB = groupMap.getOrDefault(repB, -1)
        if (termB >= 0 && termB != termA) {
            return SearchExplanation(cc.explainEquality(termA, termB, charge = chargeWork) ?: IntArray(0))
        }
        groupMap.remove(repA)
        groupMap.put(repB, termA)
        if (termB < 0) distinctGroupsByRep[repB].add(group)
        distinctDestinations.add(repB)
        distinctMovedTerms.add(termA)
        distinctPreviousTerms.add(termB)
        pushWatchUndo(level, WATCH_UNDO_DISTINCT_MOVE, group, repA)
        return null
    }

    // The pending union owns all three cursors. Completed passes stay at their ends across later pauses.
    private class MergeCursor(var next: Int = 0)

    private fun resetMergeCursors() {
        mergeGroups.next = 0
        mergeDiseqs.next = 0
        mergeWatches.next = 0
    }

    private inline fun MergeCursor.transfer(
        entries: IntArrayList,
        context: SearchContext,
        visit: (Int) -> SearchExplanation?,
    ): MergeResult {
        while (next < entries.size) {
            val start = next
            val end = start + minOf(entries.size - start, EUF_CHARGE_FLUSH_THRESHOLD.toInt())
            for (i in start until end) {
                val conflict = visit(entries[i])
                if (conflict != null) {
                    chargeContext((i - start + 1).toLong())
                    pendingConflict = conflict
                    resetMergeCursors()
                    return MergeResult.Conflict
                }
            }
            next = end
            chargeContext((end - start).toLong())
            if (context.cancelled()) return MergeResult.Paused
        }
        return MergeResult.Complete
    }

    private fun handleMerge(repA: Int, repB: Int, context: SearchContext): MergeResult {
        val level = context.decisionLevel
        val groupsA = distinctGroupsByRep[repA]
        if (groupsA.size > 0 && mergeGroups.next < groupsA.size) {
            val groups = mergeGroups.transfer(groupsA, context) { group ->
                moveDistinctGroup(group, repA, repB, level)
            }
            if (groups != MergeResult.Complete) return groups
        }

        val diseqsA = diseqsByRep[repA]
        if (diseqsA != null && diseqsA.size > 0 && mergeDiseqs.next < diseqsA.size) {
            val diseqs = transferDisequalities(diseqsA, repB, level, context)
            if (diseqs != MergeResult.Complete) return diseqs
        }
        val watchesA = eqWatchesByRep[repA]
        if (watchesA.size > 0 && mergeWatches.next < watchesA.size) {
            val watches = transferEqualityWatches(watchesA, repB, level, context)
            if (watches != MergeResult.Complete) return watches
        }
        resetMergeCursors()
        for (i in mergeListeners.indices) mergeListeners[i](repA, repB)
        return MergeResult.Complete
    }

    private fun transferDisequalities(
        diseqsA: DiseqList,
        repB: Int,
        level: Int,
        context: SearchContext,
    ): MergeResult {
        val diseqsB = diseqsByRep[repB]
        // Active disequalities sit on both endpoint classes, so an empty survivor cannot conflict.
        if (diseqsB == null || diseqsB.size == 0) {
            if (level > 0) diseqUndo.trailAlias(repB, diseqsB, level)
            diseqsByRep[repB] = diseqsA
            mergeDiseqs.next = Int.MAX_VALUE
            return MergeResult.Complete
        }
        val oldSizeB = diseqsB.size
        val reps = cc.repArray()
        val entriesA = diseqsA.entries
        val sizeA = diseqsA.size
        var cursor = mergeDiseqs.next
        var paused = false
        while (cursor < sizeA) {
            val end = cursor + minOf(sizeA - cursor, EUF_CHARGE_FLUSH_THRESHOLD.toInt())
            var conflictIndex = -1
            for (i in cursor until end) {
                if (reps[CongruenceClosure.unpackFirst(entriesA[i])] == repB) {
                    conflictIndex = i
                    break
                }
            }
            if (conflictIndex >= 0) {
                if (diseqsB.size > oldSizeB && level > 0 && diseqsB.trailedLevel != level) {
                    diseqUndo.trailSize(diseqsB, oldSizeB, level)
                }
                val watchIdx = CongruenceClosure.unpackSecond(entriesA[conflictIndex])
                chargeContext((conflictIndex - cursor + 1).toLong())
                pendingConflict = buildDiseqConflict(eqWatches[watchIdx])
                resetMergeCursors()
                return MergeResult.Conflict
            }
            diseqsB.appendRange(entriesA, cursor, end)
            val count = end - cursor
            cursor = end
            mergeDiseqs.next = end
            chargeContext(count.toLong())
            if (context.cancelled()) {
                paused = true
                break
            }
        }
        // Record each survivor's pre-level length at most once per decision level;
        // late registrations between interrupted slices append in order and unwind with the same cutoff.
        if (diseqsB.size > oldSizeB && level > 0 && diseqsB.trailedLevel != level) {
            diseqUndo.trailSize(diseqsB, oldSizeB, level)
        }
        if (paused) return MergeResult.Paused
        mergeDiseqs.next = Int.MAX_VALUE
        return MergeResult.Complete
    }

    private fun transferEqualityWatches(
        watchesA: IntArrayList,
        repB: Int,
        level: Int,
        context: SearchContext,
    ): MergeResult {
        val watchesB = eqWatchesByRep[repB]
        val oldSizeB = watchesB.size
        var cursor = mergeWatches.next
        val sizeA = watchesA.size
        var paused = false
        while (cursor < sizeA) {
            val end = cursor + minOf(sizeA - cursor, EUF_CHARGE_FLUSH_THRESHOLD.toInt())
            for (i in cursor until end) {
                val idx = watchesA[i]
                val watch = eqWatches[idx]
                if (!cc.areEqual(watch.lhs, watch.rhs)) {
                    watchesB.add(idx)
                } else if (context.litTruth(watch.literal) != true) {
                    queuePropagation(watch.literal, watch.lhs, watch.rhs)
                }
            }
            val count = end - cursor
            cursor = end
            mergeWatches.next = end
            chargeContext(count.toLong())
            if (context.cancelled()) {
                paused = true
                break
            }
        }
        // Record each survivor's pre-level length at most once per decision level;
        // late registrations between interrupted slices append in order and unwind with the same cutoff.
        if (watchesB.size > oldSizeB && level > 0 && eqWatchTrailedLevel[repB] != level) {
            trailEqWatchList(repB, oldSizeB, level)
        }
        return if (paused) MergeResult.Paused else MergeResult.Complete
    }

    private fun trailEqWatchList(rep: Int, oldSize: Int, level: Int) {
        if (level != eqWatchUndoTopLevel) openEqWatchUndoFrame(level)
        eqWatchTrailedLevel[rep] = level
        val pos = eqWatchUndoCount
        val data = if (pos + 2 <= eqWatchUndoData.size) eqWatchUndoData else growEqWatchUndoData(pos + 2)
        data[pos] = rep
        data[pos + 1] = oldSize
        eqWatchUndoCount = pos + 2
    }

    private fun growEqWatchUndoData(required: Int): IntArray {
        val grown = eqWatchUndoData.copyOf(maxOf(required, eqWatchUndoData.size shl 1))
        eqWatchUndoData = grown
        return grown
    }

    private fun openEqWatchUndoFrame(level: Int) {
        check(level > eqWatchUndoTopLevel) {
            "equality watch undo level $level regressed below $eqWatchUndoTopLevel"
        }
        val pos = eqWatchUndoFrameCount
        var frames = eqWatchUndoFrames
        if (pos + 2 > frames.size) {
            frames = frames.copyOf(maxOf(pos + 2, frames.size shl 1))
            eqWatchUndoFrames = frames
        }
        frames[pos] = level
        frames[pos + 1] = eqWatchUndoCount
        eqWatchUndoFrameCount = pos + 2
        eqWatchUndoTopLevel = level
    }

    private fun retractEqWatchUndo(decisionLevel: Int) {
        val frames = eqWatchUndoFrames
        var framePos = eqWatchUndoFrameCount
        var targetCount = eqWatchUndoCount
        while (framePos > 0 && frames[framePos - 2] > decisionLevel) {
            framePos -= 2
            targetCount = frames[framePos + 1]
        }
        val data = eqWatchUndoData
        val trailed = eqWatchTrailedLevel
        val watches = eqWatchesByRep
        var pos = eqWatchUndoCount
        while (pos > targetCount) {
            pos -= 2
            val rep = data[pos]
            watches[rep].truncateTo(data[pos + 1])
            trailed[rep] = 0
        }
        eqWatchUndoCount = targetCount
        eqWatchUndoFrameCount = framePos
        eqWatchUndoTopLevel = if (framePos > 0) frames[framePos - 2] else 0
    }

    private fun pushWatchUndo(level: Int, kind: Int, a: Int, b: Int) {
        watchUndoLevel.add(level)
        watchUndoKind.add(kind)
        watchUndoA.add(a)
        watchUndoB.add(b)
    }

    private fun buildDiseqConflict(watch: EqualityWatch): SearchExplanation {
        val clause = cc.explainEquality(watch.lhs, watch.rhs, extraLiteral = watch.literal, charge = chargeWork)
            ?: intArrayOf(watch.literal)
        return SearchExplanation(clause)
    }

    private fun queuePropagation(literal: Int, lhs: Int, rhs: Int) {
        pendingPropLits.add(literal)
        pendingPropA.add(lhs)
        pendingPropB.add(rhs)
    }

    private fun clearPendingPropagations() {
        nextPropagation = 0
        pendingPropLits.clear()
        pendingPropA.clear()
        pendingPropB.clear()
    }

    private fun hasPendingBoolDeliveries(): Boolean = pendingBoolHead < pendingBoolLits.size

    private fun clearPendingBoolDeliveries() {
        pendingBoolHead = 0
        pendingBoolLits.clear()
        pendingBoolLevels.clear()
        pendingBoolNext.clear()
        pendingBoolEnds.clear()
    }

    private fun advancePendingBoolHead() {
        pendingBoolHead++
        if (pendingBoolHead == pendingBoolLits.size) clearPendingBoolDeliveries()
    }

    private fun retractPendingBoolDeliveries(decisionLevel: Int) {
        if (!hasPendingBoolDeliveries()) return
        var end = pendingBoolLevels.size
        while (end > pendingBoolHead && pendingBoolLevels[end - 1] > decisionLevel) end--
        if (end <= pendingBoolHead) {
            clearPendingBoolDeliveries()
        } else if (end < pendingBoolLevels.size) {
            pendingBoolLits.truncateTo(end)
            pendingBoolLevels.truncateTo(end)
            pendingBoolNext.truncateTo(end)
            pendingBoolEnds.truncateTo(end)
        }
    }

    private fun enqueueBoolDelivery(literal: Int, bucketSize: Int, level: Int) {
        for (i in pendingBoolHead until pendingBoolLits.size) {
            if (pendingBoolLits[i] == literal) return
        }
        pendingBoolLits.add(literal)
        pendingBoolLevels.add(level)
        pendingBoolNext.add(0)
        pendingBoolEnds.add(bucketSize)
    }

    private fun applyBoolLiteral(literal: Int, context: SearchContext): ComponentResult {
        val bucket = eqWatchesByBoolVar[literal ushr 1] ?: return ComponentResult.Consistent
        enqueueBoolDelivery(literal, bucket.size, context.decisionLevel)
        return drainPendingBoolDeliveries(context)
    }

    private fun drainPendingBoolDeliveries(context: SearchContext): ComponentResult {
        if (!hasPendingBoolDeliveries()) return ComponentResult.Consistent
        if (context.executionControls.cancellation.pollStop()) return ComponentResult.Indeterminate
        while (pendingBoolHead < pendingBoolLits.size) {
            val head = pendingBoolHead
            val literal = pendingBoolLits[head]
            val level = pendingBoolLevels[head]
            val bucket = eqWatchesByBoolVar[literal ushr 1]
            val end = if (bucket == null) 0 else minOf(pendingBoolEnds[head], bucket.size)
            val start = pendingBoolNext[head]
            if (bucket == null || start >= end) {
                advancePendingBoolHead()
                continue
            }
            syncLevel(level)
            val result = drainBoolBucket(bucket, literal, level, end, context)
            if (result !is ComponentResult.Consistent) return result
        }
        clearPendingBoolDeliveries()
        return ComponentResult.Consistent
    }

    private fun drainBoolBucket(
        bucket: ArrayList<Int>,
        literal: Int,
        level: Int,
        end: Int,
        context: SearchContext,
    ): ComponentResult {
        var i = pendingBoolNext[pendingBoolHead]
        while (i < end) {
            val watchIndex = bucket[i++]
            val watch = eqWatches[watchIndex]
            if (literal == watch.literal) {
                cc.enqueueEquality(watch.lhs, watch.rhs, watch.literal)
            } else if (watch.reified && literal == (watch.literal xor 1)) {
                val conflict = assertDisequality(watchIndex, level)
                if (conflict != null) {
                    chargeContext(1L)
                    retractPendingBoolDeliveries(level - 1)
                    clearPendingPropagations()
                    return ComponentResult.Conflict(conflict)
                }
            }
            pendingBoolNext[pendingBoolHead] = i
            if (i == end) advancePendingBoolHead()
            if (context.cancelledAfterStep()) return ComponentResult.Indeterminate
        }
        return ComponentResult.Consistent
    }

    private fun drainPropagations(context: SearchContext): ComponentResult {
        while (nextPropagation < pendingPropLits.size) {
            if ((nextPropagation and EUF_CANCELLATION_POLL_MASK) == 0 && context.cancelled()) {
                return ComponentResult.Indeterminate
            }
            val index = nextPropagation++
            val literal = pendingPropLits[index]
            val lhs = pendingPropA[index]
            val rhs = pendingPropB[index]
            val truth = context.litTruth(literal)
            if (truth == true) continue
            val clause = cc.explainEquality(lhs, rhs, extraLiteral = literal, charge = chargeWork) ?: continue
            val explanation = SearchExplanation(clause)
            val res = if (truth == null) context.imply(literal, explanation) else ComponentResult.Conflict(explanation)
            if (res !is ComponentResult.Consistent) {
                if (res is ComponentResult.Conflict) clearPendingPropagations() else nextPropagation = index
                return res
            }
            // SearchSession skips self-delivery of implied literals, so activate peer watches on this variable.
            val peerResult = applyBoolLiteral(literal, context)
            if (peerResult !is ComponentResult.Consistent) {
                if (peerResult is ComponentResult.Conflict) clearPendingPropagations()
                return peerResult
            }
        }
        clearPendingPropagations()
        return ComponentResult.Consistent
    }

    private fun findActiveDisequality(a: Int, b: Int): EqualityWatch? {
        lastLookupCancelled = false
        val repA = cc.find(a)
        val repB = cc.find(b)
        if (repA == repB) return null
        val listA = diseqsByRep[repA]
        val listB = diseqsByRep[repB]
        if (listA == null || listB == null) return null
        val sizeA = listA.size
        val sizeB = listB.size
        if (sizeA == 0 || sizeB == 0) return null
        val list: DiseqList
        val targetRep: Int
        if (sizeA <= sizeB) {
            list = listA
            targetRep = repB
        } else {
            list = listB
            targetRep = repA
        }
        val entries = list.entries
        val size = list.size
        val reps = cc.repArray()
        val ctx = context
        val chunk = EUF_CHARGE_FLUSH_THRESHOLD.toInt()
        var i = 0
        while (i < size) {
            val end = minOf(i + chunk, size)
            for (j in i until end) {
                val entry = entries[j]
                if (reps[CongruenceClosure.unpackFirst(entry)] == targetRep) {
                    chargeContext((j - i + 1).toLong())
                    return eqWatches[CongruenceClosure.unpackSecond(entry)]
                }
            }
            chargeContext((end - i).toLong())
            i = end
            if (ctx?.cancelled() == true) {
                lastLookupCancelled = true
                return null
            }
        }
        return null
    }

    private fun findDistinctConflictPair(a: Int, b: Int): Pair<Int, Int>? {
        lastLookupCancelled = false
        val repA = cc.find(a)
        val repB = cc.find(b)
        if (repA == repB) return null
        val groupsA = distinctGroupsByRep[repA]
        val groupsB = distinctGroupsByRep[repB]
        if (groupsA.size == 0 || groupsB.size == 0) return null
        val smaller = if (groupsA.size <= groupsB.size) groupsA else groupsB
        val size = smaller.size
        val ctx = context
        val chunk = EUF_CHARGE_FLUSH_THRESHOLD.toInt()
        var i = 0
        while (i < size) {
            val end = minOf(i + chunk, size)
            for (j in i until end) {
                val groupMap = distinctRepByGroup[smaller[j]] ?: continue
                val termA = groupMap.getOrDefault(repA, -1)
                val termB = groupMap.getOrDefault(repB, -1)
                if (termA >= 0 && termB >= 0 && termA != termB) {
                    chargeContext((j - i + 1).toLong())
                    return termA to termB
                }
            }
            chargeContext((end - i).toLong())
            i = end
            if (ctx?.cancelled() == true) {
                lastLookupCancelled = true
                return null
            }
        }
        return null
    }

    // Packs `(otherTerm, watchIndex)` so merges and lookups check `rep[otherTerm]` without touching `eqWatches`.
    private class DiseqList {
        var entries: LongArray = LongArray(2)
        var size: Int = 0
        var trailedLevel: Int = 0

        fun add(entry: Long) {
            val index = size
            if (index == entries.size) grow(index + 1)
            entries[index] = entry
            size = index + 1
        }

        fun appendRange(src: LongArray, from: Int, to: Int) {
            val count = to - from
            val oldSize = size
            val newSize = oldSize + count
            if (newSize > entries.size) grow(newSize)
            if (count == 1) {
                entries[oldSize] = src[from]
            } else {
                src.copyInto(entries, oldSize, from, to)
            }
            size = newSize
        }

        private fun grow(required: Int) {
            entries = entries.copyOf(maxOf(required, entries.size shl 1))
        }
    }

    private class DiseqUndo {
        private var sizeLists = emptyArray<DiseqList?>()
        private var sizeValues = emptyIntArray()
        private var sizeCount = 0
        private var sizeFrames = emptyIntArray()
        private var sizeFrameCount = 0
        private var sizeTopLevel = 0

        private var aliasReps = emptyIntArray()
        private var aliasOldLists = emptyArray<DiseqList?>()
        private var aliasCount = 0
        private var aliasFrames = emptyIntArray()
        private var aliasFrameCount = 0
        private var aliasTopLevel = 0

        fun trailSize(list: DiseqList, oldSize: Int, level: Int) {
            if (level != sizeTopLevel) openSizeFrame(level)
            list.trailedLevel = level
            val pos = sizeCount
            if (pos == sizeLists.size) {
                val capacity = maxOf(pos + 1, sizeLists.size shl 1)
                sizeLists = sizeLists.copyOf(capacity)
                sizeValues = sizeValues.copyOf(capacity)
            }
            sizeLists[pos] = list
            sizeValues[pos] = oldSize
            sizeCount = pos + 1
        }

        fun trailAlias(rep: Int, oldList: DiseqList?, level: Int) {
            if (level != aliasTopLevel) openAliasFrame(level)
            val pos = aliasCount
            if (pos == aliasReps.size) {
                val capacity = maxOf(pos + 1, aliasReps.size shl 1)
                aliasReps = aliasReps.copyOf(capacity)
                aliasOldLists = aliasOldLists.copyOf(capacity)
            }
            aliasReps[pos] = rep
            aliasOldLists[pos] = oldList
            aliasCount = pos + 1
        }

        fun retract(decisionLevel: Int, diseqsByRep: Array<DiseqList?>) {
            if (sizeTopLevel > decisionLevel) retractSizes(decisionLevel)
            if (aliasTopLevel > decisionLevel) retractAliases(decisionLevel, diseqsByRep)
        }

        private fun openSizeFrame(level: Int) {
            check(level > sizeTopLevel) {
                "disequality size undo level $level regressed below $sizeTopLevel"
            }
            val pos = sizeFrameCount
            var frames = sizeFrames
            if (pos + 2 > frames.size) {
                frames = frames.copyOf(maxOf(pos + 2, frames.size shl 1))
                sizeFrames = frames
            }
            frames[pos] = level
            frames[pos + 1] = sizeCount
            sizeFrameCount = pos + 2
            sizeTopLevel = level
        }

        private fun openAliasFrame(level: Int) {
            check(level > aliasTopLevel) {
                "disequality alias undo level $level regressed below $aliasTopLevel"
            }
            val pos = aliasFrameCount
            var frames = aliasFrames
            if (pos + 2 > frames.size) {
                frames = frames.copyOf(maxOf(pos + 2, frames.size shl 1))
                aliasFrames = frames
            }
            frames[pos] = level
            frames[pos + 1] = aliasCount
            aliasFrameCount = pos + 2
            aliasTopLevel = level
        }

        private fun retractSizes(decisionLevel: Int) {
            val frames = sizeFrames
            var framePos = sizeFrameCount
            var targetCount = sizeCount
            while (framePos > 0 && frames[framePos - 2] > decisionLevel) {
                framePos -= 2
                targetCount = frames[framePos + 1]
            }
            val lists = sizeLists
            val values = sizeValues
            var pos = sizeCount
            while (pos > targetCount) {
                pos--
                val list = checkNotNull(lists[pos])
                lists[pos] = null
                list.size = values[pos]
                list.trailedLevel = 0
            }
            sizeCount = targetCount
            sizeFrameCount = framePos
            sizeTopLevel = if (framePos > 0) frames[framePos - 2] else 0
        }

        private fun retractAliases(decisionLevel: Int, diseqsByRep: Array<DiseqList?>) {
            val frames = aliasFrames
            var framePos = aliasFrameCount
            var targetCount = aliasCount
            while (framePos > 0 && frames[framePos - 2] > decisionLevel) {
                framePos -= 2
                targetCount = frames[framePos + 1]
            }
            val reps = aliasReps
            val oldLists = aliasOldLists
            var pos = aliasCount
            while (pos > targetCount) {
                pos--
                diseqsByRep[reps[pos]] = oldLists[pos]
                oldLists[pos] = null
            }
            aliasCount = targetCount
            aliasFrameCount = framePos
            aliasTopLevel = if (framePos > 0) frames[framePos - 2] else 0
        }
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
    private class UnconditionalEdge(val lhs: Int, val rhs: Int, var appliedLevel: Int)

    private companion object {
        const val FUNCTION_HEAD_SORT = -1
        const val PARTIAL_APP_SORT = -2
        const val INITIAL_AUTO_DISTINCT_GROUP = 1_000_000
        const val WATCH_UNDO_DISTINCT_INDEX = 2
        const val WATCH_UNDO_DISTINCT_MOVE = 3
    }
}

internal fun injectLemma(context: SearchContext, literals: IntArray): ComponentCheck =
    context.addLemma(SearchExplanation(literals)).toCheck()

// `proof` negates the premises that imply `literal`; a literal already false makes them a conflict.
internal fun SearchContext.implyProven(literal: Int, proof: IntArray, falsified: Boolean): ComponentResult {
    if (!falsified) return imply(literal, SearchExplanation(proof + literal))
    return ComponentResult.Conflict(SearchExplanation(if (literal in proof) proof else proof + literal))
}
