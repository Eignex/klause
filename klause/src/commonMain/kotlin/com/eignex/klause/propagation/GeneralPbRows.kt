package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList

// Counter-based trailed-slack propagation for general-lane learned compact pseudo-Boolean rows.
// Keeps static per-literal postings off the general clause watch index (avoiding overflow-tree churn on wide rows),
// batches reversible slack/prefix updates per propagation step, and enforces a watch-posting cap.
internal class GeneralPbRows(state: PropagationState) : PbSlackRows<GeneralPbRows.Entry>(state) {

    class Entry(
        var factorId: Int,
        var propagator: WatchedPseudoBooleanPropagator?,
        val limit: Long,
        val maxWeight: Long,
        val size: Int,
        slack: Long,
        baseTrailPos: Int,
    ) : PbSlackRow(slack, prefix = 0, baseTrailPos)

    private var slotByLearned = IntArray(0)

    var bcpHead: Int = state.boolPinOrder.size
    private var lastConflictFactor = -1
    private var lastConflictExcess = 0L

    val hasPending: Boolean get() = pendingChecks.size > 0

    fun overCap(cap: Int): Boolean = activePostings > postingCap(cap)

    fun addRow(factorId: Int, propagator: WatchedPseudoBooleanPropagator): Int {
        val learnedIdx = factorId - state.baseFactorCount
        ensureSlotCapacity(learnedIdx)
        val lits = propagator.literals
        val weights = propagator.weights
        val n = lits.size
        val limit = propagator.limit
        val maxWeight = if (n > 0) weights[0] else 0L
        val initialSlack = computeSlack(lits, weights, limit, bcpHead)
        val basePos = if (state.levelToDecisionVar.size == 0) 0 else bcpHead
        val slot = rows.size
        val entry = Entry(
            factorId = factorId,
            propagator = propagator,
            limit = limit,
            maxWeight = maxWeight,
            size = n,
            slack = initialSlack,
            baseTrailPos = basePos,
        )
        rows.add(entry)
        slotByLearned[learnedIdx] = slot
        postRow(slot, entry, lits)
        enqueuePendingCheck(slot, entry)
        return slot
    }

    private fun ensureSlotCapacity(learnedIdx: Int) {
        if (learnedIdx < slotByLearned.size) return
        val oldSize = slotByLearned.size
        val next = IntArray(maxOf(learnedIdx + 1, oldSize * 2, 16)) { -1 }
        slotByLearned.copyInto(next, 0, 0, oldSize)
        slotByLearned = next
    }

    private fun slotOfFactor(factorId: Int): Int {
        val idx = factorId - state.baseFactorCount
        if (idx !in 0 until slotByLearned.size) return -1
        return slotByLearned[idx]
    }

    private fun computeSlack(literals: IntArray, weights: LongArray, limit: Long, processedHead: Int): Long =
        slackBelow(literals, weights, limit, processedHead) { state.litFalse(it) }

    fun propagate(cancellation: ExecutionControl, floor: Int): IntArray? {
        if (pendingChecks.size > 0) {
            val conflict = checkPending(cancellation, floor)
            if (conflict != null || state.runCancelled) return conflict
        }
        val trail = state.boolPinOrder
        val values = state.boolValues
        val numBools = state.problem.numBoolVars
        while (bcpHead < trail.size) {
            val v = trail[bcpHead++]
            if (v >= numBools) continue
            val assigned = values[v] ?: continue
            val falseLit = Lit.make(v, !assigned)
            val conflict = propagateFalse(falseLit, cancellation, floor)
            if (conflict != null || state.runCancelled) return conflict
        }
        return null
    }

    private fun checkPending(cancellation: ExecutionControl, floor: Int): IntArray? {
        var conflict: IntArray? = null
        drainPendingChecks { slot, entry ->
            state.noteLearnedAssertion(entry.factorId)
            conflict = checkEntryImmediate(slot, entry, cancellation, floor)
            conflict == null && !state.runCancelled
        }
        return conflict
    }

    fun checkFactorImmediate(factorId: Int): Boolean {
        val slot = slotOfFactor(factorId)
        if (slot < 0) return true
        val entry = rows[slot]
        if (entry.retired) return true
        state.noteLearnedAssertion(factorId)
        val conflict = checkEntryImmediate(slot, entry, ExecutionControl.Never, Int.MAX_VALUE)
        if (conflict != null) {
            state.conflictLevels = conflict
            return false
        }
        return true
    }

    private fun checkEntryImmediate(slot: Int, entry: Entry, cancellation: ExecutionControl, floor: Int): IntArray? {
        val slack = entry.slack
        if (slack < 0L) return recordConflict(entry, -slack - 1L)
        if (entry.size > 0 && entry.maxWeight > slack) {
            val startUndo = undoRowId.size
            try {
                pinHeavierThan(slot, entry, slack, cancellation, floor)
            } finally {
                commitUndoFrame(startUndo)
            }
        }
        return null
    }

    private fun propagateFalse(falseLit: Int, cancellation: ExecutionControl, floor: Int): IntArray? {
        var conflict: IntArray? = null
        sweepPostings(
            falseLit,
            weightsOf = { checkNotNull(it.propagator).weights },
            recordConflict = { _, entry, excess -> conflict = recordConflict(entry, excess) },
            pinHeavierThan = { slot, entry, slack -> pinHeavierThan(slot, entry, slack, cancellation, floor) },
            propagateExact = { _, _ -> error("general rows have word weights") },
        )
        return conflict
    }

    private fun pinHeavierThan(
        slot: Int,
        entry: Entry,
        slack: Long,
        cancellation: ExecutionControl,
        floor: Int,
    ): Boolean {
        val prop = checkNotNull(entry.propagator)
        val lits = prop.literals
        val fid = entry.factorId
        val level = state.levelToDecisionVar.size
        val stores = state.booleanReasons.storesAntecedents
        return advancePrefix(slot, entry, prop.weights, slack, cancellation, floor) { term, weight ->
            val lit = lits[term]
            val v = Lit.variable(lit)
            if (state.boolValues[v] == null) {
                state.noteLearnedAssertion(fid)
                state.noteLearnedUse(fid)
                state.currentFactor = if (level == 0) -1 else fid
                state.currentLevel = level
                val reason = if (level == 0 || !stores) null else {
                    val excess = weight - slack - 1L
                    val marker = state.lazyReasonSlots(3, fid)
                    marker[LAZY_PAYLOAD] = term
                    marker[LAZY_PAYLOAD + 1] = excess.toInt()
                    marker[LAZY_PAYLOAD + 2] = (excess ushr 32).toInt()
                    marker
                }
                check(state.pinBool(v, Lit.isPositive(lit), reason))
            }
        }
    }

    private fun recordConflict(entry: Entry, excess: Long): IntArray {
        val fid = entry.factorId
        val prop = checkNotNull(entry.propagator)
        state.noteLearnedAssertion(fid)
        state.noteLearnedUse(fid)
        lastConflictFactor = fid
        lastConflictExcess = excess
        state.currentFactor = fid
        state.seedConflictFactor(fid)
        val out = falseLevels(prop.literals) { state.litFalse(it) }
        state.conflictLevels = out
        return out
    }

    fun conflictClause(factorId: Int): IntArray? {
        val slot = slotOfFactor(factorId)
        if (slot < 0) return null
        val entry = rows[slot]
        val prop = entry.propagator ?: return null
        val excess = if (lastConflictFactor == factorId) lastConflictExcess else 0L
        return explainRow(state, prop, excludedTerm = -1, excess = excess, atTrail = -1,
            atLevel = state.levelToDecisionVar.size)
    }

    fun recheckAfterUndo(factorId: Int): Boolean {
        val slot = slotOfFactor(factorId)
        if (slot < 0) return false
        val entry = rows[slot]
        if (entry.retired) return false
        enqueuePendingCheck(slot, entry)
        return true
    }

    fun onRetraction(newTrailSize: Int, newLevel: Int) {
        if (bcpHead > newTrailSize) bcpHead = newTrailSize
        lastConflictFactor = -1
        retractRows(newTrailSize, newLevel) { slot, entry ->
            val prop = checkNotNull(entry.propagator)
            val slack = computeSlack(prop.literals, prop.weights, entry.limit, newTrailSize)
            resetSlack(slot, entry, slack, entry.maxWeight)
        }
    }

    fun retireFactor(factorId: Int) {
        val slot = slotOfFactor(factorId)
        if (slot < 0) return
        slotByLearned[factorId - state.baseFactorCount] = -1
        retireSlot(slot)
    }

    private fun retireSlot(slot: Int) {
        val entry = rows[slot]
        if (entry.retired) return
        val literals = checkNotNull(entry.propagator).literals
        entry.propagator = null
        retirePostings(entry, literals)
    }

    // Retires worst-first non-permanent, unreferenced general-lane PB rows down to half the posting cap.
    fun reduce(cap: Int, tiered: Boolean, glueThreshold: Int, midThreshold: Int): Int {
        if (activeCount == 0) return 0
        val postingCap = postingCap(cap)
        if (activePostings <= postingCap) return 0
        val targetPostings = (postingCap / PB_POSTING_REDUCE_DIVISOR).coerceAtLeast(1L)
        val candidates = PbReductionCandidates(glueThreshold)
        val base = state.baseFactorCount
        val store = state.learned.store
        val active = activeRowIds()
        for (i in 0 until active.size) {
            val slot = active[i]
            val entry = rows[slot]
            val learnedIdx = entry.factorId - base
            if (learnedIdx !in 0 until state.learned.size || state.learned.retiredOf(learnedIdx)) continue
            if (store[learnedIdx, GeneralLearnedRows.PERMANENT] == 1) continue
            val stages = store[learnedIdx, GeneralLearnedRows.STAGES]
            if (stages and 1 == 0 || stages and 4 != 0) continue
            if (store[learnedIdx, GeneralLearnedRows.BOOL_REASONS] > 0) continue
            val lbd = store[learnedIdx, GeneralLearnedRows.LBD]
            val used = state.learned.usedOf(learnedIdx)
            var tier: ClauseTier? = null
            if (tiered) {
                tier = ClauseTier.entries[store[learnedIdx, GeneralLearnedRows.TIER]]
                    .resolved(lbd, glueThreshold, midThreshold)
                store[learnedIdx, GeneralLearnedRows.TIER] = tier.afterReduction(used).ordinal
            }
            state.learned.clearUsed(learnedIdx)
            candidates.add(slot, lbd, used, tier)
        }
        var retired = 0
        fun drain(list: IntArrayList) {
            if (activePostings <= targetPostings || list.size == 0) return
            sortWorstFirst(list)
            for (i in 0 until list.size) {
                if (activePostings <= targetPostings) break
                val slot = list[i]
                val entry = rows[slot]
                val learnedIdx = entry.factorId - base
                state.learned.retire(learnedIdx, LearnedKind.Pb)
                store[learnedIdx] = RetiredLearnedPropagator
                store.setPayload(learnedIdx, null)
                slotByLearned[learnedIdx] = -1
                retireSlot(slot)
                retired++
            }
        }
        drain(candidates.idle)
        drain(candidates.overflow)
        drain(candidates.core)
        if (retired > 0) state.learned.capRanking.invalidateRetiredHandles()
        return retired
    }

    override fun compareWorstFirst(a: Entry, b: Entry): Int {
        val store = state.learned.store
        val first = a.factorId - state.baseFactorCount
        val second = b.factorId - state.baseFactorCount
        val lbd = store[second, GeneralLearnedRows.LBD].compareTo(store[first, GeneralLearnedRows.LBD])
        if (lbd != 0) return lbd
        val size = b.size.compareTo(a.size)
        return if (size != 0) size else store.admission(first).compareTo(store.admission(second))
    }

    fun sweepRetiredWatches(budget: ReclamationPreparation) {
        if (retiredCount == 0) return
        for (lit in watches.indices) {
            if (!watchHasRetired[lit]) continue
            val list = watches[lit]
            if (list == null) {
                watchHasRetired[lit] = false
                continue
            }
            budget.visit(list.size.toLong() + 2L)
            dropRetiredPostings(lit, list)
            if (list.size == 0) watches[lit] = null
            budget.advanced()
        }
    }

    fun prepareRemap(budget: ReclamationPreparation) {
        var postings = 0L
        for (list in watches) if (list != null) postings += list.size.toLong()
        val total = rows.size.toLong() * 4L + watches.size.toLong() + postings + undoRowId.size.toLong() + 8L
        budget.atomic(total, rows.size.toLong() * Int.SIZE_BYTES)
    }

    // Remaps factor IDs and compacts retired slots during general learned-store compaction.
    fun remap(baseFactorCount: Int, factorRemap: IntArray) {
        val slotRemap = IntArray(rows.size) { -1 }
        var survivors = 0
        for (i in rows.indices) {
            state.work++
            val entry = rows[i]
            if (entry.retired) continue
            val oldIdx = entry.factorId - baseFactorCount
            val newIdx = if (oldIdx in factorRemap.indices) factorRemap[oldIdx] else -1
            if (newIdx >= 0) {
                entry.factorId = baseFactorCount + newIdx
                slotRemap[i] = survivors++
            } else {
                retireSlot(i)
            }
        }
        compactRows(slotRemap, survivors)
        slotByLearned.fill(-1)
        for (slot in rows.indices) {
            val idx = rows[slot].factorId - baseFactorCount
            ensureSlotCapacity(idx)
            slotByLearned[idx] = slot
        }
        lastConflictFactor = -1
    }

    fun sharingMemory(sample: SharingMemoryObservation, protected: SharingMemoryObservation.Seen<Int>): Long {
        val base = state.baseFactorCount
        var anyProtected = false
        for (entry in rows) {
            sample.step()
            val idx = entry.factorId - base
            val isProt = !entry.retired && idx >= 0 && sample.contains(protected, idx)
            if (isProt) anyProtected = true
            sample.owned(entry, ENTRY_BYTES, isProt)
        }
        var bytes = ownColumns(sample, anyProtected) + sample.ownedArray(slotByLearned, anyProtected)
        for (list in watches) {
            if (list == null) continue
            sample.step()
            var listProt = false
            for (k in 0 until list.size) {
                val entry = rows[list[k].toInt()]
                val idx = entry.factorId - base
                if (!entry.retired && idx >= 0 && sample.contains(protected, idx)) {
                    listProt = true
                    break
                }
            }
            bytes += sample.ownedArray(list, listProt)
        }
        return bytes
    }

    internal companion object {
        private const val ENTRY_BYTES = 72L

        fun explainRow(
            state: PropagationState,
            prop: WatchedPseudoBooleanPropagator,
            excludedTerm: Int,
            excess: Long,
            atTrail: Int,
            atLevel: Int,
        ): IntArray {
            val weights = prop.weights
            return explainPbRow(
                state, prop.literals, excludedTerm, excess, atTrail, atLevel,
                isFalse = { state.litFalse(it) },
                weightAt = { weights[it] },
            )
        }
    }
}
