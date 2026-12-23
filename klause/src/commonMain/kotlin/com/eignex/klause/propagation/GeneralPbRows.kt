package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.WatchedPseudoBooleanPropagator
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.storage.borrowBackingArray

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
        var total = 0L
        for (i in 0 until n) total += weights[i]
        val limit = total - propagator.boundValue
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

    private fun computeSlack(literals: IntArray, weights: LongArray, limit: Long, processedHead: Int): Long {
        val allProcessed = processedHead >= state.boolPinOrder.size
        var slack = limit
        for (k in literals.indices) {
            state.work++
            val lit = literals[k]
            if (state.litFalse(lit)) {
                if (allProcessed || pinIndexBefore(Lit.variable(lit), processedHead)) slack -= weights[k]
            }
        }
        return slack
    }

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
        var i = 0
        while (i < pendingChecks.size) {
            val slot = pendingChecks[i++]
            val entry = rows[slot]
            entry.inPendingCheck = false
            if (entry.retired) continue
            state.noteLearnedAssertion(entry.factorId)
            val conflict = checkEntryImmediate(slot, entry, cancellation, floor)
            if (conflict != null || state.runCancelled) {
                if (state.runCancelled) {
                    // Re-queue this entry and all remaining entries so the next pass completes them.
                    entry.inPendingCheck = true
                    var write = 0
                    pendingChecks[write++] = slot
                    while (i < pendingChecks.size) pendingChecks[write++] = pendingChecks[i++]
                    pendingChecks.truncateTo(write)
                } else {
                    for (j in i until pendingChecks.size) rows[pendingChecks[j]].inPendingCheck = false
                    pendingChecks.clear()
                }
                return conflict
            }
        }
        pendingChecks.clear()
        return null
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
        val list = watches[falseLit] ?: return null
        if (watchHasRetired[falseLit]) dropRetiredPostings(falseLit, list)
        val size = list.size
        if (size == 0) return null
        val startUndo = undoRowId.size
        var work = 0L
        var i = 0
        return try {
            while (i < size) {
                val posting = list[i++]
                val slot = posting.toInt()
                val entry = rows[slot]
                work++
                if (entry.retired) continue
                val prop = entry.propagator ?: continue
                val termIdx = (posting ushr 32).toInt()
                val weights = prop.weights
                val oldSlack = entry.slack
                val newSlack = oldSlack - weights[termIdx]
                logSlack(slot, oldSlack)
                entry.slack = newSlack
                if (newSlack < 0L) {
                    state.work += work
                    work = 0L
                    return recordConflict(entry, -newSlack - 1L)
                }
                val prefix = entry.prefix
                if (prefix < weights.size && weights[prefix] > newSlack) {
                    state.work += work
                    work = 0L
                    if (!pinHeavierThan(slot, entry, newSlack, cancellation, floor)) return null
                }
            }
            state.work += work
            null
        } finally {
            commitUndoFrame(startUndo)
        }
    }

    private fun pinHeavierThan(
        slot: Int,
        entry: Entry,
        slack: Long,
        cancellation: ExecutionControl,
        floor: Int,
    ): Boolean {
        val prop = entry.propagator ?: return true
        val lits = prop.literals
        val weights = prop.weights
        val oldPrefix = entry.prefix
        var next = oldPrefix
        var visited = 0
        val fid = entry.factorId
        val level = state.levelToDecisionVar.size
        val stores = state.booleanReasons.storesAntecedents
        while (next < weights.size) {
            val w = weights[next]
            if (w <= slack) break
            if (stopRequested(cancellation, visited++, floor)) {
                if (next != oldPrefix) {
                    logPrefix(slot, oldPrefix)
                    entry.prefix = next
                }
                state.runCancelled = true
                return false
            }
            state.work++
            val lit = lits[next]
            val v = Lit.variable(lit)
            if (state.boolValues[v] == null) {
                state.noteLearnedAssertion(fid)
                state.noteLearnedUse(fid)
                state.currentFactor = if (level == 0) -1 else fid
                state.currentLevel = level
                val reason = if (level == 0 || !stores) null else {
                    val excess = w - slack - 1L
                    val marker = state.lazyReasonSlots(3, fid)
                    marker[LAZY_PAYLOAD] = next
                    marker[LAZY_PAYLOAD + 1] = excess.toInt()
                    marker[LAZY_PAYLOAD + 2] = (excess ushr 32).toInt()
                    marker
                }
                check(state.pinBool(v, Lit.isPositive(lit), reason))
            }
            next++
        }
        if (next != oldPrefix) {
            logPrefix(slot, oldPrefix)
            entry.prefix = next
        }
        return true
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
        val reasons = state.booleanReasons
        val levels = IntHashSet()
        for (lit in prop.literals) {
            state.work++
            if (state.litFalse(lit)) {
                val lvl = reasons.levelAt(Lit.variable(lit))
                if (lvl > 0) levels.add(lvl)
            }
        }
        val out = levels.toIntArray()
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
        var keptPending = 0
        for (i in 0 until pendingChecks.size) {
            val slot = pendingChecks[i]
            val entry = rows[slot]
            if (!entry.retired) {
                pendingChecks[keptPending++] = slot
            } else {
                entry.inPendingCheck = false
            }
        }
        pendingChecks.truncateTo(keptPending)
        var keptUnsynced = 0
        for (i in 0 until unsyncedBaseRows.size) {
            val slot = unsyncedBaseRows[i]
            val entry = rows[slot]
            if (entry.retired) continue
            val prop = entry.propagator ?: continue
            if (entry.baseTrailPos > newTrailSize) {
                val newSlack = computeSlack(prop.literals, prop.weights, entry.limit, newTrailSize)
                entry.slack = newSlack
                entry.prefix = 0
                if (newSlack < entry.maxWeight) enqueuePendingCheck(slot, entry)
                entry.baseTrailPos = if (newLevel == 0) 0 else newTrailSize
            }
            if (entry.baseTrailPos > 0) unsyncedBaseRows[keptUnsynced++] = slot
        }
        unsyncedBaseRows.truncateTo(keptUnsynced)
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
        for (slot in rows.indices) {
            state.work++
            val entry = rows[slot]
            if (entry.retired) continue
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
        val slotBytes = slotByLearned.size.toLong() * Int.SIZE_BYTES
        var bytes = ownColumns(sample, anyProtected) + slotBytes
        sample.owned(slotByLearned, slotBytes, anyProtected)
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
            val arr = list.borrowBackingArray()
            val b = arr.size.toLong() * Long.SIZE_BYTES
            sample.owned(arr, b, listProt)
            bytes += b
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
            val lits = prop.literals
            val weights = prop.weights
            val reasons = state.booleanReasons
            val out = IntArrayList()
            var remaining = excess
            for (i in lits.size - 1 downTo 0) {
                state.work++
                if (i == excludedTerm) continue
                val lit = lits[i]
                if (!state.litFalse(lit)) continue
                val v = Lit.variable(lit)
                val level = reasons.levelAt(v)
                if (level <= state.bindingTop || (atTrail >= 0 && !state.boolPinnedAt(v, atTrail))) continue
                if (level < atLevel && remaining > 0L) {
                    val w = weights[i]
                    if (w in 0L..remaining) {
                        remaining -= w
                        continue
                    }
                }
                out.add(lit)
            }
            return out.toIntArray()
        }
    }
}
