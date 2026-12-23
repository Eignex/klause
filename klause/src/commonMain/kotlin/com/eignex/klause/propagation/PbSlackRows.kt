package com.eignex.klause.propagation

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

internal abstract class PbSlackRow(var slack: Long, var prefix: Int, var baseTrailPos: Int) {
    var retired: Boolean = false
    var inPendingCheck: Boolean = false
}

// Learned pseudo-Boolean rows over static per-literal postings, with trailed slack and prefix per row. Retirement is
// logical: a retired row's postings are dropped when their literal is next touched, and `compactRows` frees its slot.
internal abstract class PbSlackRows<R : PbSlackRow>(protected val state: PropagationState) : Trailed {
    protected val rows = ArrayList<R>()
    private val literalCount = state.problem.numBoolVars * 2
    protected val watches: Array<LongArrayList?> = arrayOfNulls(literalCount)
    protected val watchHasRetired = BooleanArray(literalCount)

    // Rows admitted above level 0 whose `baseTrailPos` exceeds 0 and may need a slack resync on retraction.
    protected val unsyncedBaseRows = IntArrayList()

    // Rows needing an immediate check on the next pass, such as after a retraction resync.
    protected val pendingChecks = IntArrayList()

    // Reversible trail of `slack` (non-negative row id) and `prefix` (bitwise inverted row id) updates, batched per
    // propagation step.
    protected val undoRowId = IntArrayList()
    private val undoOldValue = LongArrayList()
    private val undoFrameStart = IntArrayList()

    // Every active row id, ascending, plus the ids retired since [activeRowIds] last dropped them.
    private val activeIds = IntArrayList()

    protected var retiredCount = 0
    protected var activePostings = 0L

    val activeCount: Int get() = rows.size - retiredCount
    val activePostingCount: Long get() = activePostings

    protected fun postingCap(cap: Int): Long = cap.toLong().coerceAtLeast(1L) * PB_POSTING_CAP_PER_CLAUSE

    protected fun postRow(rowId: Int, row: R, literals: IntArray) {
        state.work += literals.size.toLong() * 2L + 4L
        for (k in literals.indices) {
            val lit = literals[k]
            val list = watches[lit] ?: LongArrayList(4).also { watches[lit] = it }
            list.add(packPosting(rowId, k))
        }
        activePostings += literals.size.toLong()
        activeIds.add(rowId)
        if (row.baseTrailPos > 0) unsyncedBaseRows.add(rowId)
    }

    // When `head` is short of the trail's end, only the pins strictly below it have already fired.
    protected fun pinIndexBefore(v: Int, head: Int): Boolean {
        val trail = state.boolPinOrder
        for (i in head until trail.size) {
            if (trail[i] == v) return false
        }
        return true
    }

    protected fun enqueuePendingCheck(rowId: Int, row: R) {
        if (!row.inPendingCheck && !row.retired) {
            row.inPendingCheck = true
            pendingChecks.add(rowId)
        }
    }

    protected fun retirePostings(row: R, literals: IntArray) {
        row.retired = true
        retiredCount++
        activePostings -= literals.size.toLong()
        for (lit in literals) watchHasRetired[lit] = true
    }

    // Retired slots stay in [rows] until a compaction, which above level 0 may be arbitrarily far off, so a pass over
    // the active rows reads this index instead: each retired id is visited once and then dropped.
    protected fun activeRowIds(): IntArrayList {
        var kept = 0
        for (i in 0 until activeIds.size) {
            state.work++
            val rowId = activeIds[i]
            if (!rows[rowId].retired) activeIds[kept++] = rowId
        }
        activeIds.truncateTo(kept)
        return activeIds
    }

    protected fun dropRetiredPostings(lit: Int, list: LongArrayList) {
        var write = 0
        for (read in 0 until list.size) {
            state.work++
            val posting = list[read]
            if (rows[posting.toInt()].retired) continue
            if (write != read) list[write] = posting
            write++
        }
        list.truncateTo(write)
        watchHasRetired[lit] = false
    }

    // Negative when [a] is retired ahead of [b].
    protected abstract fun compareWorstFirst(a: R, b: R): Int

    protected fun sortWorstFirst(ids: IntArrayList) {
        val n = ids.size
        if (n <= 1) return
        val order = argsortBy(n) { a, b -> compareWorstFirst(rows[ids[a]], rows[ids[b]]) }
        val sorted = IntArray(n) { ids[order[it]] }
        for (i in 0 until n) ids[i] = sorted[i]
    }

    // Moves the [survivors] rows to the slots [remap] gives them; a row mapped to -1 leaves.
    protected fun compactRows(remap: IntArray, survivors: Int) {
        for (lit in watches.indices) {
            val list = watches[lit] ?: continue
            var write = 0
            for (read in 0 until list.size) {
                state.work++
                val posting = list[read]
                val nextId = remap[posting.toInt()]
                if (nextId < 0) continue
                list[write++] = packPosting(nextId, (posting ushr 32).toInt())
            }
            list.truncateTo(write)
            watchHasRetired[lit] = false
            if (write == 0) watches[lit] = null
        }
        for (i in 0 until undoRowId.size) {
            val encoded = undoRowId[i]
            if (encoded == RETIRED_UNDO) continue
            val nextId = remap[if (encoded >= 0) encoded else encoded.inv()]
            undoRowId[i] = when {
                nextId < 0 -> RETIRED_UNDO
                encoded >= 0 -> nextId
                else -> nextId.inv()
            }
        }
        remapIds(unsyncedBaseRows, remap)
        remapIds(pendingChecks, remap)
        remapIds(activeIds, remap)
        for (i in rows.indices) {
            val target = remap[i]
            if (target >= 0 && target != i) rows[target] = rows[i]
        }
        while (rows.size > survivors) rows.removeAt(rows.size - 1)
        retiredCount = 0
    }

    private fun remapIds(ids: IntArrayList, remap: IntArray) {
        var kept = 0
        for (i in 0 until ids.size) {
            val nextId = remap[ids[i]]
            if (nextId >= 0) ids[kept++] = nextId
        }
        ids.truncateTo(kept)
    }

    protected fun logSlack(rowId: Int, oldSlack: Long) {
        if (!state.undoLogging) return
        undoRowId.add(rowId)
        undoOldValue.add(oldSlack)
    }

    protected fun logPrefix(rowId: Int, oldPrefix: Int) {
        if (!state.undoLogging) return
        undoRowId.add(rowId.inv())
        undoOldValue.add(oldPrefix.toLong())
    }

    protected fun commitUndoFrame(startUndo: Int) {
        if (undoRowId.size > startUndo) {
            undoFrameStart.add(startUndo)
            state.logReversible(this)
        }
    }

    final override fun restore() {
        val frameIdx = undoFrameStart.size - 1
        val target = undoFrameStart[frameIdx]
        undoFrameStart.truncateTo(frameIdx)
        var i = undoRowId.size - 1
        while (i >= target) {
            val encoded = undoRowId[i]
            if (encoded != RETIRED_UNDO) {
                val value = undoOldValue[i]
                if (encoded >= 0) {
                    rows[encoded].slack = value
                } else {
                    rows[encoded.inv()].prefix = value.toInt()
                }
            }
            i--
        }
        undoRowId.truncateTo(target)
        undoOldValue.truncateTo(target)
    }

    // Returns the bytes of the columns owned here, which leave out the rows, their postings and reference arrays.
    protected fun ownColumns(sample: SharingMemoryObservation, protected: Boolean): Long {
        sample.owned(this, OBJECT_BYTES, protected)
        sample.ownedReferences(rows, rows.size.toLong(), protected)
        sample.ownedReferences(watches, watches.size.toLong(), protected)
        sample.owned(watchHasRetired, watchHasRetired.size.toLong(), protected)
        var bytes = OBJECT_BYTES + watchHasRetired.size.toLong()
        for (column in listOf(unsyncedBaseRows, pendingChecks, activeIds, undoRowId, undoFrameStart)) {
            bytes += sample.ownedArray(column, protected)
        }
        return bytes + sample.ownedArray(undoOldValue, protected)
    }

    protected fun stopRequested(cancellation: ExecutionControl, count: Int, floor: Int): Boolean {
        if (cancellation === ExecutionControl.Never || count < floor) return false
        val due = cancellation.stopPolling?.due(1) ?: ((count and NATIVE_CANCEL_POLL_MASK) == 0)
        return due && cancellation()
    }

    internal companion object {
        private const val RETIRED_UNDO = Int.MIN_VALUE
        private const val OBJECT_BYTES = 128L

        private fun packPosting(rowId: Int, termIndex: Int): Long =
            (termIndex.toLong() shl 32) or (rowId.toLong() and 0xFFFFFFFFL)

        // Heaviest term first. Terms heavier than the minimum weight are partitioned ahead of the tail, so a
        // mostly-uniform row avoids an O(n log n) sort.
        fun sortDescending(weights: LongArray, literals: IntArray): Pair<LongArray, IntArray> {
            val n = literals.size
            var minW = Long.MAX_VALUE
            var descending = true
            for (i in 0 until n) {
                val w = weights[i]
                if (w < minW) minW = w
                if (i > 0 && w > weights[i - 1]) descending = false
            }
            if (descending) return weights.copyOf() to literals.copyOf()
            var heavyCount = 0
            for (i in 0 until n) if (weights[i] > minW) heavyCount++
            if (heavyCount * PB_HEAVY_SORT_RATIO <= n) {
                val sortedW = LongArray(n)
                val sortedL = IntArray(n)
                val heavyIdx = IntArray(heavyCount)
                var h = 0
                var tail = heavyCount
                for (i in 0 until n) {
                    if (weights[i] > minW) {
                        heavyIdx[h++] = i
                    } else {
                        sortedW[tail] = weights[i]
                        sortedL[tail] = literals[i]
                        tail++
                    }
                }
                if (heavyCount > 1) {
                    val order = argsortBy(heavyCount) { a, b -> weights[heavyIdx[b]].compareTo(weights[heavyIdx[a]]) }
                    for (i in 0 until heavyCount) {
                        val src = heavyIdx[order[i]]
                        sortedW[i] = weights[src]
                        sortedL[i] = literals[src]
                    }
                } else if (heavyCount == 1) {
                    val src = heavyIdx[0]
                    sortedW[0] = weights[src]
                    sortedL[0] = literals[src]
                }
                return sortedW to sortedL
            }
            val order = argsortBy(n) { a, b -> weights[b].compareTo(weights[a]) }
            return LongArray(n) { weights[order[it]] } to IntArray(n) { literals[order[it]] }
        }
    }
}

// Rows a reduction may retire, by how readily it gives them up.
internal class PbReductionCandidates(private val glueThreshold: Int) {
    val idle = IntArrayList()
    val overflow = IntArrayList()
    val core = IntArrayList()

    // [tier] is the one the row entered the reduction with, or null when tiers are off.
    fun add(rowId: Int, lbd: Int, used: Boolean, tier: ClauseTier?) {
        val isCore = if (tier == null) lbd <= glueThreshold else tier == ClauseTier.CORE
        when {
            isCore -> core.add(rowId)
            !used && tier != ClauseTier.MID -> idle.add(rowId)
            else -> overflow.add(rowId)
        }
    }
}
