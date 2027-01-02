package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.solver.search.ClauseTier
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList

@InternalKlauseApi
abstract class PbSlackRow(var slack: Long, var prefix: Int, var baseTrailPos: Int) {
    var retired: Boolean = false
    var inPendingCheck: Boolean = false
}

// Learned pseudo-Boolean rows over static per-literal postings, with trailed slack and prefix per row. Retirement is
// logical: a retired row's postings are dropped when their literal is next touched, and `compactRows` frees its slot.
@InternalKlauseApi
abstract class PbSlackRows<R : PbSlackRow>(state: PropagationState) : TrailedSlackRows(state) {
    protected val rows = ArrayList<R>()
    private var literalCount = state.numBoolVars * 2
    protected var watches: Array<LongArrayList?> = arrayOfNulls(literalCount)
    protected var watchHasRetired = BooleanArray(literalCount)

    // Both lanes advance the trail head before the sweep. Later admissions already include that pin
    // in their slack, so the unfinished range ends at the original list size.
    internal class Sweep(val literal: Int, var next: Int, var end: Int, var write: Int)
    private var suspended: Sweep? = null
    protected val suspendedLiteral: Int get() = suspended?.literal ?: Lit.NONE

    fun growLiterals(newLiteralCount: Int) {
        if (newLiteralCount <= literalCount) return
        if (newLiteralCount > watches.size) {
            val nextCap = maxOf(newLiteralCount, watches.size * 2)
            watches = watches.copyOf(nextCap)
            watchHasRetired = watchHasRetired.copyOf(nextCap)
        }
        literalCount = newLiteralCount
    }

    // Rows admitted above level 0 whose `baseTrailPos` exceeds 0, kept sorted ascending by `baseTrailPos` so
    // non-root retractions inspect only the affected suffix instead of rescanning every learned row.
    protected val unsyncedBaseRows = IntArrayList()

    // Rows needing an immediate check on the next pass, such as after a retraction resync.
    protected val pendingChecks = IntArrayList()

    // Every active row id, ascending, plus the ids retired since [activeRowIds] last dropped them.
    private val activeIds = IntArrayList()

    // Membership of `state.boolPinOrder[pendingPinHead until pendingPinTail]`, kept across admissions in one batch.
    private val pendingPins = IntHashSet()
    private var pendingPinHead = -1
    private var pendingPinTail = 0

    protected var retiredCount = 0
    protected var activePostings = 0L

    val activeCount: Int get() = rows.size - retiredCount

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
        if (row.baseTrailPos > 0) {
            val pos = row.baseTrailPos
            var idx = unsyncedBaseRows.size
            unsyncedBaseRows.add(rowId)
            while (idx > 0 && rows[unsyncedBaseRows[idx - 1]].baseTrailPos > pos) {
                unsyncedBaseRows[idx] = unsyncedBaseRows[idx - 1]
                idx--
            }
            unsyncedBaseRows[idx] = rowId
        }
    }

    protected fun invalidatePendingPins() {
        if (pendingPinHead >= 0) {
            pendingPinHead = -1
            pendingPinTail = 0
            pendingPins.clearToInitialCapacity()
        }
    }

    // Indexes `state.boolPinOrder[head until trail.size)` once per pending batch so admission checks are O(1).
    protected fun syncPendingPins(head: Int, interruptible: Boolean): IntHashSet {
        val trail = state.boolPinOrder
        val tail = trail.size
        if (pendingPinHead < 0 || head < pendingPinHead || pendingPinTail > tail || head >= pendingPinTail) {
            pendingPins.clearToInitialCapacity()
            pendingPinHead = head
            pendingPinTail = head
        } else if (head > pendingPinHead) {
            var i = pendingPinHead
            try {
                while (i < head) {
                    if (interruptible) state.checkFiniteWork() else state.work++
                    pendingPins.remove(trail[i])
                    i++
                }
            } finally {
                pendingPinHead = i
            }
        }
        var i = pendingPinTail
        try {
            while (i < tail) {
                if (interruptible) state.checkFiniteWork() else state.work++
                pendingPins.add(trail[i])
                i++
            }
        } finally {
            pendingPinTail = i
        }
        return pendingPins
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
            val cursor = suspended?.takeIf { it.literal == lit }
            val next = cursor?.next ?: -1
            val end = cursor?.end ?: -1
            var write = 0
            for (read in 0 until list.size) {
                if (read == next) cursor?.next = write
                if (read == end) cursor?.end = write
                state.work++
                val posting = list[read]
                val nextId = remap[posting.toInt()]
                if (nextId < 0) continue
                list[write++] = packPosting(nextId, (posting ushr 32).toInt())
            }
            if (cursor != null) {
                if (next == list.size) cursor.next = write
                if (end == list.size) cursor.end = write
                cursor.write = cursor.next
            }
            list.truncateTo(write)
            watchHasRetired[lit] = false
            if (write == 0) watches[lit] = null
        }
        remapUndoRows(remap)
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

    final override fun restore() = restoreFrame(
        restoreSlack = { rowId, slack -> rows[rowId].slack = slack },
        restorePrefix = { rowId, prefix -> rows[rowId].prefix = prefix },
    )

    // The slack left by the literals `isFalse` holds for, counting only the pins below `head`.
    internal inline fun slackBelow(
        literals: IntArray,
        weights: LongArray,
        limit: Long,
        head: Int,
        interruptible: Boolean,
        isFalse: (Int) -> Boolean,
    ): Long {
        val allProcessed = head >= state.boolPinOrder.size
        if (allProcessed) invalidatePendingPins()
        var pending: IntHashSet? = null
        var slack = limit
        for (k in literals.indices) {
            if (interruptible) state.checkFiniteWork() else state.work++
            val lit = literals[k]
            if (!isFalse(lit)) continue
            if (!allProcessed) {
                val indexed = pending ?: syncPendingPins(head, interruptible).also { pending = it }
                if (Lit.variable(lit) in indexed) continue
            }
            slack -= weights[k]
        }
        return slack
    }

    // Runs `check` on every pending row until it fails. A cancelled pass keeps the failed row and the rest pending.
    internal inline fun drainPendingChecks(check: (Int, R) -> Boolean): Boolean {
        var i = 0
        while (i < pendingChecks.size) {
            val rowId = pendingChecks[i++]
            val row = rows[rowId]
            row.inPendingCheck = false
            if (row.retired) continue
            if (check(rowId, row)) continue
            if (state.runCancelled) {
                row.inPendingCheck = true
                var write = 0
                pendingChecks[write++] = rowId
                while (i < pendingChecks.size) pendingChecks[write++] = pendingChecks[i++]
                pendingChecks.truncateTo(write)
            } else {
                for (j in i until pendingChecks.size) rows[pendingChecks[j]].inPendingCheck = false
                pendingChecks.clear()
            }
            return false
        }
        pendingChecks.clear()
        return true
    }

    // Swap each live posting into the first retired slot. At every pause or backtrack the whole
    // list still contains every live posting exactly once, in admission order.
    internal inline fun sweepPostings(
        falseLit: Int,
        cancellation: ExecutionControl,
        floor: Int,
        weightsOf: (R) -> LongArray?,
        recordConflict: (Int, R, Long) -> Unit,
        pinHeavierThan: (Int, R, Long) -> Boolean,
        propagateExact: (Int, R) -> Boolean,
    ): Boolean {
        val cursor = suspended
        suspended = null
        val list = watches[falseLit] ?: return true
        val end = cursor?.end ?: list.size
        var i = cursor?.next ?: 0
        var write = cursor?.write ?: 0
        val cleaning = watchHasRetired[falseLit]
        undoFrame {
            while (i < end) {
                if (state.work >= state.workLimit || stopRequested(cancellation, i, floor)) {
                    state.runCancelled = true
                    suspended = Sweep(falseLit, i, end, write)
                    return false
                }
                state.work++
                val posting = list[i++]
                val rowId = posting.toInt()
                val row = rows[rowId]
                if (cleaning) {
                    if (row.retired) continue
                    state.work++
                    if (write != i - 1) {
                        list[i - 1] = list[write]
                        list[write] = posting
                    }
                }
                write++
                val weights = weightsOf(row)
                val completed = if (weights == null) {
                    propagateExact(rowId, row)
                } else {
                    val oldSlack = row.slack
                    val slack = oldSlack - weights[(posting ushr 32).toInt()]
                    logSlack(rowId, oldSlack)
                    row.slack = slack
                    if (slack < 0L) {
                        recordConflict(rowId, row, -slack - 1L)
                        return false
                    }
                    val prefix = row.prefix
                    prefix >= weights.size || weights[prefix] <= slack || pinHeavierThan(rowId, row, slack)
                }
                if (!completed) {
                    if (state.runCancelled) {
                        // The debit is trailed. Finish the row through the pending queue before the suffix.
                        enqueuePendingCheck(rowId, row)
                        suspended = Sweep(falseLit, i, end, write)
                    }
                    return false
                }
            }
        }
        if (cleaning && end == list.size) {
            list.truncateTo(write)
            // A reduction between slices can retire an already visited row.
            if (cursor == null) watchHasRetired[falseLit] = false
        }
        return true
    }

    // Moves the row's prefix over the terms heavier than `slack`, which `visit` gets by index and weight.
    internal inline fun advancePrefix(
        rowId: Int,
        row: R,
        weights: LongArray,
        slack: Long,
        cancellation: ExecutionControl,
        floor: Int,
        visit: (Int, Long) -> Unit,
    ): Boolean {
        val oldPrefix = row.prefix
        var next = oldPrefix
        var visited = 0
        var completed = true
        while (next < weights.size) {
            val weight = weights[next]
            if (weight <= slack) break
            if (state.work >= state.workLimit || stopRequested(cancellation, visited++, floor)) {
                state.runCancelled = true
                completed = false
                break
            }
            state.work++
            visit(next, weight)
            next++
        }
        if (next != oldPrefix) {
            logPrefix(rowId, oldPrefix)
            row.prefix = next
        }
        return completed
    }

    // Distinct levels above the root that falsified a literal.
    internal inline fun falseLevels(literals: IntArray, isFalse: (Int) -> Boolean): IntArray {
        val reasons = state.booleanReasons
        val levels = IntHashSet()
        for (lit in literals) {
            state.work++
            if (isFalse(lit)) {
                val level = reasons.levelAt(Lit.variable(lit))
                if (level > 0) levels.add(level)
            }
        }
        return levels.toIntArray()
    }

    // `resync` recomputes only the rows whose `baseTrailPos` exceeds the new trail end. Because
    // `unsyncedBaseRows` stays sorted ascending by `baseTrailPos`, non-root backtracks walk only the affected suffix.
    internal inline fun retractRows(newTrailSize: Int, newLevel: Int, resync: (Int, R) -> Unit) {
        suspended = null
        invalidatePendingPins()
        dropRetiredChecks()
        val count = unsyncedBaseRows.size
        if (count == 0) return
        if (newLevel == 0) {
            for (i in 0 until count) {
                val rowId = unsyncedBaseRows[i]
                val row = rows[rowId]
                if (row.retired) continue
                if (row.baseTrailPos > newTrailSize) resync(rowId, row)
                row.baseTrailPos = 0
            }
            unsyncedBaseRows.clear()
            return
        }
        var split = count
        while (split > 0 && rows[unsyncedBaseRows[split - 1]].baseTrailPos > newTrailSize) split--
        if (split == count) return
        var write = split
        for (i in split until count) {
            val rowId = unsyncedBaseRows[i]
            val row = rows[rowId]
            if (row.retired) continue
            resync(rowId, row)
            row.baseTrailPos = newTrailSize
            unsyncedBaseRows[write++] = rowId
        }
        unsyncedBaseRows.truncateTo(write)
    }

    protected fun dropRetiredChecks() {
        var kept = 0
        for (i in 0 until pendingChecks.size) {
            val rowId = pendingChecks[i]
            val row = rows[rowId]
            if (row.retired) row.inPendingCheck = false else pendingChecks[kept++] = rowId
        }
        pendingChecks.truncateTo(kept)
    }

    protected fun resetSlack(rowId: Int, row: R, slack: Long, maxWeight: Long) {
        row.slack = slack
        row.prefix = 0
        if (slack < maxWeight) enqueuePendingCheck(rowId, row)
    }

    internal companion object {
        fun packPosting(rowId: Int, termIndex: Int): Long =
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

// The false literals that explain a row's deduction. `excess` is the weight the deduction can spare, spent on literals
// falsified below `atLevel`.
internal inline fun explainPbRow(
    state: PropagationState,
    literals: IntArray,
    excludedTerm: Int,
    excess: Long,
    atTrail: Int,
    atLevel: Int,
    isFalse: (Int) -> Boolean,
    weightAt: (Int) -> Long,
): IntArray = state.withReasonBuffer { out ->
    val reasons = state.booleanReasons
    var remaining = excess
    for (i in literals.size - 1 downTo 0) {
        // Only lazy deductions run under reasonOf, which abandons the build on interruption.
        if (atTrail >= 0) state.checkFiniteWork() else state.work++
        if (i == excludedTerm) continue
        val lit = literals[i]
        if (!isFalse(lit)) continue
        val v = Lit.variable(lit)
        val level = reasons.levelAt(v)
        if (level <= state.bindingTop || (atTrail >= 0 && !state.boolPinnedAt(v, atTrail))) continue
        if (level < atLevel && remaining > 0L) {
            val w = weightAt(i)
            if (w in 0L..remaining) {
                remaining -= w
                continue
            }
        }
        out.add(lit)
    }
    out.toIntArray()
}

internal fun explainPbRow(
    state: PropagationState,
    literals: IntArray,
    weights: LongArray,
    excludedTerm: Int,
    excess: Long,
    atTrail: Int,
    atLevel: Int,
): IntArray = explainPbRow(
    state, literals, excludedTerm, excess, atTrail, atLevel,
    isFalse = { state.litFalse(it) },
    weightAt = { weights[it] },
)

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
