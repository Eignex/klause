package com.eignex.klause.lp.engine

import com.eignex.klause.util.monotonicNanos

internal enum class LogicalBasisPivot {
    SEARCH, RECONCILE, SINGLETON,
}

internal class FreeLogicalBasisTrace(
    private val initiallyFree: BooleanArray,
    private val currentlyFree: BooleanArray,
    private val laterBound: Int,
) {
    private val exits = Array(LogicalBasisPivot.entries.size) { IntArray(3) }
    private val entries = IntArray(LogicalBasisPivot.entries.size)
    private val refactors = ArrayList<String>()
    private val totalInitiallyFree = initiallyFree.count { it }
    private val totalStillFree = initiallyFree.indices.count { initiallyFree[it] && currentlyFree[it] }
    private val totalCurrentlyFree = currentlyFree.count { it }

    private fun shape(headings: IntArray, structuralColumns: Int): String {
        if (headings.size != initiallyFree.size) return "incompatible"
        var initialOwn = 0
        var initialOther = 0
        var freeOwn = 0
        var freeOther = 0
        var activeFreeOwn = 0
        var activeFreeOther = 0
        for (slot in headings.indices) {
            val row = headings[slot] - structuralColumns
            if (row !in headings.indices) continue
            if (initiallyFree[row]) {
                if (row == slot) initialOwn++ else initialOther++
                if (currentlyFree[row]) {
                    if (row == slot) freeOwn++ else freeOther++
                }
            }
            if (currentlyFree[row]) {
                if (row == slot) activeFreeOwn++ else activeFreeOther++
            }
        }
        return "$initialOwn,$initialOther,${totalInitiallyFree - initialOwn - initialOther}/" +
            "$freeOwn,$freeOther,${totalStillFree - freeOwn - freeOther}/" +
            "$activeFreeOwn,$activeFreeOther,${totalCurrentlyFree - activeFreeOwn - activeFreeOther}"
    }

    fun checkpoint(headings: IntArray, structuralColumns: Int, valid: Boolean): String =
        if (valid) shape(headings, structuralColumns) else "unavailable"

    fun pivot(kind: LogicalBasisPivot, slot: Int, incomingRow: Int, outgoingRow: Int) {
        if (outgoingRow in initiallyFree.indices && initiallyFree[outgoingRow]) {
            val counts = exits[kind.ordinal]
            counts[if (outgoingRow == slot) 0 else 1]++
            if (currentlyFree[outgoingRow]) counts[2]++
        }
        if (incomingRow in initiallyFree.indices && initiallyFree[incomingRow]) entries[kind.ordinal]++
    }

    fun measureRefactor(
        reason: LpRefactorReason,
        headings: IntArray,
        structuralColumns: Int,
        artificialBounds: Boolean,
        refactor: () -> SimplexBasisRefactor,
    ): SimplexBasisRefactor {
        val before = shape(headings, structuralColumns)
        val start = monotonicNanos()
        val result = refactor()
        val elapsed = monotonicNanos() - start
        val after = if (result == SimplexBasisRefactor.BASIS_CHANGED) shape(headings, structuralColumns) else "-"
        refactors.add("$reason:$result:${if (artificialBounds) 1 else 0}:$elapsed:$before:$after")
        return result
    }

    fun emit(query: Int, depth: Int, start: String, end: String, pivots: Int, work: Long) {
        val changes = LogicalBasisPivot.entries.joinToString("/") { kind ->
            val ordinal = kind.ordinal
            "${exits[ordinal].joinToString(",")},${entries[ordinal]}"
        }
        println(
            "LP_FREE_BASIS query=$query depth=$depth rows=${initiallyFree.size} initial=$totalInitiallyFree" +
                " free=$totalCurrentlyFree initialStillFree=$totalStillFree laterBound=$laterBound" +
                " pivots=$pivots work=$work start=$start end=$end changes=$changes" +
                " refactors=${refactors.joinToString(";").ifEmpty { "-" }}",
        )
    }
}
