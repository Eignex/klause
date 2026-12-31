package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause

// A read phase borrows matrix data until every analysis joins. Posting maintenance and edits belong
// to the coordinator. The serial scan also validates the read boundary before each edit.
internal class MatrixReadBatch(private val matrix: PresolveMatrix, val workers: MatrixWorkers? = null) {
    // The coordinator has prepared this list. Even a zero-degree lookup must not trigger index cleanup.
    fun preparedSlots(variable: Int, meter: MatrixMeter): IntArray {
        val raw = matrix.occurrences.rawBoolSlotList(variable) ?: return IntArray(0)
        meter.charge(1L + raw.size)
        val slots = IntArray(raw.size)
        var used = 0
        for (i in 0 until raw.size) {
            val slot = raw[i]
            if (matrix.isLive(slot)) slots[used++] = slot
        }
        return if (used == slots.size) slots else slots.copyOf(used)
    }

    fun analyze(start: Int, end: Int, action: (Int, Int, Int, MatrixMeter) -> Unit): Boolean {
        beginRead()
        val completed = checkNotNull(workers).analyze(start, end, action)
        endRead()
        return completed
    }

    private val head = matrix.newCursor()

    fun clauseLiterals(slot: Int): IntArray? = (matrix.factorOrNull(slot) as? Clause)?.literals

    fun integerRow(slot: Int): MatrixRow.LongRow? = matrix.rowOrNull(slot) as? MatrixRow.LongRow

    fun boolDegree(variable: Int): Int = matrix.occurrences.boolDegree(variable)

    fun admitsIntegerSlack(coefficient: Long): Boolean =
        matrix.columns.coeffEquilibrationAdmitsIntegerSlack(coefficient)

    // Null settles a miss only if the analysis completed. Return the first unpaid or incomplete position.
    @Suppress("LongParameterList")
    inline fun <T : Any> scan(
        start: Int,
        end: Int,
        slotAt: (Int) -> Int,
        canStart: () -> Boolean,
        stopped: () -> Boolean,
        analyze: MatrixReadBatch.(Int) -> T?,
        commit: (Int, T) -> Unit,
    ): Int {
        var next = start
        beginRead()
        while (next < end && canStart()) {
            val slot = slotAt(next)
            val proposal = analyze(slot)
            if (stopped()) break
            if (proposal != null) {
                endRead()
                commit(slot, proposal)
                beginRead()
            }
            next++
        }
        endRead()
        return next
    }

    private fun beginRead() = matrix.syncCursor(head)

    private fun endRead() {
        check(matrix.changeLog.unchangedSince(head, bools = true, ints = true, reals = true)) {
            "Presolve analysis changed the matrix before commit"
        }
    }
}
