package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause

// One caller borrows matrix data for a prefix ending at the first proposed edit, stop or range end.
// The posting index is deliberately absent. Preparing a posting can compact it and belongs to the caller.
internal class MatrixReadBatch(private val matrix: PresolveMatrix) {
    private val head = matrix.newCursor()

    fun clauseLiterals(slot: Int): IntArray? = (matrix.factorOrNull(slot) as? Clause)?.literals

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
