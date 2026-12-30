package com.eignex.klause.presolve

// Where an interrupted pass continues in its next slice, and how much of the matrix it had seen when it stopped.
// Retained across rounds on one PresolveMatrix.
internal open class PassResume {
    private val stop = MatrixChangeCursor()

    var nextIndex: Int = 0
        private set

    fun unchangedSinceStop(
        matrix: PresolveMatrix,
        bools: Boolean = false,
        ints: Boolean = false,
        reals: Boolean = false,
    ): Boolean = matrix.changeLog.unchangedSince(stop, bools, ints, reals)

    fun recordStop(matrix: PresolveMatrix, next: Int, limit: Int) {
        nextIndex = next.coerceIn(0, limit)
        matrix.syncCursor(stop)
    }

    open fun clear() {
        nextIndex = 0
        stop.reset()
    }
}

// The resume point of a pass that visits an ordered candidate list. The list is retained with the point, and an
// unchanged matrix continues it, while a changed one needs a new list.
internal open class SweepResume : PassResume() {
    private var pendingOrder: IntArray? = null
    private var wrapAfter = false

    open val hasPending: Boolean get() = pendingOrder != null

    inline fun begin(
        matrix: PresolveMatrix,
        bools: Boolean = false,
        ints: Boolean = false,
        buildOrder: () -> IntArray,
    ): CandidateSweep = retained(matrix, bools, ints) ?: CandidateSweep(buildOrder(), start = 0, wrap = false)

    private fun retained(matrix: PresolveMatrix, bools: Boolean, ints: Boolean): CandidateSweep? {
        val order = pendingOrder ?: return null
        return if (unchangedSinceStop(matrix, bools, ints)) CandidateSweep(order, nextIndex, wrapAfter) else null
    }

    // Ends a slice. Only a completed sweep has seen the whole matrix, so an interrupted one leaves `cursor` alone.
    fun end(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        sweep: CandidateSweep,
        completed: Boolean,
    ): MatrixPassResult {
        if (completed) {
            clear()
            matrix.syncCursor(cursor)
        } else {
            recordStop(matrix, sweep.resumeAt, sweep.order.size)
            pendingOrder = sweep.order
            wrapAfter = sweep.wrap || sweep.changed
        }
        return MatrixPassResult(changed = sweep.changed, infeasible = matrix.infeasible, interrupted = !completed)
    }

    override fun clear() {
        super.clear()
        pendingOrder = null
        wrapAfter = false
    }
}

// One slice of a pass over `order`. It runs from `start` to the end, and then over the candidates before `start` when
// an edit may have enabled one of them.
internal class CandidateSweep(val order: IntArray, private val start: Int, wrap: Boolean) {
    var wrap = wrap
        private set
    var changed = false
        private set
    var resumeAt = start
        private set

    fun markChanged() {
        changed = true
        if (start > 0) wrap = true
    }

    // Returns false once `visit` declines a candidate, which the next slice starts from.
    inline fun visitAll(visit: (Int) -> Boolean): Boolean {
        return visitRanges { first, end ->
            var next = first
            while (next < end && visit(order[next])) next++
            next
        }
    }

    inline fun visitRanges(visit: (Int, Int) -> Int): Boolean {
        var position = start
        var end = order.size
        var wrapped = false
        while (true) {
            if (position < end) {
                val next = visit(position, end)
                if (next < end) {
                    resumeAt = next
                    return false
                }
            }
            if (wrapped || !wrap) return true
            wrapped = true
            wrap = false
            position = 0
            end = start
        }
    }
}
