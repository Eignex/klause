package com.eignex.klause.lp.engine

internal class NumericalSeatCensus {
    private var headings: IntArray? = null
    private var boxed = false

    fun retain(current: IntArray, artificial: Boolean) {
        headings = current.copyOf()
        boxed = artificial
    }

    fun inspect(
        model: LpModel,
        numerical: LpScalingView,
        cache: SimplexBasicValues,
        currentHeadings: IntArray,
        status: Array<VarStatus>,
        kept: Boolean,
        artificial: Boolean,
    ): Inspection {
        val previous = cache.model
        val oldNumerical = cache.numerical
        val oldStatus = cache.status
        val before = previous?.exactState
        val after = model.exactState
        val bounds = after?.takeIf { previous != null }?.projectedScalarChanges(requireNotNull(previous), model)
        val boundColumns = BooleanArray(model.numVars)
        val repairColumns = BooleanArray(model.numVars)
        bounds?.bounds?.forEach { column ->
            boundColumns[column] = true
            repairColumns[column] = true
        }
        bounds?.costs?.forEach { repairColumns[it] = true }
        val proof = when {
            !kept -> "notKept"
            before == null || after == null || oldNumerical == null || oldStatus == null -> "noCache"
            cache.primalOnly -> "primalOnly"
            artificial || boxed -> "boxed"
            before.popRevision != after.popRevision -> "pop"
            before.baseModel !== after.baseModel -> "base"
            !headings.contentEquals(currentHeadings) -> "headings"
            numerical.columnExponents !== oldNumerical.columnExponents ||
                numerical.rowExponents !== oldNumerical.rowExponents -> "scale"
            bounds == null -> "delta"
            status.indices.any { !repairColumns[it] && status[it] != oldStatus[it] } -> "seats"
            else -> "eligible"
        }
        var changedSeats = 0
        var changedOutside = 0
        if (oldNumerical != null && oldStatus != null && status.size == oldStatus.size) {
            for (column in status.indices) {
                if (status[column] == VarStatus.BASIC) continue
                val oldSeat = seat(oldNumerical, oldStatus[column], column)
                val newSeat = seat(numerical, status[column], column)
                if (oldSeat == newSeat) continue
                changedSeats++
                if (!repairColumns[column]) changedOutside++
            }
        }
        return Inspection(
            proof, before?.depth ?: -1, after?.depth ?: -1, bounds?.bounds?.size ?: -1,
            bounds?.costs?.size ?: -1, status.copyOf(), boundColumns, repairColumns, changedSeats, changedOutside,
        )
    }

    private fun seat(numerical: LpScalingView, status: VarStatus, column: Int): Double = when (status) {
        VarStatus.AT_UPPER -> numerical.upperD(column)
        VarStatus.AT_LOWER, VarStatus.FIXED -> numerical.lowerD(column)
        VarStatus.FREE, VarStatus.BASIC -> 0.0
    }

    class Inspection(
        private val proof: String,
        private val beforeDepth: Int,
        private val depth: Int,
        private val bounds: Int,
        private val costs: Int,
        private val status: Array<VarStatus>,
        private val boundColumns: BooleanArray,
        private val repairColumns: BooleanArray,
        private val changedSeats: Int,
        private val changedOutside: Int,
    ) {
        fun repair(current: Array<VarStatus>, nanos: Long) {
            var changed = 0
            var outside = 0
            for (column in status.indices) {
                if (status[column] == current[column]) continue
                changed++
                if (!repairColumns[column]) outside++
            }
            println(
                "LP_ADJACENT_SEATS stage=repair proof=$proof priorDepth=$beforeDepth depth=$depth" +
                    " bounds=$bounds costs=$costs columns=${status.size} touched=${repairColumns.count { it }}" +
                    " changed=$changed outside=$outside ns=$nanos",
            )
        }

        fun restore(restored: Boolean, nanos: Long) {
            println(
                "LP_ADJACENT_SEATS stage=restore proof=$proof priorDepth=$beforeDepth depth=$depth" +
                    " bounds=$bounds costs=$costs columns=${status.size} touched=${repairColumns.count { it }}" +
                    " boundTouched=${boundColumns.count { it }} restored=$restored" +
                    " changed=$changedSeats outside=$changedOutside ns=$nanos",
            )
        }
    }
}
