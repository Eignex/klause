package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.numbers.BigFraction

internal enum class SmtCoordinateRepairDisposition {
    DECLINED,
    NO_COMMON_COORDINATE,
    NO_INTERVAL,
    ALREADY_SATISFIES,
    REPAIRABLE,
}

internal class SmtCoordinateRepairCensus(
    private val point: List<BigFraction>,
    private val sourceColumns: Int,
    private val stop: ExecutionControl,
) {
    private val arithmetic = MixedPointArithmetic(stop)
    private val activity = ArrayList<BoundActivity>()
    private var candidates: MutableSet<Int>? = null
    private var disposition: SmtCoordinateRepairDisposition? = null
    val canContinue get() = disposition == null
    var testedColumns = 0
        private set
    var violatedColumns = 0
        private set

    fun inspect(column: Int, term: Map<Int, BigFraction>?, bounds: ExactLpBounds, cached: BigFraction?) {
        if (disposition != null || (bounds.lower == null && bounds.upper == null)) return
        if (stop.pollStop() || bounds.lower?.let { !arithmetic.admitted(it.number.value) } == true ||
            bounds.upper?.let { !arithmetic.admitted(it.number.value) } == true
        ) {
            disposition = SmtCoordinateRepairDisposition.DECLINED
            return
        }
        val value = cached ?: if (term == null) point[column] else affineActivity(term)
        if (value == null || !arithmetic.admitted(value)) {
            disposition = SmtCoordinateRepairDisposition.DECLINED
            return
        }
        testedColumns++
        activity += BoundActivity(column, term, value, bounds)
        if (holds(value, bounds)) return
        violatedColumns++
        val support = (term?.keys ?: setOf(column)).filter { it < sourceColumns }
        val existing = candidates
        if (existing == null) candidates = support.toMutableSet() else existing.retainAll(support)
        if (candidates?.isEmpty() == true) disposition = SmtCoordinateRepairDisposition.NO_COMMON_COORDINATE
    }

    fun finish(): SmtCoordinateRepairDisposition {
        disposition?.let { return it }
        val columns = candidates ?: return SmtCoordinateRepairDisposition.ALREADY_SATISFIES
        var declined = false
        for (column in columns) {
            when (hasDisplacement(column)) {
                true -> return SmtCoordinateRepairDisposition.REPAIRABLE
                false -> Unit
                null -> declined = true
            }
        }
        return if (declined) SmtCoordinateRepairDisposition.DECLINED else SmtCoordinateRepairDisposition.NO_INTERVAL
    }

    private fun hasDisplacement(coordinate: Int): Boolean? {
        var lower: ExactLpSide? = null
        var upper: ExactLpSide? = null
        for (row in activity) {
            if (stop.pollStop()) return null
            val coefficient = row.coefficient(coordinate) ?: continue
            for ((side, isUpper) in listOf(row.bounds.lower to false, row.bounds.upper to true)) {
                if (side == null) continue
                val difference = arithmetic.subtractProduct(side.number.value, BigFraction.ONE, row.value) ?: return null
                val displacement = arithmetic.quotient(difference, coefficient) ?: return null
                val endpoint = ExactLpSide(ExactLpNumber.of(displacement), side.strict)
                if (isUpper == (coefficient.signum() > 0)) {
                    if (upper?.let { endpoint.strongerThan(it, true) } != false) upper = endpoint
                } else if (lower?.let { endpoint.strongerThan(it, false) } != false) {
                    lower = endpoint
                }
            }
            if (!ExactLpBounds(lower, upper).consistent) return false
        }
        return true
    }

    private fun affineActivity(term: Map<Int, BigFraction>): BigFraction? {
        var negative = BigFraction.ZERO
        for ((column, coefficient) in term) {
            negative = arithmetic.subtractProduct(negative, coefficient, point[column]) ?: return null
        }
        return negative.negated()
    }

    private fun holds(value: BigFraction, bounds: ExactLpBounds): Boolean =
        bounds.lower?.let { value > it.number.value || (value == it.number.value && !it.strict) } != false &&
            bounds.upper?.let { value < it.number.value || (value == it.number.value && !it.strict) } != false

    private data class BoundActivity(
        val column: Int,
        val term: Map<Int, BigFraction>?,
        val value: BigFraction,
        val bounds: ExactLpBounds,
    ) {
        fun coefficient(coordinate: Int): BigFraction? =
            if (term == null) BigFraction.ONE.takeIf { coordinate == column } else term[coordinate]
    }
}
