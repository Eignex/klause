package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.sourceLpPoint
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource.Monotonic

internal class InstalledCutProjectedRecession(
    private val coordinates: List<SourceCoordinate>,
    cancellation: ExecutionControl,
    private val observe: (String, Long) -> Unit,
) {
    private val funding = SourceLpFunding(64_000_000L, 96L * 1024 * 1024)
    private val budget = SourceLpBudget(maxOperations = 3, funding = funding)
    private val stop = cancellation or ExecutionControl { funding.paused }

    fun inspect(
        original: List<ExactRationalInequality>, target: ExactRationalInequality,
        restrictions: List<ExactRationalInequality> = emptyList(),
        installed: ExactRationalInequality? = null,
        objective: List<BigFraction> = emptyList(),
    ): Boolean {
        val started = Monotonic.markNow()
        funding.grant(Long.MAX_VALUE)
        try {
            fun checked(direction: List<BigFraction>): Boolean {
                if (stop() || coordinates.indices.any {
                        coordinates[it].kind != SourceCoordinate.Kind.Real && !direction[it].isZero
                    }) return false
                for (row in original) {
                    val slope = derivative(row, direction) ?: return false
                    if (slope > BigFraction.ZERO) return false
                }
                val slope = derivative(target, direction) ?: return false
                return slope < BigFraction.ZERO && !stop()
            }
            val direction = unitDirection(original, target)?.takeIf(::checked)
                ?: coupledDirection(original, target)?.takeIf(::checked)
                ?: (if (restrictions.isNotEmpty() && !stop()) {
                    InstalledCutNativeRay(coordinates, stop, observe).recover(original + restrictions, target, ::checked)
                } else null)
                ?: return false
            val slope = derivative(target, direction) ?: return false
            observe("ProjectedRecessionChecked", 1)
            val values = direction.withIndex().filter { !it.value.isZero }.joinToString(",") {
                "Real/${coordinates[it.index].id}:${it.value}"
            }
            println("FINITE_CUT_PROJECT_RECESSION targetSlope=$slope direction=$values")
            if (installed != null && objective.size == direction.size) {
                val cutSlope = derivative(installed, direction)
                if (cutSlope != null && !stop()) {
                    val objectiveSlope = direction.indices.fold(BigFraction.ZERO) { total, i ->
                        total + direction[i] * objective[i]
                    }
                    if (cutSlope < BigFraction.ZERO) observe("DirectCutRecessionChecked", 1)
                    if (objectiveSlope > BigFraction.ZERO) observe("DirectionRaisesMinObjective", 1)
                    println("FINITE_CUT_PROJECT_DIRECT cutSlope=$cutSlope minObjectiveSlope=$objectiveSlope")
                }
            }
            return true
        } finally {
            observe("ProjectedRecessionWork", funding.spent)
            observe("ProjectedRecessionAllocation", funding.allocated)
            observe("ProjectedRecessionNanos", started.elapsedNow().inWholeNanoseconds)
            if (stop()) observe("ProjectedRecessionStopped", 1)
        }
    }

    private fun unitDirection(
        original: List<ExactRationalInequality>, target: ExactRationalInequality,
    ): List<BigFraction>? {
        val hasPositive = BooleanArray(coordinates.size)
        val hasNegative = BooleanArray(coordinates.size)
        for (row in original) {
            budget.observe(preparation = 1L + row.columns.size)
            if (stop()) return null
            for ((offset, column) in row.columns.withIndex()) {
                val sign = row.coefficients[offset].signum()
                if (sign > 0) hasPositive[column] = true
                if (sign < 0) hasNegative[column] = true
            }
        }
        for ((offset, column) in target.columns.withIndex()) {
            if (stop()) return null
            if (coordinates[column].kind != SourceCoordinate.Kind.Real) continue
            val sign = target.coefficients[offset].signum()
            val unit = when {
                sign < 0 && !hasPositive[column] -> BigFraction.ONE
                sign > 0 && !hasNegative[column] -> BigFraction.MINUS_ONE
                else -> continue
            }
            observe("ProjectedRecessionUnit", 1)
            return List(coordinates.size) { if (it == column) unit else BigFraction.ZERO }
        }
        return null
    }

    private fun coupledDirection(
        original: List<ExactRationalInequality>, target: ExactRationalInequality,
    ): List<BigFraction>? {
        if (stop()) return null
        val reals = coordinates.indices.filter { coordinates[it].kind == SourceCoordinate.Kind.Real }
        val index = IntArray(coordinates.size) { -1 }
        reals.forEachIndexed { position, column -> index[column] = position }
        val system = ArrayList<ExactRationalInequality>()
        for ((rowId, row) in (original + target).withIndex()) {
            val work = 1L + row.columns.size
            budget.observe(preparation = work)
            funding.charge(0L, 64L + 32L * work)
            if (stop()) return null
            val kept = row.columns.indices.filter { index[row.columns[it]] >= 0 }
            if (rowId == original.size && kept.isEmpty()) return null
            if (kept.isNotEmpty()) system += ExactRationalInequality(
                kept.map { index[row.columns[it]] }.toIntArray(), kept.map { row.coefficients[it] },
                if (rowId == original.size) BigFraction.MINUS_ONE else BigFraction.ZERO,
            )
        }
        observe("ProjectedRecessionHomogeneous", 1)
        val direction = sourceLpPoint(system, reals.size, budget, stop) ?: return null
        return index.map { if (it >= 0) direction[it] else BigFraction.ZERO }
    }

    private fun derivative(row: ExactRationalInequality, direction: List<BigFraction>): BigFraction? {
        budget.observe(refinement = 1L + row.columns.size)
        var slope = BigFraction.ZERO
        for ((offset, column) in row.columns.withIndex()) {
            if (stop()) return null
            if (!direction[column].isZero) slope += row.coefficients[offset] * direction[column]
        }
        return slope
    }
}
