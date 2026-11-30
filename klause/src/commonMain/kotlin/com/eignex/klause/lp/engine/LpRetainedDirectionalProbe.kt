package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.ExecutionControl
import com.eignex.koblas.SparseMatrix
import kotlin.math.abs

internal class LpRetainedDirectionalProbe(
    private val model: LpModel,
    private val scaling: LpScalingView,
    private val matrix: SparseMatrix,
    private val factors: BasisSolver,
    private val basic: IntArray,
    private val status: Array<VarStatus>,
    private val beta: DoubleArray,
    private val point: DoubleArray,
    private val objectiveScale: Double,
    private val tolerance: Double,
    private val token: ExecutionControl,
    private val reserve: (Long) -> Boolean,
    private val reducedCost: (Int) -> Double,
) {
    private val row = IndexedVector(model.m)
    private val spike = IndexedVector(model.m)
    private val factorWork = 2L * factors.nnz + 6L * model.m
    var decline: LpRetainedProbeOutcome? = null
        private set
    var declinedDown: Boolean? = null
        private set

    private fun declined(reason: LpRetainedProbeOutcome): Nothing? {
        decline = reason
        return null
    }

    fun gains(column: Int, split: Long): LpDirectionalGain? {
        if (column !in point.indices || split !in -EXACT_INTEGER_LIMIT until EXACT_INTEGER_LIMIT) {
            return declined(LpRetainedProbeOutcome.CANDIDATE)
        }
        if (!reserve(model.m.toLong())) return null
        val slot = basic.indexOf(column)
        val unit = scaling.sourceCoordinate(column, 1.0)
        val down = (point[column] - split.toDouble()) / unit
        val up = ((split + 1).toDouble() - point[column]) / unit
        if (slot < 0 || !down.isFinite() || !up.isFinite() || down <= tolerance || up <= tolerance) {
            return declined(LpRetainedProbeOutcome.CANDIDATE)
        }
        if (!reserve(factorWork + 2L * matrix.values.size + model.numVars)) return null
        row.unit(slot)
        factors.btran(row, expectedDensity = 1.0)
        if (token()) return null
        val ratios = limits() ?: return null
        val downGain = gain(slot, -down, ratios.down, ratios.downRatio)
        if (downGain == null) {
            declinedDown = true
            return null
        }
        val upGain = gain(slot, up, ratios.up, ratios.upRatio)
        if (upGain == null) {
            declinedDown = false
            return null
        }
        return LpDirectionalGain(downGain, upGain)
    }

    private class Ratios(
        var down: Int = -1,
        var downRatio: Double = Double.POSITIVE_INFINITY,
        var up: Int = -1,
        var upRatio: Double = Double.POSITIVE_INFINITY,
    )

    private fun limits(): Ratios? {
        val ratios = Ratios()
        for (j in status.indices) {
            if (j % 256 == 0 && token()) return null
            if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
            val coefficient = row.dotColumn(matrix, j)
            val cost = reducedCost(j)
            if (!coefficient.isFinite() || !cost.isFinite()) return declined(LpRetainedProbeOutcome.ARITHMETIC)
            if (status[j] == VarStatus.FREE) {
                if (coefficient != 0.0 || abs(cost) > tolerance) return declined(LpRetainedProbeOutcome.FREE_DIRECTION)
                continue
            }
            if (status[j] != VarStatus.AT_LOWER && status[j] != VarStatus.AT_UPPER) {
                return declined(LpRetainedProbeOutcome.DUAL_FEASIBILITY)
            }
            val sign = if (status[j] == VarStatus.AT_UPPER) -1.0 else 1.0
            if (sign * cost < -tolerance) return declined(LpRetainedProbeOutcome.DUAL_FEASIBILITY)
            val effect = sign * coefficient
            if (effect == 0.0) continue
            val ratio = maxOf(0.0, sign * cost) / abs(effect)
            if (effect > 0.0 && ratio < ratios.downRatio) {
                ratios.down = j
                ratios.downRatio = ratio
            } else if (effect < 0.0 && ratio < ratios.upRatio) {
                ratios.up = j
                ratios.upRatio = ratio
            }
        }
        if (ratios.down < 0 || ratios.up < 0) {
            if ((ratios.down < 0) != (ratios.up < 0)) declinedDown = ratios.down < 0
            return declined(LpRetainedProbeOutcome.MISSING_RATIO)
        }
        return ratios
    }

    private fun gain(slot: Int, change: Double, entering: Int, ratio: Double): Double? {
        if (!reserve(factorWork + 3L * model.m + matrix.values.size)) return null
        spike.scatterColumn(matrix, entering)
        factors.ftran(spike, expectedDensity = 1.0)
        val pivot = spike[slot]
        if (!pivot.isFinite() || abs(pivot) <= tolerance) return declined(LpRetainedProbeOutcome.PIVOT)
        val coefficient = row.dotColumn(matrix, entering)
        if (abs(pivot - coefficient) > tolerance * maxOf(1.0, abs(pivot))) {
            return declined(LpRetainedProbeOutcome.PIVOT)
        }
        val movement = -change / pivot
        if (!movement.isFinite() || (movement < 0.0) != (status[entering] == VarStatus.AT_UPPER) ||
            abs(movement) > scaling.boundRangeD(entering)
        ) return declined(LpRetainedProbeOutcome.ENTERING_INTERVAL)
        // The cheapest dual ratio prices the branch only if this single move reaches the new bound.
        for (i in basic.indices) {
            if (i % 256 == 0 && token()) return null
            val value = beta[i] - movement * spike[i]
            val variable = basic[i]
            if (!value.isFinite() ||
                (model.hasFiniteLower(variable) && value < scaling.lowerD(variable) - tolerance) ||
                (model.hasFiniteUpper(variable) && value > scaling.upperD(variable) + tolerance)
            ) return declined(LpRetainedProbeOutcome.BASIC_INTERVAL)
        }
        val achieved = -movement * pivot
        if (abs(achieved - change) > tolerance * maxOf(1.0, abs(change))) {
            return declined(LpRetainedProbeOutcome.PIVOT)
        }
        val price = ratio * abs(change) / objectiveScale
        if (!price.isFinite()) return declined(LpRetainedProbeOutcome.ARITHMETIC)
        return price.takeUnless { token() }
    }

    private companion object {
        const val EXACT_INTEGER_LIMIT = 1L shl 53
    }
}
