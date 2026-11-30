package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisSolver
import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.ExecutionControl
import com.eignex.koblas.SparseMatrix
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs

internal class LpRetainedDirectionalProbe(
    private val model: LpModel,
    private val scaling: LpScalingView,
    private val matrix: SparseMatrix,
    private val columnPointers: IntArray,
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
    private val downEntering = EnteringColumns()
    private val upEntering = EnteringColumns()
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
        decline = null
        declinedDown = null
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
        if (!reserve(factorWork + 2L * matrix.values.size + 3L * model.numVars)) return null
        row.unit(slot)
        factors.btran(row, expectedDensity = 1.0)
        if (token()) return null
        if (!collectEnteringColumns()) return null
        val downGain = gain(slot, -down, downEntering)
        if (downGain == null) {
            declinedDown = true
            return null
        }
        val upGain = gain(slot, up, upEntering)
        if (upGain == null) {
            declinedDown = false
            return null
        }
        return LpDirectionalGain(downGain, upGain)
    }

    private class EnteringColumns {
        val columns = IntArrayList()
        var ratio = Double.POSITIVE_INFINITY
            private set
        var strongest = -1
            private set
        private var magnitude = 0.0

        fun clear() {
            columns.clear()
            ratio = Double.POSITIVE_INFINITY
            strongest = -1
            magnitude = 0.0
        }

        fun offer(column: Int, price: Double, pivotMagnitude: Double) {
            if (!price.isFinite() || price > ratio) return
            if (price < ratio) {
                clear()
                ratio = price
            }
            columns.add(column)
            if (pivotMagnitude > magnitude) {
                strongest = column
                magnitude = pivotMagnitude
            }
        }
    }

    private fun collectEnteringColumns(): Boolean {
        downEntering.clear()
        upEntering.clear()
        for (j in status.indices) {
            if (j % 256 == 0 && token()) return false
            if (status[j] == VarStatus.BASIC || model.fixed(j)) continue
            val coefficient = row.dotColumn(matrix, j)
            val cost = reducedCost(j)
            if (!coefficient.isFinite() || !cost.isFinite()) {
                decline = LpRetainedProbeOutcome.ARITHMETIC
                return false
            }
            if (status[j] == VarStatus.FREE) {
                if (coefficient != 0.0 || abs(cost) > tolerance) {
                    decline = LpRetainedProbeOutcome.FREE_DIRECTION
                    return false
                }
                continue
            }
            val sign = if (status[j] == VarStatus.AT_UPPER) -1.0 else 1.0
            if ((status[j] != VarStatus.AT_LOWER && status[j] != VarStatus.AT_UPPER) || sign * cost < -tolerance) {
                decline = LpRetainedProbeOutcome.DUAL_FEASIBILITY
                return false
            }
            val effect = sign * coefficient
            if (effect == 0.0) continue
            val ratio = maxOf(0.0, sign * cost) / abs(effect)
            val entering = if (effect > 0.0) downEntering else upEntering
            entering.offer(j, ratio, abs(effect))
        }
        val missingDown = downEntering.strongest < 0
        val missingUp = upEntering.strongest < 0
        if (!missingDown && !missingUp) return true
        if (missingDown != missingUp) declinedDown = missingDown
        decline = LpRetainedProbeOutcome.MISSING_RATIO
        return false
    }

    private fun gain(slot: Int, change: Double, candidates: EnteringColumns): Double? {
        gainForColumn(slot, change, candidates.strongest, candidates.ratio)?.let { return it }
        if (decline == null) return null
        for (index in 0 until candidates.columns.size) {
            val entering = candidates.columns[index]
            if (entering == candidates.strongest) continue
            gainForColumn(slot, change, entering, candidates.ratio)?.let { return it }
            if (decline == null) return null
        }
        return null
    }

    private fun gainForColumn(slot: Int, change: Double, entering: Int, ratio: Double): Double? {
        decline = null
        val entries = (columnPointers[entering + 1] - columnPointers[entering]).toLong()
        if (!reserve(entries + 4L)) return null
        val coefficient = row.dotColumn(matrix, entering)
        val magnitude = abs(coefficient)
        if (magnitude <= tolerance) return declined(LpRetainedProbeOutcome.PIVOT)
        val range = scaling.boundRangeD(entering)
        // Any accepted forward pivot must agree with the transpose row within the solve tolerance.
        if (tolerance < 1.0 && abs(change) / range > maxOf(magnitude + tolerance, magnitude / (1.0 - tolerance))) {
            return declined(LpRetainedProbeOutcome.ENTERING_INTERVAL)
        }
        if (!reserve(factorWork + 3L * model.m + entries)) return null
        spike.scatterColumn(matrix, entering)
        factors.ftran(spike, expectedDensity = 1.0)
        val pivot = spike[slot]
        if (!pivot.isFinite() || abs(pivot) <= tolerance) return declined(LpRetainedProbeOutcome.PIVOT)
        if (abs(pivot - coefficient) > tolerance * maxOf(1.0, abs(pivot))) {
            return declined(LpRetainedProbeOutcome.PIVOT)
        }
        val movement = -change / pivot
        if (!movement.isFinite() || (movement < 0.0) != (status[entering] == VarStatus.AT_UPPER) ||
            abs(movement) > range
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
