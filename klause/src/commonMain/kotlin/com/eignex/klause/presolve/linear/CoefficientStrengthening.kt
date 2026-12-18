package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.MatrixRowSweep
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.PresolveShared
import com.eignex.klause.presolve.RowSweepOptions
import com.eignex.klause.presolve.presolveBudget
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.equalityIsIndivisible

private const val STRENGTHEN_WORK_WEIGHT = 10L
private const val STRENGTHEN_CANCEL_POLL_MASK = 0x3F

internal object CoefficientStrengthening {

    fun hasIndivisibleEquality(problem: Problem, cancellation: ExecutionControl): Boolean {
        val factors = problem.factors
        val admission = cancellation.admission
        for (index in factors.indices) {
            if ((index and STRENGTHEN_CANCEL_POLL_MASK) == 0 && cancellation()) return false
            val factor = factors[index]
            val hasRows = factor !is Clause && factor.linearForm != null
            val rowWork = if (hasRows) factor.structuralKeyWeight else 0
            val work = STRENGTHEN_WORK_WEIGHT * (1L + rowWork)
            val available = admission?.quotaAvailable
            if (available != null && work >= available) {
                cancellation.presolveBudget()?.activeInvocation?.interrupted = true
                return false
            }
            cancellation.charge(work)
            if (hasRows && indivisibleEquality(factor)) return true
        }
        return false
    }

    private fun indivisibleEquality(factor: Factor): Boolean {
        for (row in factor.impliedLinearRows) {
            if (!row.isLongUnconditional || row.relation != LinearOp.EQ) continue
            if ((0 until row.size).any { Term.isReal(row.ref(it)) }) continue
            val constants = row.constants as? IntegerConstants ?: continue
            val g = PresolveShared.gcdOf(constants.coefficients)
            if (equalityIsIndivisible(constants.bound, g)) return true
        }
        return false
    }

    // Standalone entry point delegating GCD + bounded-integer coefficient strengthening to PresolveMatrix.
    fun strengthenCoefficients(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        ranges: ColumnRanges? = null,
    ): PassDelta {
        if (cancellation()) return PassDelta()
        val matrix = if (problem is BakedProblem) {
            PresolveMatrixCodec.loadFinite(problem, control = cancellation, foldSingleVar = false)
        } else {
            PresolveMatrixCodec.load(problem, control = cancellation, foldSingleVar = false)
        } ?: return PassDelta()
        if (ranges != null && problem !is BakedProblem) {
            for (v in 0 until matrix.numIntVars) {
                if (ranges.hasLower(v)) matrix.columns.tightenIntLower(v, ranges.min(v))
                if (ranges.hasUpper(v)) matrix.columns.tightenIntUpper(v, ranges.max(v))
            }
        }
        val options = RowSweepOptions(
            foldFixed = false,
            tightenActivity = false,
            strengthenCoefficients = true,
            reduceDiophantine = false,
            carveSmallDomains = false,
        )
        val result = MatrixRowSweep.sweep(matrix, matrix.newCursor(), options, cancellation)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return if (problem is BakedProblem) {
            PresolveMatrixCodec.extractFiniteDelta(problem, matrix)
        } else {
            val src = PresolveMatrixCodec.extractSourceDelta(problem, matrix)
            PassDelta(droppedIndices = src.droppedIndices, addedFactors = src.addedFactors)
        }
    }
}
