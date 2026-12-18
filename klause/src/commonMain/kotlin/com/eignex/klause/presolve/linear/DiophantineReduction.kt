package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.MatrixRowSweep
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.RowSweepOptions
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl

// Standalone Diophantine modular tightening entry points delegating to PresolveMatrix.
internal object DiophantineReduction {

    fun reduceSource(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): SourceDelta {
        if (cancellation()) return SourceDelta()
        val matrix = PresolveMatrixCodec.load(problem, control = cancellation, foldSingleVar = false)
            ?: return SourceDelta()
        val options = RowSweepOptions(
            foldFixed = false,
            tightenActivity = false,
            strengthenCoefficients = false,
            reduceDiophantine = true,
            carveSmallDomains = false,
        )
        val result = MatrixRowSweep.sweep(matrix, matrix.newCursor(), options, cancellation)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return PresolveMatrixCodec.extractSourceDelta(problem, matrix)
    }

    fun reduce(problem: BakedProblem, cancellation: ExecutionControl = ExecutionControl.Never): PassDelta {
        if (cancellation()) return PassDelta()
        val matrix = PresolveMatrixCodec.loadFinite(problem, control = cancellation, foldSingleVar = false)
            ?: return PassDelta()
        val options = RowSweepOptions(
            foldFixed = false,
            tightenActivity = false,
            strengthenCoefficients = false,
            reduceDiophantine = true,
            carveSmallDomains = true,
        )
        val result = MatrixRowSweep.sweep(matrix, matrix.newCursor(), options, cancellation)
        if (result.infeasible) return PassDelta(infeasible = true)
        if (!result.changed) return PassDelta()
        return PresolveMatrixCodec.extractFiniteDelta(problem, matrix)
    }
}
