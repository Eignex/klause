package com.eignex.klause.solver.presolve

import com.eignex.klause.lp.lattice.SparseIntRow
import com.eignex.klause.lp.lattice.bareissEchelon
import com.eignex.klause.presolve.linear.ExactEchelonOutcome
import com.eignex.klause.presolve.linear.ExactEqualityEchelon
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigInt

internal object BareissExactEqualityEchelon : ExactEqualityEchelon {
    override fun eliminate(
        indices: List<IntArray>,
        values: List<Array<BigInt>>,
        cols: Int,
        rhs: Array<BigInt>,
        cancellation: ExecutionControl,
    ): ExactEchelonOutcome {
        val rows = List(indices.size) { i -> SparseIntRow(indices[i], values[i]) }
        val echelon = bareissEchelon(rows, cols, rhs, cancellation)
        return ExactEchelonOutcome(echelon.inconsistent, echelon.dependentRows)
    }
}
