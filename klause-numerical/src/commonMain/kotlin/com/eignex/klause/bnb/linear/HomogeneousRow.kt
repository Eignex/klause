package com.eignex.klause.bnb.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.newLpSolver
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.util.ExecutionControl

// `sum coefficients[k] * d[columns[k]]` related to zero.
@InternalKlauseApi
class HomogeneousRow(val columns: IntArray, val coefficients: DoubleArray, val relation: Relation)

// The direction of steepest descent of `costs` in the unit box of a cone, or null when a floating-point LP finds none.
@Suppress("LongParameterList")
@InternalKlauseApi
fun coneDescent(
    costs: DoubleArray,
    falls: BooleanArray,
    rises: BooleanArray,
    rows: List<HomogeneousRow>,
    policy: SourceTolerance,
    lpTuning: LpTuning,
    stop: ExecutionControl,
): DoubleArray? {
    val builder = LpBuilder()
    for (column in costs.indices) {
        builder.addRealVar(
            lower = if (falls[column]) -1.0 else 0.0,
            upper = if (rises[column]) 1.0 else 0.0,
            cost = costs[column],
        )
    }
    for (row in rows) builder.addRealRow(row.columns, row.coefficients, row.relation, 0.0)
    val result = newLpSolver(
        builder.build(Sense.MINIMIZE),
        cancellation = stop,
        numericalDeductions = true,
        feasibilityTolerance = policy.simplexFeasibilityTolerance(),
        tuning = lpTuning.engine,
    ).use { solver ->
        val solved = solver.solve()
        stop.charge(solver.lastMetrics.workOps)
        solved
    } ?: return null
    return result.primal.takeIf { result.optimal && result.objective.isFinite() && result.objective < 0.0 }
}
