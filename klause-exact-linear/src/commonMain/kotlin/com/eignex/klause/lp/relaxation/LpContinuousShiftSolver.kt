package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpStatsSink
import com.eignex.klause.lp.certificationObserver
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.solveAndCertify
import com.eignex.klause.solver.search.ContinuousLocalSupport
import com.eignex.klause.solver.search.ContinuousShiftLpSolver
import com.eignex.klause.solver.search.ShiftLpResult
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.util.ExecutionControl

internal class LpContinuousShiftSolver(problem: Problem) : ContinuousShiftLpSolver {
    private val context = LpSolveContext.forProblem(problem)

    override fun maximizeShift(
        lower: DoubleArray,
        upper: DoubleArray,
        cost: DoubleArray,
        rowIndices: Array<IntArray>,
        rowWeights: Array<DoubleArray>,
        rowLower: DoubleArray,
        rowUpper: DoubleArray,
        cancellation: ExecutionControl,
    ): ShiftLpResult {
        val builder = LpBuilder()
        for (i in lower.indices) builder.addRealVar(lower[i], upper[i], cost[i])
        for (r in rowIndices.indices) {
            val lo = rowLower[r]
            val hi = rowUpper[r]
            when {
                lo == hi -> builder.addRealRow(rowIndices[r], rowWeights[r], Relation.EQ, lo)
                lo.isInfinite() -> builder.addRealRow(rowIndices[r], rowWeights[r], Relation.LE, hi)
                hi.isInfinite() -> builder.addRealRow(rowIndices[r], rowWeights[r], Relation.GE, lo)
                else -> builder.addRealRange(rowIndices[r], rowWeights[r], lo, hi)
            }
        }
        val sink = LpStatsSink(LpRoute.STANDALONE)
        // Under a tolerance the float optimum stands as it is; the walk checks the points it leads to.
        val accepts: (FloatLpResult) -> Boolean = { true }
        val certified = solveAndCertify(
            builder.build(Sense.MAXIMIZE),
            cancellation = cancellation,
            observer = sink.certificationObserver(LpRoute.STANDALONE),
            context = context,
            floatAccept = accepts.takeIf { context.numericalDeductions },
        )
        val stats = sink.snapshot()
        val workOps = stats.standaloneWorkOps.sum + stats.componentWorkOps.sum
        val primal = certified.floatOptimum?.primal
            ?: certified.exactPrimal?.let { exact -> DoubleArray(exact.size) { exact[it].toDouble() } }
        return ShiftLpResult(primal, workOps)
    }
}

@InternalKlauseApi
object LpContinuousLocalSupport : ContinuousLocalSupport {
    override fun createShiftSolver(problem: Problem): ContinuousShiftLpSolver =
        LpContinuousShiftSolver(problem)
}
