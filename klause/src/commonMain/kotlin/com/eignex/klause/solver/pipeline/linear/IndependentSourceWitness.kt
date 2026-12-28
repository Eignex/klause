package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourceCoordinateWitness
import com.eignex.klause.solver.open.SourceRealCoordinate
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.exactRational
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.open.symbolicRealValue
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt
import kotlin.coroutines.cancellation.CancellationException

internal fun solveIndependentFinite(
    projections: PreparedFactorProjections,
    params: TheoryParams,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): OpenTheoryExecution {
    val stop = params.cancellation.includingStop(params.timeout)
    return OpenTheoryExecution.Satisfy(solveFiniteBlock(projections, BacktrackParams(
        maxDecisions = params.maxDecisions,
        maxInstructions = params.maxInstructions,
        nodeBudget = params.nodeBudget,
        randomSeed = params.randomSeed,
        cancellation = stop,
    ), tuning) { params.preparationStopReason(stop) })
}

internal fun solveFiniteBlock(
    projections: PreparedFactorProjections,
    params: BacktrackParams,
    tuning: EngineTuning,
    stopReason: () -> TerminationReason,
): OpenTheoryResult {
    val stop = params.cancellation
    try {
        if (!stop()) {
            val solveContext = LpSolveContext.forProblem(
                projections.problem,
                projections.problem.semantics.relaxesFeasibility,
                tuning = tuning.lp.engine,
            )
            return BacktrackSolver(
                projections.problem.bake(projections, stop), solveContext, tuning = tuning.backtrack,
                lpTuning = tuning.lp,
            ).solve(params).openResult()
        }
    } catch (_: CancellationException) {
        // Reported below as a stop before a verdict.
    }
    return OpenTheoryResult.Unknown(stopReason(), SolveStats.EMPTY)
}

internal fun joinIndependentWitnesses(
    source: Problem,
    points: List<Pair<IndependentSourceProjection, OpenTheoryAssignment>>,
    stop: ExecutionControl,
): OpenTheoryAssignment? {
    require(points.all { it.first.source === source })
    ScanMeter(stop).use { scan ->
        if (!scan.visit(source.numBoolVars.toLong() + source.numIntVars + source.numRealVars)) return null
        val bools = BooleanArray(source.numBoolVars)
        val ints = Array(source.numIntVars) { id ->
            if (!scan.visit(1)) return null
            val value = defaultIntValue(source, id) ?: return null
            bigIntOf(value)
        }
        val reals = MutableList<SourceRealCoordinate>(source.numRealVars) { id ->
            if (!scan.visit(1)) return null
            val lower = source.realLower[id]
            val upper = source.realUpper[id]
            if (lower.isNaN() || upper.isNaN() || lower > upper ||
                lower == Double.POSITIVE_INFINITY || upper == Double.NEGATIVE_INFINITY) return null
            SourceRealCoordinate.Rational(
                BigFraction.ofDouble(lower) ?: BigFraction.ofDouble(upper) ?: BigFraction.ZERO,
            )
        }
        val coveredFactors = BooleanArray(source.numFactors)
        val coveredBools = BooleanArray(source.numBoolVars)
        val coveredInts = BooleanArray(source.numIntVars)
        val coveredReals = BooleanArray(source.numRealVars)
        for ((projection, assignment) in points) {
            for (index in projection.factors) {
                if (!scan.visit(1) || coveredFactors[index]) return null
                coveredFactors[index] = true
            }
            for ((local, id) in projection.bools.withIndex()) {
                if (!scan.visit(1) || coveredBools[id]) return null
                coveredBools[id] = true
                bools[id] = assignment.boolValue(local)
            }
            for ((local, id) in projection.ints.withIndex()) {
                if (!scan.visit(1) || coveredInts[id]) return null
                coveredInts[id] = true
                ints[id] = parseBigInt(assignment.intValue(local))
            }
            for ((local, id) in projection.reals.withIndex()) {
                if (!scan.visit(1) || coveredReals[id]) return null
                coveredReals[id] = true
                reals[id] = assignment.symbolicRealValue(local)?.let { SourceRealCoordinate.Expression(it) }
                    ?: assignment.algebraicRealValue(local)?.let { SourceRealCoordinate.Algebraic(it) }
                    ?: SourceRealCoordinate.Rational(exactRational(assignment.realValue(local)))
            }
        }
        if (!coveredFactors.all { it } || !scan.check()) return null
        return SourceCoordinateWitness(bools, ints, reals)
    }
}

private fun defaultIntValue(source: Problem, id: Int): Long? {
    val bounds = source.intBounds
    val hasLower = bounds.hasLower(id)
    val hasUpper = bounds.hasUpper(id)
    if (hasLower && hasUpper && bounds.lower(id) > bounds.upper(id)) return null
    val declared = source.intDomainOrNull(id)
    if (declared != null) {
        val candidate = if (hasLower) declared.ceilingOrNull(bounds.lower(id)) else declared.min
        if (candidate == null || (hasUpper && candidate > bounds.upper(id))) return null
        return candidate
    }
    return when {
        hasLower -> bounds.lower(id)
        hasUpper -> bounds.upper(id)
        else -> 0L
    }
}
