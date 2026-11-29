package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.tour.AnchoredTour
import com.eignex.klause.localsearch.tour.AnchoredTourSearch
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Publication
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LocalSearchStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration
import kotlin.time.TimeSource

internal class PreparedAnchoredTour(val source: Problem, val objective: LinearObjective, val tour: AnchoredTour)

internal class AnchoredTourSeed(
    val incumbents: PortfolioIncumbents<BigFraction>,
    val stats: SolveStats,
    val elapsed: Duration,
    val publications: Long,
)

internal fun FiniteExecutionRequest.seedAnchoredTour(callbacks: FiniteExecutionCallbacks): AnchoredTourSeed? {
    val view = anchoredTour ?: return null
    val mapping = sourceMapping ?: return null
    val workingObjective = objective ?: return null
    if (mapping.source !== view.source || mapping.target !== problem || !mapping.guarantees.objective ||
        !mapping.guarantees.reconstructability || localSearchObjective != null || toleranceCheck != null
    ) return null
    val start = TimeSource.Monotonic.markNow()
    val allowance = nodeBudget?.movesLeft()?.div(4)?.coerceAtMost(TOUR_SEED_WORK) ?: TOUR_SEED_WORK
    var work = 0L
    val meter = WorkMeter { units ->
        work += minOf(units, Long.MAX_VALUE - work)
        cancellation.charge(units)
        nodeBudget?.spendMoves(units)
    }
    val stop = (cancellation.shorten(0.1) or ExecutionControl { work >= allowance || nodeBudget?.exhausted() == true })
        .withAccounting(ExecutionControl(accounting = meter))
    val retained = mapping.retainedCoordinates(stop) ?: return null
    val domains = Array(view.source.numIntVars) { id ->
        val target = retained.int(id)
        if (target >= 0) problem.rootIntDomainsInPlace[target] else view.source.finiteIntDomain(id)
    }
    stop.charge(domains.size.toLong())
    val search = AnchoredTourSearch(view.tour, domains, Assumptions.None)
    val verifier = FinitePointCheck(view.source)
    val solver = BacktrackSolver(problem, lpSolveContext)
    val incumbents = PortfolioIncumbents.exact(workingObjective)
    val seed = randomSeed ?: 0L
    var stats = SolveStats.EMPTY
    var publications = 0L
    search.improve(seed, stop) { pins ->
        var workingPins = Assumptions.None
        pins.forEachInt { id, value ->
            val target = retained.int(id)
            if (target >= 0) workingPins = workingPins.withInt(target, value)
        }
        stop.charge(pins.numInts.toLong() + problem.numFactors + problem.numIntVars + problem.numBoolVars)
        if (stop()) return@improve false
        val result = solver.solve(BacktrackParams(randomSeed = seed, maxDecisions = COMPLETION_DECISIONS,
            assumptions = workingPins, cancellation = stop, lpConfig = LpConfig.OFF))
        stats = stats.mergedWith(result.stats)
        stop.charge(result.stats.search.nodes.sum.toLong())
        if (result !is SolveResult.Sat || stop()) return@improve false
        val point = result.assignment
        val source = mapping.reconstructFrom(problem, point)
        val value = workingObjective.evaluateExact(point)
        if (mapping.objectiveAdjustment.sourceValue(value) != view.objective.evaluateExact(source)) return@improve false
        if (verifier.check(Candidate(source, value), stop, pins, stop::charge) !is Verification.Accepted || stop()) {
            return@improve false
        }
        if (incumbents.exchange.offer(point, value) !is Publication.Installed) return@improve false
        publications++
        callbacks.onImprovement(FiniteImprovement(point, "ls/anchored-tour", start.elapsedNow().inWholeMilliseconds,
            value.toDouble()))
        true
    }
    val elapsed = start.elapsedNow()
    return AnchoredTourSeed(incumbents,
        stats.mergedWith(SolveStats(ls = LocalSearchStats(phaseNanos = mapOf("anchoredTour" to elapsed.inWholeNanoseconds)))),
        elapsed, publications)
}

private const val TOUR_SEED_WORK = 500_000L
private const val COMPLETION_DECISIONS = 64L
