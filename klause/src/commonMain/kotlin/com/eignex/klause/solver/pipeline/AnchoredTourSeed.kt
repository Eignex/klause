package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.CpSatisfactionTraversal
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.backtrack.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.tour.AnchoredTour
import com.eignex.klause.localsearch.tour.AnchoredTourSearch
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Publication
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LocalSearchStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.workScheduled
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
        !mapping.guarantees.reconstructability || localSearchObjective != null || toleranceCheck != null ||
        sourceInvocation?.source?.witnessValidators?.isNotEmpty() == true
    ) return null
    val start = TimeSource.Monotonic.markNow()
    val budget = TourSeedWork(cancellation, nodeBudget)
    val stop = budget.stop
    val retained = mapping.retainedCoordinates(stop) ?: return null
    val domains = Array(view.source.numIntVars) { id ->
        val target = retained.int(id)
        if (target >= 0) problem.rootIntDomainsInPlace[target] else view.source.finiteIntDomain(id)
    }
    stop.charge(domains.size.toLong())
    val search = AnchoredTourSearch(view.tour, domains, Assumptions.None)
    val verifier = FinitePointCheck(view.source)
    val solver = BacktrackSolver(problem, lpSolveContext)
    val projection = PropagationProblem(problem)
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
        val result = completeWorkingTour(solver, projection, workingPins, seed, budget)
        stats = stats.mergedWith(result.stats)
        if (result !is SolveResult.Sat || stop()) return@improve false
        val point = result.assignment
        val source = mapping.reconstructFrom(problem, point)
        val value = workingObjective.evaluateExact(point)
        if (mapping.objectiveAdjustment.sourceValue(value) != view.objective.evaluateExact(source)) return@improve false
        val checked = budget.native { watch ->
            verifier.check(Candidate(source, value), stop, pins, onPropagationWork = watch)
        }
        if (checked !is Verification.Accepted || cancellation()) {
            return@improve false
        }
        if (incumbents.exchange.offer(point, value) !is Publication.Installed) return@improve false
        publications++
        callbacks.onImprovement(FiniteImprovement(point, "ls/anchored-tour", start.elapsedNow().inWholeMilliseconds,
            value.toDouble()))
        true
    }
    val elapsed = start.elapsedNow()
    return AnchoredTourSeed(
        incumbents,
        stats.mergedWith(
            SolveStats(ls = LocalSearchStats(phaseNanos = mapOf("anchoredTour" to elapsed.inWholeNanoseconds))),
        ),
        elapsed,
        publications,
    )
}

internal fun completeWorkingTour(
    solver: BacktrackSolver,
    projection: PropagationProblem,
    pins: Assumptions,
    seed: Long,
    budget: TourSeedWork,
): SolveResult {
    val stats = SolveStatsSink(backend = "backtrack").also { it.start() }
    val problem = solver.problem
    // The fixed source tour can leave a native coordinate for each lowered definition to fill.
    val decisions = problem.numIntVars.toLong() + problem.numBoolVars
    val params = BacktrackParams(randomSeed = seed, maxDecisions = decisions,
        assumptions = pins, cancellation = budget.stop, propagationCancelFloor = 0, lpConfig = LpConfig.OFF)
    return budget.native(decisions = { stats.search.nodeCount }) { watch ->
        CpSatisfactionTraversal(problem, params, stats, solver.lpSolveContext, projection = projection,
            singleModel = true, onPropagationWork = watch).use { traversal ->
            solver.verdictOf(checkNotNull(traversal.next()), pins, stats)
        }
    }
}

internal class TourSeedWork(containing: ExecutionControl, nodeBudget: NodeBudget?) {
    private val allowance = nodeBudget?.movesLeft()?.div(4)?.coerceAtMost(TOUR_SEED_WORK) ?: TOUR_SEED_WORK
    private var completed = 0L
    private var decisions: (() -> Long)? = null
    private var propagation: (() -> Long)? = null
    private var propagationRemainder = 0L
    private val meter = WorkMeter { units ->
        completed += minOf(units, Long.MAX_VALUE - completed)
        containing.charge(units)
        nodeBudget?.spendMoves(units)
    }
    private val containingStop = if (containing.workScheduled()) containing else containing.shorten(0.1)
    val stop = (containingStop or ExecutionControl {
        val remaining = (allowance - completed).coerceAtLeast(0L) - (decisions?.invoke() ?: 0L)
        propagationUnits(propagation?.invoke() ?: 0L) >= remaining || nodeBudget?.exhausted() == true
    }).withAccounting(ExecutionControl(accounting = meter))

    fun <T> native(decisions: (() -> Long)? = null, run: (watch: (() -> Long) -> Unit) -> T): T {
        this.decisions = decisions
        return try {
            run { propagation = it }
        } finally {
            val visits = propagation?.invoke() ?: 0L
            propagation = null
            this.decisions = null
            stop.charge(propagationUnits(visits) + (decisions?.invoke() ?: 0L))
            propagationRemainder =
                (propagationRemainder + visits % PROPAGATION_WORK_PER_NODE) % PROPAGATION_WORK_PER_NODE
        }
    }

    private fun propagationUnits(visits: Long): Long = visits / PROPAGATION_WORK_PER_NODE +
        (propagationRemainder + visits % PROPAGATION_WORK_PER_NODE) / PROPAGATION_WORK_PER_NODE
}

private const val TOUR_SEED_WORK = 500_000L
