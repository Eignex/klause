package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.ControlledOrdinaryCutoff
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.PoolClauseExchange
import com.eignex.klause.portfolio.SharedClausePool
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.time.Duration.Companion.seconds

internal fun controlledFiniteCutReplay(
    model: BakedProblem, objective: LinearObjective, source: SourceProofContext, evidence: SourceEvidence,
    operand: Double, seed: Long, mode: String, numericalLp: Boolean,
    project: (ExecutionControl) -> List<SourceEvidence>,
) {
    val bound = ((evidence.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
    val condition = evidence.scope.condition
    require(bound != null && source.scope.copy(condition = condition) == evidence.scope &&
        source.scope.objective?.sense == ObjectiveSense.MINIMIZE && source.semantics == model.semantics)
    require(condition.bools.isEmpty() && condition.integerRows.isEmpty())
    var pins = Assumptions.None
    for ((upper, endpoints) in listOf(false to condition.lower, true to condition.upper)) {
        for ((coordinate, value) in endpoints) {
            require(coordinate.kind == SourceCoordinate.Kind.Integer && coordinate.id in 0 until model.numIntVars &&
                value.den == BIG_ONE && value.num.fitsLong())
            val endpoint = value.num.toLongExact()
            pins = if (upper) pins.withTightenedMax(coordinate.id, endpoint)
            else pins.withTightenedMin(coordinate.id, endpoint)
        }
    }
    val stop = ExecutionControl.after(12.seconds)
    val pool = if (mode == "projection") SharedClausePool() else null
    val projected = if (pool != null) project(stop) else emptyList()
    val projectedClauses = pool?.let {
        val funding = SourceLpFunding(65_536L, 1_048_576L)
        funding.grant(Long.MAX_VALUE)
        val budget = SourceLpBudget(funding = funding)
        ControlledProjectionCovers(model, source, budget, stop, it, origin = 0).publish(projected)
            .getOrDefault("SourceCutClausePublished", 0L)
    } ?: 0L
    val base = BacktrackCatalog.byLabel("lp-default").build(seed, null)
    val lp = checkNotNull(base.lpConfig)
    val params = base.copy(assumptions = pins, cancellation = stop, objectiveBoundSupplier = { operand },
        clauseExchange = pool?.let { PoolClauseExchange(it, origin = 1).conditioned() },
        lpConfig = if (mode == "no-cut")
            LpConfig(lp.emphasis, lp.overrides + (LpTechnique.CUTS to false), lp.sourcePreparation) else lp)
    val replay = ControlledOrdinaryCutoff(condition, bound, mode == "receipt" || mode == "prune", mode == "prune")
    val solver = BacktrackSolver(model, LpSolveContext.finite(numericalLp), controlledOrdinaryCutoff = replay)
    solver.resumable(objective, params).use { search ->
        var terminal = search.runSlice(stop, 12_000L, 50_000L) {}
        var slices = 1
        while (terminal == null && replay.awaitingCutoff && !stop()) {
            terminal = search.runSlice(stop, 12_000L, 50_000L) {}
            slices++
        }
        val stats = search.stats.search
        println("FINITE_CUT_CONTROLLED_RECEIVER mode=$mode bound=$bound operandBits=${operand.toBits()} " +
            "sides=${condition.lower.size + condition.upper.size} ${replay.observation} " +
            "projections=${projected.size} projectedClauses=$projectedClauses " +
            "terminal=${terminal?.let { it::class.simpleName }} stopped=${stop()} numericalLp=$numericalLp " +
            "slices=$slices work=${search.work} nodes=${stats.nodes.sum.toLong()} " +
            "preparing=${search.preparationPending} rootWork=${stats.rootPropagationWork.sum.toLong()}")
    }
}
