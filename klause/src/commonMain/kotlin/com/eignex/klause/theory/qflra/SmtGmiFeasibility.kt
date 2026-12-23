package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpPremises
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpExactSupport
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpRefinementRequest
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.certifyLpResult
import com.eignex.klause.lp.engine.extended
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

internal sealed interface SmtGmiFeasibility {
    sealed interface Decision : SmtGmiFeasibility

    data class Point(val values: List<BigFraction>) : Decision
    data class Conflict(val explanation: SearchExplanation) : Decision
    class Trial(val solve: () -> Decision?) : SmtGmiFeasibility
}

internal fun prepareSmtGmi(
    lp: LpPropagator,
    hint: SmtGmiBasis,
    point: List<BigFraction>,
    context: SearchContext,
    solveContext: LpSolveContext,
    stop: ExecutionControl,
    onStage: (String, Long) -> Unit,
): SmtGmiFeasibility? {
    val source = lp.state ?: return null
    if (!hint.addresses(source) || source.depth != context.decisionLevel || stop()) return null
    onStage("GMI_ATTEMPT", 1L)
    val workLimit = minOf(GMI_WORK, stop.admission?.quotaAvailable?.div(4L) ?: GMI_WORK)
    if (workLimit <= 0L) return null
    val budget = GmiWork(stop, workLimit)
    val basisLimits = budget.grant().restrict(solveContext.basisLimits)
    val cut = checkedTableauGmi(source, hint, point, basisLimits, budget) { work, allocation ->
        budget.record(work, allocation)
        onStage("GMI_SEPARATION_WORK", work)
    } ?: return null
    val premises = lp.explainConflict(cut.support, context) ?: return null
    if (budget()) return null
    onStage("GMI_SEPARATED", 1L)
    if (cut.terms.size == 0) return SmtGmiFeasibility.Conflict(premises)
    return SmtGmiFeasibility.Trial {
        tryCutTrial(lp, source, hint, cut, premises, context, solveContext, budget, onStage)
    }
}

private fun tryCutTrial(
    lp: LpPropagator,
    source: LpExactState,
    hint: SmtGmiBasis,
    cut: CheckedTableauGmi,
    premises: SearchExplanation,
    context: SearchContext,
    solveContext: LpSolveContext,
    budget: GmiWork,
    onStage: (String, Long) -> Unit,
): SmtGmiFeasibility.Decision? {
    if (lp.state !== source || source.depth != context.decisionLevel) return null
    val trial = prepareCutTrial(source, cut, premises, budget, onStage) ?: return null
    val warm = hint.basis.extended(source.model, trial.model) ?: return null
    if (budget() || !context.consumeCheck()) return null
    onStage("GMI_TRIAL", 1L)
    val result = solveCutTrial(trial, warm, solveContext, budget, onStage) ?: return null
    if (lp.state !== source || budget()) return null
    if (result.verdict == LpVerdict.INFEASIBLE) {
        val support = result.conflictSupport?.takeIf { it.state === trial } ?: return null
        val lifted = LpExactSupport(
            source,
            (cut.support.rows + support.rows.filter { it.first != source.model.m }).distinct(),
            (cut.support.sides + support.sides.filter { it.column != source.model.numVars }).distinct(),
        )
        return lp.explainConflict(lifted, context)?.let { SmtGmiFeasibility.Conflict(it) }
    }
    return result.exactPrimal?.let { SmtGmiFeasibility.Point(it) }
}

private fun prepareCutTrial(
    source: LpExactState,
    cut: CheckedTableauGmi,
    premises: SearchExplanation,
    budget: GmiWork,
    onStage: (String, Long) -> Unit,
): LpExactState? {
    val work = source.model.keySize + source.trailStorageUnits + cut.terms.size + premises.literals.size
    val grant = budget.grant()
    if (work >= grant.work || work >= grant.allocation / 64L || budget()) return null
    budget.record(work, work * 64L)
    onStage("GMI_TRIAL_SETUP_WORK", work)
    val row = LpScopedRow(
        source.rows.lastId + 1L,
        cut.terms,
        cut.bound,
        ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false),
        ExactLpRow(
            global = premises.literals.isEmpty(),
            premises = if (premises.literals.isEmpty()) null else ExactLpPremises(
                emptyList(), premises.literals.map { it xor 1 },
            ),
        ),
    )
    // Keep the cut and its trial basis inside this leaf. A sibling reopens the original source LP.
    val trail = LpBoundTrail(source)
    return if (trail.append(row, scoped = true, token = budget)) trail.state else null
}

private fun solveCutTrial(
    trial: LpExactState,
    warm: Basis,
    solveContext: LpSolveContext,
    budget: GmiWork,
    onStage: (String, Long) -> Unit,
): CertifiedLpResult? {
    // These stages enforce explicit grants and return their own work and allocation totals.
    val numericalStop = object : ExecutionControl(budget) {
        override val accounting: WorkMeter? get() = null
        override val admission: ArithmeticWorkSource? get() = null
    }
    val grant = budget.grant()
    if (!grant.available || budget()) return null
    return LpScopedSolver(trial, numericalStop, solveContext, workLimit = grant.work).use { owner ->
        owner.restrictPreparation(grant)
        val ready = try {
            owner.prepare(numericalStop, grant.work)
        } finally {
            val cost = owner.metrics
            budget.record(cost.preparationWork, cost.preparationAllocation)
            onStage("GMI_TRIAL_PREPARATION_WORK", cost.measuredPreparationWork)
        }
        val floatGrant = budget.grant()
        if (!ready || !floatGrant.available || budget()) return null
        val attempt = try {
            owner.solveRefinementFloat(warm, numericalStop, LpFloatAllowance(floatGrant.work, iterations = 0))
        } finally {
            val cost = saturatedAdd(owner.lastMetrics.workOps, owner.lastMetrics.preparationOps)
            budget.record(cost)
            onStage("GMI_TRIAL_LP_WORK", cost)
        } ?: return null
        val proofGrant = budget.grant()
        if (!proofGrant.available || budget()) return null
        val meter = LpProjectionMeter(proofGrant.work, proofGrant.allocation, numericalStop)
        val model = trial.ownerWorkingModel(meter)
        budget.record(meter.work, meter.allocation)
        onStage("GMI_TRIAL_PROJECTION_WORK", meter.work)
        if (model == null || budget()) return null
        val certGrant = budget.grant()
        certifyLpResult(
            model, attempt.first, attempt.second, cancellation = numericalStop,
            policy = solveContext.certificationPolicy,
            observer = GmiTrialProofWork(budget, onStage),
            continuationLimits = owner.continuationLimits,
            fullContinuation = false,
            refinement = LpRefinementRequest(
                owner,
                owner.refinementCache,
                solveContext.refinementLimits(certGrant.work, certGrant.allocation),
            ),
            reconstructionLimits = solveContext.reconstructionLimits(model, certGrant.work, certGrant.allocation),
            basisLimits = solveContext.basisLimits,
            claim = LpClaim.FEASIBLE_COMPLETION,
            certificationGrant = budget::grant,
        )
    }
}

private val LpCertificationGrant.available: Boolean get() = work > 0L && allocation > 0L

private class GmiWork(parent: ExecutionControl, private val limit: Long) : ArithmeticBudget(parent, limit) {
    private var allocated = 0L

    fun grant() = LpCertificationGrant((limit - spent).coerceAtLeast(0L), GMI_ALLOCATION - allocated)

    fun record(work: Long, allocation: Long = 0L) {
        charge(work)
        allocated += minOf(allocation, GMI_ALLOCATION - allocated)
    }
}

private class GmiTrialProofWork(
    private val budget: GmiWork,
    private val onStage: (String, Long) -> Unit,
) : LpCertificationObserver {
    override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
        if (cost is LpCertifierCost.Metered) record(cost.work, cost.allocation)
    }

    override fun observeExactInput(accepted: Boolean) = Unit

    override fun observeSolve(metrics: LpSolveMetrics, component: Boolean) = Unit

    override fun observeBasisVerification(metrics: ExactBasisMetrics) = record(metrics.work, metrics.allocation)

    override fun observeContinuation(metrics: ExactContinuationMetrics) = record(metrics.work, metrics.allocation)

    private fun record(work: Long, allocation: Long) {
        budget.record(work, allocation)
        onStage("GMI_TRIAL_PROOF_WORK", work)
    }
}
