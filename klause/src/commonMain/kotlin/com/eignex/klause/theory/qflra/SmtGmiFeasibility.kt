package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.ExactBasisMetrics
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpPremises
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundTrail
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpExactSupport
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.extended
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

internal sealed interface SmtGmiResult {
    data class Point(val values: List<BigFraction>) : SmtGmiResult
    data class Conflict(val explanation: SearchExplanation) : SmtGmiResult
}

internal fun trySmtGmi(
    lp: LpPropagator,
    hint: FloatLpResult,
    point: List<BigFraction>,
    context: SearchContext,
    solveContext: LpSolveContext,
    stop: ExecutionControl,
    onStage: (String, Long) -> Unit,
): SmtGmiResult? {
    val source = lp.state ?: return null
    if (hint.exactState !== source || source.depth != context.decisionLevel || !hint.optimal || stop()) return null
    onStage("GMI_ATTEMPT", 1L)
    val workLimit = minOf(GMI_WORK, stop.admission?.quotaAvailable?.div(4L) ?: GMI_WORK)
    if (workLimit <= 0L) return null
    val factor = solveContext.basisLimits.factor
    val basisLimits = solveContext.basisLimits.copy(factor = factor.copy(
        work = minOf(factor.work, workLimit),
        allocationBytes = minOf(factor.allocationBytes, GMI_ALLOCATION),
    ))
    val cut = checkedTableauGmi(source, hint, point, basisLimits, stop) { work ->
        stop.charge(work)
        onStage("GMI_SEPARATION_WORK", work)
    } ?: return null
    val premises = lp.explainConflict(cut.support, context) ?: return null
    if (stop()) return null
    onStage("GMI_SEPARATED", 1L)
    if (cut.terms.isEmpty()) return SmtGmiResult.Conflict(premises)
    return checkCutTrial(lp, source, hint, cut, premises, context, solveContext, stop, workLimit, onStage)
}

private fun checkCutTrial(
    lp: LpPropagator,
    source: LpExactState,
    hint: FloatLpResult,
    cut: CheckedTableauGmi,
    premises: SearchExplanation,
    context: SearchContext,
    solveContext: LpSolveContext,
    stop: ExecutionControl,
    workLimit: Long,
    onStage: (String, Long) -> Unit,
): SmtGmiResult? {
    val work = source.model.keySize + cut.terms.size
    if (work >= workLimit || stop()) return null
    stop.charge(work)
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
    if (!trail.append(row, scoped = true, token = stop)) return null
    val trial = trail.state
    val warm = hint.basis.extended(source.model, trial.model) ?: return null
    if (stop() || !context.consumeCheck()) return null
    onStage("GMI_TRIAL", 1L)
    val trialContext = solveContext.copy(
        basisLimits = solveContext.basisLimits.copy(factor = solveContext.basisLimits.factor.let {
            it.copy(work = minOf(it.work, workLimit), allocationBytes = minOf(it.allocationBytes, GMI_ALLOCATION))
        }),
        reconstructionLimits = solveContext.reconstructionLimits.let {
            it.copy(maxWork = minOf(it.maxWork, workLimit), maxAllocation = minOf(it.maxAllocation, GMI_ALLOCATION))
        },
        refinementLimits = solveContext.refinementLimits.let {
            it.copy(maxWork = minOf(it.maxWork, workLimit), maxAllocation = minOf(it.maxAllocation, GMI_ALLOCATION))
        },
    )
    val result = LpScopedSolver(trial, stop, trialContext, workLimit = workLimit).use { owner ->
        owner.restrictPreparation(LpCertificationGrant(workLimit, GMI_ALLOCATION))
        try {
            owner.solve(
                warm,
                continuationLimits = owner.continuationLimits.let {
                    it.copy(maxWork = minOf(it.maxWork, workLimit),
                        maxAllocation = minOf(it.maxAllocation, GMI_ALLOCATION))
                },
                fullContinuation = false,
                observer = GmiTrialProofWork(stop, onStage),
                claim = LpClaim.FEASIBLE_COMPLETION,
            )
        } finally {
            onStage("GMI_TRIAL_LP_WORK", saturatedAdd(owner.lastMetrics.workOps, owner.metrics.preparationWork))
        }
    } ?: return null
    if (lp.state !== source || stop()) return null
    if (result.verdict == LpVerdict.INFEASIBLE) {
        val support = result.conflictSupport?.takeIf { it.state === trial } ?: return null
        val lifted = LpExactSupport(
            source,
            (cut.support.rows + support.rows.filter { it.first != source.model.m }).distinct(),
            (cut.support.sides + support.sides.filter { it.column != source.model.numVars }).distinct(),
        )
        return lp.explainConflict(lifted, context)?.let { SmtGmiResult.Conflict(it) }
    }
    return result.exactPrimal?.let { SmtGmiResult.Point(it) }
}

private class GmiTrialProofWork(
    private val stop: ExecutionControl,
    private val onStage: (String, Long) -> Unit,
) : LpCertificationObserver {
    override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
        if (cost is LpCertifierCost.Metered) record(cost.work)
    }

    override fun observeBasisVerification(metrics: ExactBasisMetrics) = record(metrics.work)

    override fun observeContinuation(metrics: ExactContinuationMetrics) = record(metrics.work)

    private fun record(work: Long) {
        stop.charge(work)
        onStage("GMI_TRIAL_PROOF_WORK", work)
    }
}

private const val GMI_WORK = 250_000L
private const val GMI_ALLOCATION = 16L * 1024L * 1024L
