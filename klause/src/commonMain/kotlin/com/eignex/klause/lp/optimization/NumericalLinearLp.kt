package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpSparseAdmission
import com.eignex.klause.lp.SparseSourceLp
import com.eignex.klause.lp.SparseSourceLpDecline
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.SparseSourceLpRowPolicy
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal sealed interface NumericalLinearLpResult {
    data object Infeasible : NumericalLinearLpResult
    data object Paused : NumericalLinearLpResult
    data class Optimal(val bound: Double, val point: DoubleArray) : NumericalLinearLpResult
    data class Unbounded(val point: DoubleArray, val direction: DoubleArray) : NumericalLinearLpResult
    data class Stopped(val termination: LpFloatTermination?) : NumericalLinearLpResult
}

// The sparse source model retains the assertion-free LP. A node changes only its integer sides.
internal class NumericalLinearLp(
    private val columns: List<ExactLpColumn>,
    private val costs: List<BigFraction>,
    private val budget: SourceLpBudget,
) : AutoCloseable {
    private val policy = SparseSourceLpPolicy(rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES)
    private var region: Region? = null
    private var advancingBounds: List<LpBoundAssertion>? = null
    private var callerPreparationDeclined = false
    private var preparationNeedsWork = false
    var preparations = 0L
        private set
    var reuses = 0L
        private set
    private var currentStop = ExecutionControl.Never
    private val stop = object : ExecutionControl() {
        override fun isCancelled(): Boolean = currentStop()
        override fun deadline() = currentStop.deadline()
        override val accounting get() = currentStop.accounting
    }

    private class Region(
        val rows: List<ExactRationalInequality>,
        val admission: SourceLpSparseAdmission,
        val solver: LpScopedSolver,
    )

    fun solve(
        rows: List<ExactRationalInequality>,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
    ): NumericalLinearLpResult = consult(rows, bounds, cancellation, null)

    fun advance(
        rows: List<ExactRationalInequality>,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
        quantum: Long,
    ): NumericalLinearLpResult = consult(rows, bounds, cancellation, quantum)

    private fun consult(
        rows: List<ExactRationalInequality>,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
        quantum: Long?,
    ): NumericalLinearLpResult {
        var retained = region
        if (retained == null || retained.rows !== rows) {
            close()
            retained = prepare(rows, costs, margin = false, cancellation) ?: return if (quantum != null &&
                preparationNeedsWork && budget.funding?.canOfferMoreWork == true && !cancellation()
            ) NumericalLinearLpResult.Paused else declinedPreparation()
            region = retained
        } else if (advancingBounds !== bounds || quantum == null) {
            // Reserve a query even when the matrix and factors survive the branch.
            val reservation = budget.admitSparse(retained.admission.prepared, cancellation)
                ?: return NumericalLinearLpResult.Stopped(null)
            reservation.close()
            reuses++
        }
        val result = solve(retained, bounds, cancellation, quantum,
            resuming = advancingBounds === bounds && retained.solver.floatPaused)
        advancingBounds = bounds.takeIf { result == NumericalLinearLpResult.Paused }
        return result
    }

    fun margin(
        rows: List<ExactRationalInequality>,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
    ): NumericalLinearLpResult {
        val temporary = prepare(rows, List(costs.size) { BigFraction.ZERO }, margin = true, cancellation)
            ?: return declinedPreparation()
        return try {
            solve(temporary, bounds, cancellation)
        } finally {
            retire(temporary)
        }
    }

    private fun prepare(
        rows: List<ExactRationalInequality>,
        costs: List<BigFraction>,
        margin: Boolean,
        cancellation: ExecutionControl,
    ): Region? {
        callerPreparationDeclined = false
        preparationNeedsWork = false
        val receipt = budget.admitSparse(cancellation) { active ->
            val work = minOf(policy.preparation.work, budget.funding?.availableWork ?: Long.MAX_VALUE)
            val restricted = policy.copy(preparation = policy.preparation.copy(work = work))
            SparseSourceLp.prepare(rows, columns, costs, BigFraction.ZERO, restricted, active, pointMargin = margin,
                funding = budget.funding).also { result ->
                callerPreparationDeclined = result.decline == SparseSourceLpDecline.CALLER_ALLOCATION ||
                    (result.decline == SparseSourceLpDecline.WORK && work < policy.preparation.work)
                preparationNeedsWork = result.decline == SparseSourceLpDecline.WORK && work < policy.preparation.work
            }
        } ?: return null
        preparations++
        return Region(rows, receipt, LpScopedSolver(LpExactState(receipt.prepared.model), stop,
            context = budget.context, iterationLimit = policy.floating.iterations, workLimit = policy.floating.work))
    }

    private fun declinedPreparation() = NumericalLinearLpResult.Stopped(
        LpFloatTermination.WORK.takeIf { callerPreparationDeclined },
    )

    private fun solve(
        region: Region,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
        quantum: Long? = null,
        resuming: Boolean = false,
    ): NumericalLinearLpResult =
        budget.resumeSparse(region.admission, cancellation) { _, active ->
            currentStop = active
            val owner = region.solver
            val preparation = owner.metrics
            val funding = budget.funding
            var floatWork = 0L
            try {
                val grant = funding?.let { LpCertificationGrant(it.availableWork, it.remainingAllocation) }
                val ready = when {
                    resuming -> true
                    quantum != null && grant != null -> owner.withinPreparation(grant) {
                        prepareBounds(owner, bounds, active)
                    }
                    else -> {
                        grant?.let(owner::restrictPreparation)
                        prepareBounds(owner, bounds, active)
                    }
                }
                if (!ready) return@resumeSparse if (quantum != null && funding?.canOfferMoreWork == true &&
                    grant != null && grant.work < policy.preparation.work && !active()
                ) NumericalLinearLpResult.Paused else NumericalLinearLpResult.Stopped(null)
                val prepared = owner.metrics.preparationWork - preparation.preparationWork
                val available = funding?.availableWork?.minus(prepared)?.coerceAtLeast(0L) ?: policy.floating.work
                if (available == 0L) return@resumeSparse NumericalLinearLpResult.Stopped(LpFloatTermination.WORK)
                val allowance = if (quantum == null) policy.floating.copy(work = minOf(available, policy.floating.work))
                    else policy.floating
                val solved = if (quantum == null) owner.solveFloat(token = active, allowance = allowance)
                    else owner.advanceFloat(minOf(quantum, available), allowance, token = active)
                floatWork = owner.lastMetrics.workOps
                if (owner.floatPaused) return@resumeSparse NumericalLinearLpResult.Paused
                val termination = owner.lastFloatTermination
                when (termination) {
                    LpFloatTermination.INFEASIBLE_CANDIDATE -> NumericalLinearLpResult.Infeasible
                    LpFloatTermination.OPTIMAL_CANDIDATE -> solved?.second
                        ?.takeIf { it.optimal && it.objective.isFinite() }
                        ?.let { NumericalLinearLpResult.Optimal(it.objective, it.primal) }
                    LpFloatTermination.UNBOUNDED_CANDIDATE -> solved?.first?.floatRecession
                        ?.let { NumericalLinearLpResult.Unbounded(it.point.primal, it.direction) }
                    else -> NumericalLinearLpResult.Stopped(termination)
                }
            } finally {
                val total = owner.metrics
                funding?.charge(0L, total.preparationAllocation - preparation.preparationAllocation)
                budget.observe(preparation = total.preparationWork - preparation.preparationWork, floatWork = floatWork)
            }
        } ?: NumericalLinearLpResult.Stopped(null)

    private fun prepareBounds(owner: LpScopedSolver, bounds: List<LpBoundAssertion>, token: ExecutionControl): Boolean =
        owner.pop(0, token) && owner.push(token) &&
            owner.assertBounds(bounds, token) is LpBoundBatchResult.Applied && owner.prepare(token)

    private fun retire(region: Region) {
        region.admission.close()
        budget.closeOwner(region.solver)
    }

    override fun close() {
        region?.let(::retire)
        region = null
        advancingBounds = null
    }
}
