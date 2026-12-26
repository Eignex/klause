package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpSparseAdmission
import com.eignex.klause.lp.SparseSourceLp
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.acceptNullable
import com.eignex.klause.lp.engine.reconstructCertificate
import com.eignex.klause.lp.engine.solveCertificationWork
import com.eignex.klause.lp.engine.verifyExactBasis
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// One residual owns its continuation and terminal result; changed exact rows retire both.
internal class LinearResidualCompletion(
    private val budget: SourceLpBudget,
    private val policy: SparseSourceLpPolicy,
    private val lifetimeLimit: LpFloatAllowance? = null,
) : AutoCloseable {
    private var rows: List<ExactRationalInequality>? = null
    private var columns = 0
    private var objective: List<BigFraction>? = null
    private var admission: SourceLpSparseAdmission? = null
    private var owner: LpScopedSolver? = null
    private var finished = false
    private var point: List<BigFraction>? = null
    private var floating: FloatLpResult? = null
    private var lifetime: LpFloatAllowance? = null
    private var currentToken = ExecutionControl.Never
    private val token = object : ExecutionControl() {
        override fun isCancelled() = currentToken()
        override fun deadline() = currentToken.deadline()
        override val accounting get() = currentToken.accounting
        override val admission get() = admissionFrom(currentToken)
    }
    var paused = false
        private set

    fun complete(
        residual: List<ExactRationalInequality>,
        variables: Int,
        cancellation: ExecutionControl,
        observe: (String, Long) -> Unit,
        costs: List<BigFraction>? = null,
        small: () -> List<BigFraction>?,
    ): List<BigFraction>? {
        paused = false
        if (cancellation()) return null
        val previous = rows
        require(costs == null || costs.size == variables)
        val same = previous != null && columns == variables && objective == costs && previous.size == residual.size &&
            previous.indices.all { id ->
                val a = previous[id]
                val b = residual[id]
                a.columns.contentEquals(b.columns) && a.coefficients == b.coefficients &&
                    a.rhs == b.rhs && a.strict == b.strict
            }
        if (!same) {
            close()
            rows = residual
            columns = variables
            objective = costs?.toList()
            point = small()
            if (point != null) finished = true
            if (cancellation() || budget.funding?.paused == true) {
                paused = !cancellation()
                return point
            }
        } else if (finished) {
            observe(if (point == null) "PrimalRecoveryDeclineReused" else "PrimalRecoveryResidualReused", 1L)
            return point
        }
        if (finished) return point
        currentToken = cancellation
        if (admission == null) {
            val packed = LinearAuthorityModel.prepare(residual, variables, cancellation) ?: return null
            admission = budget.admitSparse(cancellation) { active ->
                SparseSourceLp.prepare(packed.rows, packed.columns, costs ?: List(variables) { BigFraction.ZERO },
                    BigFraction.ZERO, policy, active, funding = budget.funding).also {
                    observe("PrimalRecoverySparseInputEntries", it.metrics.inputEntries)
                    observe("PrimalRecoverySparseInputBits", it.metrics.scalarBits)
                    observe("PrimalRecoverySparsePreparationWork", it.metrics.work)
                    observe("PrimalRecoverySparsePreparationAllocation", it.metrics.allocation)
                    it.decline?.let { reason -> observe("PrimalRecoverySparsePreparation${reason.name}", 1L) }
                }
            }
            if (admission == null) {
                paused = !cancellation() && budget.funding?.paused == true
                finished = !paused && !cancellation()
                return null
            }
        }
        val reservation = checkNotNull(admission)
        while (!cancellation() && budget.funding?.paused != true && !finished) {
            var consulted = false
            budget.resumeSparse(reservation, cancellation) { prepared, active ->
                consulted = true
                currentToken = active
                val funding = budget.funding
                if (funding?.paused == true) return@resumeSparse null
                val profile = lifetime ?: (lifetimeLimit
                    ?: funding?.remainingWork?.takeIf { it > 0L }?.let(policy::funded)
                    ?: policy.floating)
                    ?.also { lifetime = it }
                val quantum = minOf(policy.quantum, funding?.availableWork ?: policy.quantum)
                if (quantum <= 0L) return@resumeSparse null
                val current = owner ?: LpScopedSolver(LpExactState(prepared.model), token,
                    context = budget.context, iterationLimit = profile?.iterations ?: 0,
                    workLimit = profile?.work ?: 0L).also { owner = it }
                val result = floating ?: run {
                    val preparation = current.metrics.preparationWork
                    try {
                        current.advanceFloat(quantum, profile, token, retainFundingStop = true)?.second
                    } finally {
                        budget.observe(preparation = current.metrics.preparationWork - preparation,
                            floatWork = current.lastMetrics.workOps)
                        observe("PrimalRecoverySparseFloatWork", current.lastMetrics.workOps)
                        observe("PrimalRecoverySparsePivots", current.lastMetrics.pivots.toLong())
                    }
                }
                if (current.floatFundingStopped) {
                    current.lastFloatTermination?.let { observe("PrimalRecoverySparseFloat${it.name}", 1L) }
                    finished = !token()
                    return@resumeSparse null
                }
                if (current.floatPaused) return@resumeSparse null
                if (floating == null) {
                    current.lastFloatTermination?.let { observe("PrimalRecoverySparseFloat${it.name}", 1L) }
                }
                floating = result
                if (token()) return@resumeSparse null
                if (result == null) {
                    finished = true
                    return@resumeSparse null
                }
                if (budget.funding?.paused == true) return@resumeSparse null
                val model = checkNotNull(current.state.ownerWorkingModel())
                val certWork = funding?.remainingWork
                    ?: solveCertificationWork(profile?.work ?: 0L, current.lastMetrics.workOps, token)
                val limits = budget.context.reconstructionLimits(model, certWork, funding?.remainingAllocation)
                val reconstructed = reconstructCertificate(model, primal = result.primal, basis = result.basis,
                    cancellation = token, limits = limits, claim = LpClaim.FEASIBLE_COMPLETION,
                    tuning = budget.context.tuning)
                budget.observe(refinement = reconstructed.metrics.work)
                budget.funding?.charge(0L, reconstructed.metrics.allocation)
                observe("PrimalRecoverySparsePointWork", reconstructed.metrics.work)
                observe("PrimalRecoverySparsePointAllocation", reconstructed.metrics.allocation)
                reconstructed.metrics.decline?.let { observe("PrimalRecoverySparsePoint${it.name}", 1L) }
                point = budget.context.certificationPolicy.acceptNullable(LpCertifier.RATIONAL,
                    reconstructed.witness)?.primal
                if (point == null && !token()) {
                    val remainingWork = (limits.maxWork - reconstructed.metrics.work).coerceAtLeast(0L)
                    val remainingAllocation = (limits.maxAllocation - reconstructed.metrics.allocation)
                        .coerceAtLeast(0L)
                    val checked = verifyExactBasis(model, result.basis, cancellation = token,
                        limits = budget.context.basisLimits.fundedFor(remainingWork, remainingAllocation)
                            .copy(verification = limits.copy(maxWork = remainingWork,
                                maxAllocation = remainingAllocation)), primalOnly = true)
                    budget.observe(refinement = checked.metrics.work)
                    budget.funding?.charge(0L, checked.metrics.allocation)
                    observe("PrimalRecoverySparseBasisWork", checked.metrics.work)
                    observe("PrimalRecoverySparseBasisAllocation", checked.metrics.allocation)
                    observe("PrimalRecoverySparseBasisMaxFill", checked.metrics.peakFill.toLong())
                    observe("PrimalRecoverySparseBasisMaxBits", checked.metrics.maxBits.toLong())
                    observe("PrimalRecoverySparseBasisPhase_${checked.metrics.phase.name}", 1L)
                    checked.metrics.decline?.let { observe("PrimalRecoverySparseBasis${it.name}", 1L) }
                    point = budget.context.certificationPolicy.acceptNullable(LpCertifier.EXACT_BASIS,
                        checked.witness)?.primal
                }
                finished = !token()
                if (point != null) observe("PrimalRecoverySparseCompleted", 1L)
                point
            }
            if (!consulted) {
                finished = !cancellation() && budget.funding?.paused != true
                break
            }
        }
        paused = !finished && !cancellation() && budget.funding?.paused == true
        if (finished) {
            floating = null
            admission?.close()
            admission = null
            budget.closeOwner(owner)
            owner = null
        }
        return point
    }

    override fun close() {
        admission?.close()
        admission = null
        budget.closeOwner(owner)
        owner = null
        rows = null
        objective = null
        point = null
        floating = null
        lifetime = null
        finished = false
        paused = false
    }
}
