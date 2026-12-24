package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.portfolio.AcceptedPortfolioIncumbent
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioInvocationPolicy
import com.eignex.klause.portfolio.PortfolioTerminalCheck
import com.eignex.klause.portfolio.PortfolioTerminalPublication
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.family
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.evidence.QuadraticEngineInvocation
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.objective.evaluateExact
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.plan.portfolioArms
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.result.QuadraticCertificate
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.concurrent.Mutex

internal class QuadraticPortfolioInvocation(
    private val plan: PreparedSourcePlan,
    private val objective: QuadraticObjectiveSpec,
    private val sense: ObjectiveSense,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
    private val engine: FiniteEngine,
    private val cores: Int,
    private val assumptions: Assumptions,
    private val sourceInvocation: QuadraticEngineInvocation? =
        plan.quadraticEngineInvocation(objective, sense, assumptions),
    private val gapTolerance: OptimalityTolerance? = plan.sourceSemantics?.effective?.optimalityTolerance,
) {
    private data class Value(val source: AlgebraicReal, val minimized: AlgebraicReal)
    private val identity = ModelIdentity.of(plan.originalSource, objective)
    private val expected = sourceInvocation
    private val external = params.timeout.withAccounting(params.cancellation) or params.cancellation
    private val verification = object : ExecutionControl() {
        override val admission get() = native.polynomial.admission
        override fun isCancelled(): Boolean = native.stopped
        override fun deadline() = external.deadline()
        override val accounting: WorkMeter? get() = native.polynomial.accounting
    }
    private val limits = PolynomialLimits(params.maximumDenseCoefficients, params.maximumMatrixCells)
    private val evaluation = AlgebraicArithmetic(PolynomialArithmetic(verification, limits))
    private val terminalArithmetic = AlgebraicArithmetic(PolynomialArithmetic(verification, limits))
    private val terminalLock = Mutex()
    private val incumbents = PortfolioIncumbents.mappedAlgebraic(
        valueOf = { candidate ->
            val value = objective.evaluateExact(candidate.sample, evaluation)
            Value(value, if (sense == ObjectiveSense.MINIMIZE) value else evaluation.negate(value))
        }, exactValue = { it.minimized }, arithmetic = evaluation, onResource = native::decline,
    )
    private var terminal: QuadraticOptimizationResult? = null
    private var attainingIncumbent: QuadraticIncumbent? = null
    private var sharedBound: QuadraticObjectiveBound? = null

    fun execute(
        onAccepted: ((AcceptedPortfolioIncumbent<QuadraticIncumbent>) -> Unit)? = null,
        create: (
            ExecutionStrategy, PortfolioWorkerSlot, QuadraticNativeScope, () -> QuadraticIncumbent?,
        ) -> PortfolioWorker,
    ): QuadraticOptimizationResult {
        val admission = plan.capabilities.admission(engine, ExecutionOperation.OPTIMIZE)
        if (!admission.runnable || expected == null || !expected.matchesModel(identity) || expected.sense != sense) {
            return QuadraticOptimizationResult.Unknown(
                null, TerminationReason.Unsupported, sense, SolveStats.EMPTY)
        }
        val factories = admission.portfolioArms(engine).map { strategy ->
            PortfolioArmFactory(plan, strategy.arm, strategy.family) { slot ->
                val scope = native.worker(slot.index, params.maximumWork?.let(slot::nativeAllowance))
                create(strategy, slot, scope) {
                    incumbents.exchange.current()?.let {
                        QuadraticIncumbent(it.assignment, it.objective.source)
                    }
                }
            }
        }
        val invocation = PortfolioInvocation(plan, factories,
            PortfolioInvocationControls(parallelism = if (engine == FiniteEngine.FIXED) 1 else cores,
                seed = params.strategy.localSearch.randomSeed ?: 1L,
                cancellation = native.polynomial,
                nodeBudget = params.strategy.backtrack.nodeBudget ?: params.strategy.localSearch.nodeBudget,
                reseedStaleThreshold = 0), PortfolioEvidence(identity, CandidateVerifier { candidate ->
                val sample = candidate.assignment
                val publication = sample.witnessCertificate?.quadraticPublication
                if (publication == null) {
                    Verification.Indeterminate("quadratic witness has no actual source publication")
                } else when (val checked = witness(
                    QuadraticIncumbent(sample, publication.incumbent.value),
                    AlgebraicArithmetic(PolynomialArithmetic(verification, limits)),
                )) {
                    SourceEvidenceCheck.Checked -> Verification.Accepted(candidate)
                    is SourceEvidenceCheck.Rejected -> Verification.Rejected(checked.reason)
                    is SourceEvidenceCheck.Unavailable -> Verification.Indeterminate(checked.reason)
                }
            })) { workers ->
            val complete = workers.indices.filter { workers[it].family == ArmFamily.Backtrack }
            PortfolioInvocationPolicy(shares = DoubleArray(workers.size) {
                if (it in complete) 0.5 / complete.size else 0.0
            })
        }
        val scalar = invocation.use {
            it.minimize(native.polynomial, null, incumbents,
                PortfolioTerminalCheck { worker, search ->
                    val completed = (search as? QuadraticPortfolioSearch)?.completion
                        ?: return@PortfolioTerminalCheck null
                    val checked = terminalLock.withLock { check(worker, completed) }
                        ?: return@PortfolioTerminalCheck null
                    PortfolioTerminalPublication(checked) { if (terminal == null) terminal = completed }
                }, onAccepted = { accepted ->
                    onAccepted?.invoke(AcceptedPortfolioIncumbent(accepted.version, accepted.assignment,
                        QuadraticIncumbent(accepted.assignment, accepted.objective.source)))
                })
        }
        terminal?.let { return it.withAcceptedValue().withPortfolioStats(scalar.stats) }
        val best = incumbents.exchange.current()?.let { QuadraticIncumbent(it.assignment, it.objective.source) }
        val reason = if (params.timeout()) TerminationReason.Timeout else if (params.cancellation()) {
            TerminationReason.Cancelled
        } else TerminationReason.BudgetExhausted
        return if (best == null) QuadraticOptimizationResult.Unknown(sharedBound, reason, sense, scalar.stats)
        else QuadraticOptimizationResult.BestFound(best, sharedBound, reason, sense, scalar.stats)
    }

    private fun QuadraticOptimizationResult.withAcceptedValue(): QuadraticOptimizationResult {
        val accepted = incumbents.exchange.current() ?: return this
        fun retain(point: QuadraticIncumbent): QuadraticIncumbent =
            if (point.sample === accepted.assignment) {
                QuadraticIncumbent(point.sample, accepted.objective.source)
            } else point
        return when (this) {
            is QuadraticOptimizationResult.Optimal -> copy(incumbent = attainingIncumbent ?: retain(incumbent))
            is QuadraticOptimizationResult.UnattainedLimit -> copy(incumbent = retain(incumbent))
            is QuadraticOptimizationResult.Unbounded -> copy(incumbent = retain(incumbent))
            is QuadraticOptimizationResult.BestFound -> copy(incumbent = retain(incumbent))
            is QuadraticOptimizationResult.Infeasible, is QuadraticOptimizationResult.Unknown -> this
        }
    }

    private fun check(
        worker: PortfolioWorker, result: QuadraticOptimizationResult,
    ): Verification<Unit, Unit>? = try {
        attainingIncumbent = null
        when (result) {
            is QuadraticOptimizationResult.Optimal -> checkOptimum(worker, result)
            is QuadraticOptimizationResult.UnattainedLimit -> checkLimit(worker, result)
            is QuadraticOptimizationResult.Unbounded -> checkUnbounded(worker, result)
            is QuadraticOptimizationResult.Infeasible -> checkRefutation(worker, result)
            is QuadraticOptimizationResult.BestFound -> partialBound(worker, result.bound)
            is QuadraticOptimizationResult.Unknown -> partialBound(worker, result.bound)
        }
    } catch (_: PolynomialInterrupted) {
        Verification.Indeterminate("quadratic terminal checking interrupted")
    } catch (stop: PolynomialResourceLimit) {
        native.decline(stop.resource)
        Verification.Indeterminate("quadratic terminal checking exceeded representation limits")
    }

    private fun checkOptimum(
        worker: PortfolioWorker, result: QuadraticOptimizationResult.Optimal,
    ): Verification<Unit, Unit> {
        common(worker, result.sense, result.incumbent)?.let { return it }
        if (result.gapClosed) {
            certificate(result.certificate, QuadraticClaim.Bound)?.let { return it }
            certificate(result.bound.certificate, QuadraticClaim.Bound)?.let { return it }
            if (!gapTolerance.closesDeclaredGap(
                    result.incumbent.value, result.bound.value, sense, terminalArithmetic)) {
                return Verification.Rejected("quadratic incumbent does not satisfy the declared gap")
            }
            incumbents.exchange.current()?.let { accepted ->
                if (!gapTolerance.closesDeclaredGap(
                        accepted.objective.source, result.bound.value, sense, terminalArithmetic)) {
                    return Verification.Indeterminate("the accepted quadratic incumbent no longer closes the gap")
                }
                attainingIncumbent = QuadraticIncumbent(accepted.assignment, accepted.objective.source)
            }
            return bound(result.bound.value, result.bound.strict)
        }
        certificate(result.certificate, QuadraticClaim.Optimal)?.let { return it }
        certificate(result.bound.certificate, QuadraticClaim.Bound)?.let { return it }
        if (result.bound.strict ||
            terminalArithmetic.compare(result.incumbent.value, result.bound.value) != 0
        ) return Verification.Rejected("quadratic optimum does not attain its bound")
        val checked = bound(result.bound.value, false)
        if (checked is Verification.Accepted) {
            incumbents.exchange.current()?.let { accepted ->
                if (terminalArithmetic.compare(accepted.objective.source, result.bound.value) == 0) {
                    attainingIncumbent = QuadraticIncumbent(accepted.assignment, accepted.objective.source)
                }
            }
        }
        return checked
    }

    private fun checkLimit(
        worker: PortfolioWorker, result: QuadraticOptimizationResult.UnattainedLimit,
    ): Verification<Unit, Unit> {
        common(worker, result.sense, result.incumbent)?.let { return it }
        certificate(result.certificate, QuadraticClaim.UnattainedLimit)?.let { return it }
        certificate(result.bound.certificate, QuadraticClaim.Bound)?.let { return it }
        if (!result.bound.strict || !beyond(result.incumbent.value, result.bound.value)) {
            return Verification.Rejected("invalid witness for the strict quadratic limit")
        }
        return bound(result.bound.value, true)
    }

    private fun checkUnbounded(
        worker: PortfolioWorker, result: QuadraticOptimizationResult.Unbounded,
    ): Verification<Unit, Unit> {
        common(worker, result.sense, result.incumbent)?.let { return it }
        certificate(result.certificate, QuadraticClaim.Unbounded)?.let { return it }
        return Verification.Accepted(Candidate(Unit, Unit))
    }

    private fun checkRefutation(
        worker: PortfolioWorker, result: QuadraticOptimizationResult.Infeasible,
    ): Verification<Unit, Unit> {
        common(worker, result.sense, null)?.let { return it }
        certificate(result.certificate, QuadraticClaim.Infeasible)?.let { return it }
        if (incumbents.exchange.current() != null) {
            return Verification.Rejected("source refutation contradicts a witness")
        }
        return Verification.Accepted(Candidate(Unit, Unit))
    }

    private fun partialBound(
        worker: PortfolioWorker, candidate: QuadraticObjectiveBound?,
    ): Verification<Unit, Unit>? {
        if (candidate == null || !worker.permitsSourceProofs) return null
        certificate(candidate.certificate, QuadraticClaim.Bound)?.let { return it }
        val checked = bound(candidate.value, candidate.strict)
        if (checked !is Verification.Accepted) return checked
        val prior = sharedBound
        val improves = prior == null || terminalArithmetic.compare(candidate.value, prior.value).let {
            if (sense == ObjectiveSense.MINIMIZE) it > 0 else it < 0
        }
        if (improves) sharedBound = candidate
        return null
    }

    private fun common(
        worker: PortfolioWorker, direction: ObjectiveSense, point: QuadraticIncumbent?,
    ): Verification<Unit, Unit>? {
        if (!worker.permitsSourceProofs || worker.evidenceModel?.matches(identity) != true || direction != sense ||
            worker.sourceBinding?.quadraticInvocation?.matches(requireNotNull(expected)) != true
        ) {
            return Verification.Rejected("quadratic terminal has no authority for this source objective")
        }
        if (point == null) return null
        when (val checked = witness(point, terminalArithmetic)) {
            SourceEvidenceCheck.Checked -> Unit
            is SourceEvidenceCheck.Rejected -> return Verification.Rejected(checked.reason)
            is SourceEvidenceCheck.Unavailable -> return Verification.Indeterminate(checked.reason)
        }
        return null
    }

    private fun witness(point: QuadraticIncumbent, arithmetic: AlgebraicArithmetic): SourceEvidenceCheck {
        val publication = point.sample.witnessCertificate?.quadraticPublication
            ?: return SourceEvidenceCheck.Unavailable("quadratic witness has no actual source publication")
        return publication.verify(requireNotNull(expected), point, arithmetic) { sample ->
            checkQuadraticSourceWitness(plan, sample, verification, limits)
        }
    }

    private fun certificate(certificate: QuadraticCertificate, claim: QuadraticClaim): Verification<Unit, Unit>? {
        if (certificate.claim != claim || !certificate.model.matches(identity) ||
            !certificate.matchesInvocation(requireNotNull(expected))
        ) {
            return Verification.Rejected("quadratic certificate belongs to another source, condition or objective")
        }
        certificate.evidence?.let { captured ->
            if (captured.engineScope == null || captured.engineScope != captured.scope) {
                return Verification.Indeterminate("quadratic mapped terminal has no original-source admission")
            }
        }
        return null
    }

    private fun beyond(value: AlgebraicReal, bound: AlgebraicReal): Boolean =
        terminalArithmetic.compare(value, bound).let { if (sense == ObjectiveSense.MINIMIZE) it > 0 else it < 0 }

    private fun bound(value: AlgebraicReal, strict: Boolean): Verification<Unit, Unit> {
        val cutoff = if (sense == ObjectiveSense.MINIMIZE) value else terminalArithmetic.negate(value)
        val best = incumbents.exchange.current()?.objective?.minimized
        if (best != null) {
            val compared = terminalArithmetic.compare(best, cutoff)
            if (compared < 0 || (strict && compared == 0)) {
                return Verification.Rejected("quadratic bound contradicts the accepted source incumbent")
            }
        }
        return Verification.Accepted(Candidate(Unit, Unit))
    }
}

internal fun QuadraticOptimizationResult.withPortfolioStats(stats: SolveStats): QuadraticOptimizationResult =
    when (this) {
        is QuadraticOptimizationResult.Optimal -> copy(stats = stats)
        is QuadraticOptimizationResult.UnattainedLimit -> copy(stats = stats)
        is QuadraticOptimizationResult.Unbounded -> copy(stats = stats)
        is QuadraticOptimizationResult.Infeasible -> copy(stats = stats)
        is QuadraticOptimizationResult.BestFound -> copy(stats = stats)
        is QuadraticOptimizationResult.Unknown -> copy(stats = stats)
    }
