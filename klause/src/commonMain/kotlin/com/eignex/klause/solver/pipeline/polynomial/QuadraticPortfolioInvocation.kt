package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioTerminalCheck
import com.eignex.klause.portfolio.PortfolioTerminalPublication
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerDescriptor
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.family
import com.eignex.klause.portfolio.labelPrefix
import com.eignex.klause.portfolio.problemProfileOf
import com.eignex.klause.portfolio.routePortfolioPolicy
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.QuadraticEngineInvocation
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.execution.leadingWith
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.incumbent.refusal
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.objective.evaluateExact
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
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
import com.eignex.klause.solver.result.withIncumbent
import com.eignex.klause.solver.result.withStats
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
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
    private val limits = params.polynomialLimits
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
        onAccepted: ((VerifiedIncumbent<Sample, QuadraticIncumbent>) -> Unit)? = null,
        sources: QuadraticSourceArms? = null,
        create: (
            ExecutionStrategy, PortfolioWorkerSlot, QuadraticNativeScope, () -> QuadraticIncumbent?,
        ) -> PortfolioWorker,
    ): QuadraticOptimizationResult {
        val admission = plan.capabilities.admission(engine, ExecutionOperation.OPTIMIZE)
        if (!admission.runnable || expected == null || !expected.matchesModel(identity) || expected.sense != sense) {
            return QuadraticOptimizationResult.Unknown(
                null, TerminationReason.Unsupported, sense, SolveStats.EMPTY)
        }
        val strategies = admission.portfolioArms(engine)
        val engines = strategies.map { strategy ->
            val proves = strategy == ExecutionStrategy.COMPLETE
            val deferAlns = engine == FiniteEngine.MIXED && strategy == ExecutionStrategy.ALNS
            val descriptor = PortfolioWorkerDescriptor(
                label = "${strategy.labelPrefix}+quadratic",
                armId = strategy.arm,
                family = strategy.family,
                withInstructions = !proves,
                startAfterIncumbent = deferAlns,
                permitsSourceProofs = proves,
                evidenceModel = identity,
                executionAssumptions = assumptions,
            )
            PortfolioArmFactory(
                plan,
                strategy.arm,
                strategy.family,
                binding = {
                    SourceWorkerBinding(
                        identity,
                        provesResults = proves,
                        preparedPlan = plan,
                        quadraticInvocation = expected,
                    )
                },
                descriptor = descriptor,
            ) { slot ->
                val scope = native.worker(slot.index, params.maximumWork?.let(slot::nativeAllowance))
                create(strategy, slot, scope, ::acceptedIncumbent).also {
                    if (deferAlns) it.startAfterIncumbent = true
                }
            }
        }
        // Behind the engines, whose seeds follow their places.
        val firstSource = strategies.maxOf { it.arm } + 1
        val factories = engines + sources?.arms.orEmpty().mapIndexed { index, arm ->
            PortfolioArmFactory(plan, firstSource + index, ArmFamily.Backtrack) { slot ->
                sourceWorker(arm, firstSource + index, slot, requireNotNull(sources))
            }
        }
        val profile = (plan.originalSource as? Problem)?.let { problemProfileOf(it, optimizing = true) }
            ?: ProblemProfile(ProblemClass.Open, optimizing = true, wide = true, scheduling = false)
        val invocation = PortfolioInvocation(plan, factories,
            PortfolioInvocationControls(parallelism = if (engine == FiniteEngine.FIXED) 1 else cores,
                seed = params.strategy.localSearch.randomSeed ?: 1L,
                cancellation = native.polynomial,
                nodeBudget = params.strategy.nodeBudget,
                reseedStaleThreshold = 0), PortfolioEvidence(identity, CandidateVerifier { candidate ->
                val sample = candidate.assignment
                val publication = sample.witnessCertificate?.quadraticPublication
                if (publication == null) {
                    Verification.Indeterminate("quadratic witness has no actual source publication")
                } else witness(
                    QuadraticIncumbent(sample, publication.incumbent.value),
                    AlgebraicArithmetic(PolynomialArithmetic(verification, limits)),
                ).refusal() ?: Verification.Accepted(candidate)
            })) { routePortfolioPolicy(it, profile) }
        val scalar = invocation.use {
            it.minimize(native.polynomial, null, incumbents,
                PortfolioTerminalCheck { worker, search ->
                    val completed = (search as? QuadraticPortfolioSearch)?.completion
                        ?: return@PortfolioTerminalCheck null
                    val checked = terminalLock.withLock { check(worker, completed) }
                        ?: return@PortfolioTerminalCheck null
                    PortfolioTerminalPublication(checked) { if (terminal == null) terminal = completed }
                }, onAccepted = { accepted ->
                    onAccepted?.invoke(VerifiedIncumbent(accepted.assignment,
                        QuadraticIncumbent(accepted.assignment, accepted.objective.source), accepted.version))
                })
        }
        terminal?.let { return it.withAcceptedValue().withStats(scalar.stats) }
        val best = acceptedIncumbent()
        val reason = if (params.timeout()) TerminationReason.Timeout else if (params.cancellation()) {
            TerminationReason.Cancelled
        } else TerminationReason.BudgetExhausted
        return if (best == null) QuadraticOptimizationResult.Unknown(sharedBound, reason, sense, scalar.stats)
        else QuadraticOptimizationResult.BestFound(best, sharedBound, reason, sense, scalar.stats)
    }

    private fun sourceWorker(
        arm: SourceSolveArm,
        armId: Int,
        slot: PortfolioWorkerSlot,
        sources: QuadraticSourceArms,
    ): PortfolioWorker {
        val scope = native.worker(slot.index, params.maximumWork?.let(slot::nativeAllowance))
        val allowance = TheoryParams(
            maxDecisions = slot.nativeAllowance(sources.decisionLimit),
            nodeBudget = slot.nodeBudget,
            randomSeed = slot.seed,
            cancellation = scope.polynomial or slot.cancellation,
        )
        val source = requireNotNull(expected)
        return PortfolioWorker.ofIncumbents(arm.label, armId) {
            QuadraticSourceSearch(
                arm.label, identity, source, AlgebraicArithmetic(PolynomialArithmetic(verification, limits)),
                scope, ::acceptedIncumbent,
            ) { pool -> arm.minimize(allowance, sources.completion(slot, scope), pool) }
        }.bindSource(SourceWorkerBinding(identity, preparedPlan = plan, quadraticInvocation = source))
            .leadingWith(arm)
    }

    private fun acceptedIncumbent(): QuadraticIncumbent? =
        incumbents.exchange.current()?.let { QuadraticIncumbent(it.assignment, it.objective.source) }

    private fun QuadraticOptimizationResult.withAcceptedValue(): QuadraticOptimizationResult {
        val accepted = acceptedIncumbent() ?: return this
        if (this !is QuadraticOptimizationResult.WithIncumbent) return this
        val attaining = attainingIncumbent.takeIf { this is QuadraticOptimizationResult.Optimal }
        return withIncumbent(attaining ?: if (incumbent.sample === accepted.sample) accepted else incumbent)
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
            acceptedIncumbent()?.let { accepted ->
                if (!gapTolerance.closesDeclaredGap(accepted.value, result.bound.value, sense, terminalArithmetic)) {
                    return Verification.Indeterminate("the accepted quadratic incumbent no longer closes the gap")
                }
                attainingIncumbent = accepted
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
            acceptedIncumbent()?.let { accepted ->
                if (terminalArithmetic.compare(accepted.value, result.bound.value) == 0) attainingIncumbent = accepted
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
        if (prior == null || beyond(candidate.value, prior.value)) sharedBound = candidate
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
        return if (point == null) null else witness(point, terminalArithmetic).refusal()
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
