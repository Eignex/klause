package com.eignex.klause.portfolio
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.EngineInvocation
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.CompletedEngineResult
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class PortfolioEvidenceTest {
    private val pointZero = Sample(booleanArrayOf(), longArrayOf(0))
    private val pointTwo = Sample(booleanArrayOf(), longArrayOf(2))

    private fun intInvocation(
        domain: IntDomain = IntDomain(0, 3),
        objective: LinearObjective? = LinearObjective(intCoefficients = longArrayOf(1)),
    ): Triple<ModelIdentity, PreparedSourcePlan, EngineInvocation> {
        val source = Problem(0, 1, arrayOf(domain), emptyArray())
        val plan = source.prepareExecutionPlan(objective)
        val model = ModelIdentity.of(source, objective)
        return Triple(model, plan, EngineInvocation(plan, model, objective))
    }

    @Test
    fun `unrestricted cutoff exhaustion should close as optimal`() {
        val (_, _, invocation) = intInvocation(
            IntDomain(0, 0), LinearObjective(intCoefficients = longArrayOf(1), constant = 7),
        )
        val binding = SourceWorkerBinding(invocation, sharingInvocation = invocation)

        val direct = PortfolioWorker.ofMinimize("exhausted", 0) { _, _, _, _ ->
            sequenceOf(MinimizeResult.BestFound(pointZero, 7.0, TerminationReason.SearchExhausted))
        }.bindSource(binding).also { it.controlsObjectiveCutoff = true }
        val directOpt = assertIs<MinimizeResult.Optimal>(Portfolio.thompson(listOf(direct)).use { it.minimize() })
        assertEquals(pointZero, directOpt.sample)
        assertEquals(7.0, directOpt.objective)
    }

    @Test
    fun `pooled cutoff exhaustion should close peer incumbent as optimal`() {
        val (_, _, invocation) = intInvocation(
            IntDomain(0, 0), LinearObjective(intCoefficients = longArrayOf(1), constant = 7),
        )
        val binding = SourceWorkerBinding(invocation, sharingInvocation = invocation)
        val finder = PortfolioWorker.ofMinimize("finder", 0) { _, _, _, _ ->
            sequenceOf(MinimizeResult.BestFound(pointZero, 7.0, TerminationReason.BudgetExhausted))
        }.bindSource(binding)
        val prover = PortfolioWorker.ofMinimize("prover", 1) { bound, _, _, _ ->
            sequenceOf(
                MinimizeResult.Unknown(
                    if (bound().isFinite()) TerminationReason.SearchExhausted else TerminationReason.BudgetExhausted,
                ),
            )
        }.bindSource(binding).also {
            it.controlsObjectiveCutoff = true
            it.improvementOnly = true
        }
        val pooledOpt = assertIs<MinimizeResult.Optimal>(Portfolio.thompson(listOf(finder, prover)).use {
            it.minimize()
        })
        assertEquals(pointZero, pooledOpt.sample)
        assertEquals(7.0, pooledOpt.objective)
    }

    @Test
    fun `unrestricted exhaustion should retain refutation only for a complete bound worker`() {
        val source = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1), IntDomain(0, 0))
        val objective = LinearObjective()
        val identity = ModelIdentity.of(source, objective)
        val invocation = EngineInvocation(source.prepareExecutionPlan(objective), identity, objective)
        for ((proofs, controlled) in listOf(false to true, true to false, true to true)) {
            val worker = PortfolioWorker.ofMinimize("exhausted", 0) { bound, _, _, _ ->
                assertEquals(Double.POSITIVE_INFINITY, bound())
                sequenceOf(MinimizeResult.Unknown(TerminationReason.SearchExhausted))
            }.bindSource(SourceWorkerBinding(invocation, sharingInvocation = invocation, provesResults = proofs))
                .also { it.controlsObjectiveCutoff = controlled }
            val result = Portfolio.thompson(listOf(worker)).use { it.minimize() }
            if (proofs && controlled) assertIs<MinimizeResult.Infeasible>(result)
            else assertIs<MinimizeResult.Unknown>(result)
        }
    }

    @Test
    fun `portfolio admission should accept restricted native witnesses`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val (model, plan, containing) = intInvocation(objective = objective)
        val restricted = EngineInvocation(plan, model, objective, Assumptions(ints = mapOf(0 to 2L)))
        val validPoint = Sample(booleanArrayOf(), longArrayOf(2)).also {
            it.witnessCertificate =
                EvidenceCertificate.published(CompletedEnginePublication.Witness(restricted, it, 2.0))
        }
        val verifier = PortfolioEvidence(model, CandidateVerifier.trusting()).bindInvocation(containing)
        assertIs<Verification.Accepted<*, *>>(
            verifier.witness(
                PortfolioWorker.ofSolve("r", 0) { _, _ -> SolveResult.Sat(validPoint) }
                    .bindSource(SourceWorkerBinding(restricted)),
                validPoint, 2.0,
            ),
        )
    }

    @Test
    fun `portfolio admission should reject foreign native prepared plans`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val (model, _, containing) = intInvocation(objective = objective)
        val verifier = PortfolioEvidence(model, CandidateVerifier.trusting()).bindInvocation(containing)
        val foreignPlan = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray()).prepareExecutionPlan(objective)
        val foreignInv = EngineInvocation(foreignPlan, model, objective)
        val foreignPoint = Sample(booleanArrayOf(), longArrayOf(2)).also {
            it.witnessCertificate =
                EvidenceCertificate.published(CompletedEnginePublication.Witness(foreignInv, it, null))
        }
        assertIs<Verification.Rejected>(
            verifier.witness(
                PortfolioWorker.ofSolve("f", 0) { _, _ -> SolveResult.Sat(foreignPoint) }
                    .bindSource(SourceWorkerBinding(foreignInv)),
                foreignPoint, null,
            ),
        )
    }

    @Test
    fun `portfolio admission should reject substituted native publication values`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val (model, _, containing) = intInvocation(objective = objective)
        val verifier = PortfolioEvidence(model, CandidateVerifier.trusting()).bindInvocation(containing)
        val subPoint = Sample(booleanArrayOf(), longArrayOf(2)).also {
            it.witnessCertificate =
                EvidenceCertificate.published(CompletedEnginePublication.Witness(containing, it, 2.0))
        }
        assertIs<Verification.Rejected>(
            verifier.witness(
                PortfolioWorker.ofSolve("s", 0) { _, _ -> SolveResult.Sat(subPoint) }
                    .bindSource(SourceWorkerBinding(containing)),
                subPoint, 3.0,
            ),
        )
    }

    @Test
    fun `mismatched model witnesses should fault the producer without publishing`() {
        val model = ModelIdentity.of(Any())
        val foreign = PortfolioWorker.ofSolve("foreign", 0) { _, _ ->
            SolveResult.Sat(Sample(booleanArrayOf(true), LongArray(0)))
        }.bindEvidence(ModelIdentity.of(Any()))
        val faults = mutableListOf<ArmFault>()
        val p1 = Portfolio.thompson(listOf(foreign), onFault = faults::add).also {
            it.evidenceVerification = PortfolioEvidence(model, CandidateVerifier.trusting())
        }
        assertIs<SolveResult.Unknown>(p1.use { it.solve() })
        assertEquals("foreign", faults.single().workerLabel)
    }

    @Test
    fun `indeterminate candidates should not publish proofs or incumbents`() {
        val model = ModelIdentity.of(Any())
        val sample = Sample(booleanArrayOf(true), LongArray(0))
        val undecided = PortfolioWorker.ofMinimize("undecided", 0) { _, _, _, _ ->
            sequenceOf(MinimizeResult.Optimal(sample, 1.0))
        }.bindEvidence(model)
        val p2 = Portfolio.thompson(listOf(undecided)).also {
            it.evidenceVerification = PortfolioEvidence(model) { Verification.Indeterminate("interrupted") }
        }
        var publications = 0
        assertIs<MinimizeResult.Unknown>(p2.use { it.minimize(onImprovement = { publications++ }) })
        assertEquals(0, publications)
    }

    @Test
    fun `withheld certificates should retain witnesses without publishing proofs`() {
        val model = ModelIdentity.of(Any())
        val sample = Sample(booleanArrayOf(true), LongArray(0))
        val claims = listOf(
            MinimizeResult.Optimal(sample, 1.0),
            MinimizeResult.Unbounded(sample, 1.0, listOf(BigFraction.MINUS_ONE)),
            MinimizeResult.BestFound(sample, 1.0, TerminationReason.SearchExhausted),
        )
        for (claim in claims) {
            val worker = PortfolioWorker.ofMinimize("withheld", 0) { _, _, _, _ -> sequenceOf(claim) }
                .bindEvidence(model, provesResults = false)
            assertEquals(1.0, assertIs<MinimizeResult.BestFound>(Portfolio.thompson(listOf(worker)).use {
                it.minimize()
            }).objective)
        }
    }

    @Test
    fun `model only bindings should withhold unsat proofs`() {
        val model = ModelIdentity.of(Any())
        val unboundUnsat = PortfolioWorker.ofSolve("unbound", 0) { _, _ -> SolveResult.Unsat() }.bindEvidence(model)
        assertIs<SolveResult.Unknown>(Portfolio.thompson(listOf(unboundUnsat)).use { it.solve() })
    }

    @Test
    fun `model only bindings should retain witnesses without closing optimal`() {
        val model = ModelIdentity.of(Any())
        val unboundOpt = PortfolioWorker.ofMinimize("unbound", 0) { _, _, _, _ ->
            sequenceOf(MinimizeResult.Optimal(pointTwo, 2.0))
        }.bindEvidence(model)
        assertEquals(pointTwo, assertIs<MinimizeResult.BestFound>(Portfolio.thompson(listOf(unboundOpt)).use {
            it.minimize()
        }).sample)
    }

    @Test
    fun `exact objective ordering should preserve improvements hidden by floating projection`() {
        for (real in listOf(false, true)) {
            val objective = if (real) LinearObjective(constant = 1L shl 62, realCoefficients = doubleArrayOf(-1.0))
            else LinearObjective(constant = 1L shl 62, intCoefficients = longArrayOf(-1))
            val first = if (real) Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(1.0), listOf(BigFraction.ONE))
            else Sample(booleanArrayOf(), longArrayOf(1))
            val optimum = if (real) {
                Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(2.0), listOf(BigFraction.ofLong(2)))
            } else {
                Sample(booleanArrayOf(), longArrayOf(2))
            }
            val source = if (real) realProblem(realLower = doubleArrayOf(1.0), realUpper = doubleArrayOf(2.0))
            else Problem(0, 1, arrayOf(IntDomain(1, 2)), emptyArray())
            val identity = ModelIdentity.of(source, objective)
            val binding = EngineInvocation(source.prepareExecutionPlan(objective), identity, objective)
            val complete = PortfolioWorker.ofMinimize("bt/exact", 0) { _, _, _, _ ->
                sequenceOf(
                    MinimizeResult.BestFound(
                        first,
                        objective.evaluateExact(first).toDouble(),
                        TerminationReason.BudgetExhausted,
                    ),
                    MinimizeResult.Optimal(optimum, objective.evaluateExact(optimum).toDouble()),
                )
            }.bindSource(SourceWorkerBinding(binding))
            val portfolio = Portfolio.thompson(listOf(complete)).also {
                it.exactLinearObjective = objective
                it.evidenceVerification =
                    PortfolioEvidence(identity, CandidateVerifier.trusting()).bindInvocation(binding)
            }
            assertEquals(
                objective.evaluateExact(optimum),
                objective.evaluateExact(assertIs<MinimizeResult.Optimal>(portfolio.use { it.minimize() }).sample),
            )
        }
    }

    @Test
    fun `source scope verification should reject foreign revisions`() {
        val model = ModelIdentity.of(Any())
        val scope = SourceScope(SourceRevision("original", "exact-affine"))
        val worker = PortfolioWorker.ofSolve("complete", 0) { _, _ -> SolveResult.Unsat() }
            .bindSource(SourceWorkerBinding(model, scope = scope))
        val foreign = scope.copy(revision = scope.revision.copy(identity = "foreign"))
        assertIs<Verification.Rejected>(
            PortfolioEvidence(model, CandidateVerifier.trusting()).bindSourceScope(scope)
                .proof(worker, EvidenceKind.Infeasible, CompletedEngineResult.Solve(foreign, SolveResult.Unsat())),
        )
    }

    @Test
    fun `source scope verification should reject refuted bound proofs`() {
        val model = ModelIdentity.of(Any())
        val scope = SourceScope(SourceRevision("original", "exact-affine"))
        val worker = PortfolioWorker.ofSolve("complete", 0) { _, _ -> SolveResult.Unsat() }
            .bindSource(SourceWorkerBinding(model, scope = scope))
        assertIs<Verification.Rejected>(
            PortfolioEvidence(model) { Verification.Rejected("refuted") }.bindSourceScope(scope).proof(
                worker, EvidenceKind.Bound,
                CompletedEngineResult.Minimize(
                    scope,
                    MinimizeResult.Optimal(Sample(booleanArrayOf(), longArrayOf()), 0.0),
                ),
            ),
        )
    }

    @Test
    fun `conditional source scope should accept matching witnesses`() {
        val model = ModelIdentity.of(Any())
        val integer = SourceCoordinate(SourceCoordinate.Kind.Integer, 0)
        val real = SourceCoordinate(SourceCoordinate.Kind.Real, 0)
        val condScope = SourceScope(
            SourceRevision("original", "exact-affine"),
            SourceCondition(
                mapOf(0 to true),
                mapOf(integer to BigFraction.ONE, real to BigFraction.ONE),
                mapOf(integer to BigFraction.ONE, real to BigFraction.ONE),
            ),
        )
        val pt = Sample(booleanArrayOf(true), longArrayOf(1), doubleArrayOf(1.0), listOf(BigFraction.ONE))
        assertIs<Verification.Accepted<*, *>>(
            PortfolioEvidence(model, CandidateVerifier.trusting()).bindSourceScope(condScope)
                .witness(PortfolioWorker.ofSolve("f", 0) { _, _ -> SolveResult.Sat(pt) }.bindEvidence(model), pt, null),
        )
    }

    @Test
    fun `runtime invocation verification should accept matching bound proofs`() {
        val intObj = LinearObjective(intCoefficients = longArrayOf(1))
        val (intModel, _, binding) = intInvocation(IntDomain(1, 3), intObj)
        val p1 = Sample(booleanArrayOf(), longArrayOf(1))
        val runtimeWorker = PortfolioWorker.ofSolve("f", 0) { _, _ -> SolveResult.Sat(p1) }
            .bindSource(SourceWorkerBinding(binding))
        val rtVerifier = PortfolioEvidence(intModel, CandidateVerifier.trusting()).bindInvocation(binding)
        assertIs<Verification.Accepted<*, *>>(
            rtVerifier.proof(
                runtimeWorker,
                EvidenceKind.Bound,
                CompletedEngineResult.Minimize(binding, MinimizeResult.Optimal(p1, 1.0)),
            ),
        )
    }

    @Test
    fun `runtime invocation verification should reject conditional infeasibility proofs`() {
        val intObj = LinearObjective(intCoefficients = longArrayOf(1))
        val (intModel, intPlan, binding) = intInvocation(IntDomain(1, 3), intObj)
        val p1 = Sample(booleanArrayOf(), longArrayOf(1))
        val runtimeWorker = PortfolioWorker.ofSolve("f", 0) { _, _ -> SolveResult.Sat(p1) }
            .bindSource(SourceWorkerBinding(binding))
        val rtVerifier = PortfolioEvidence(intModel, CandidateVerifier.trusting()).bindInvocation(binding)
        val conditional = EngineInvocation(intPlan, intModel, intObj, Assumptions(ints = mapOf(0 to 2L)))
        assertIs<Verification.Rejected>(
            rtVerifier.proof(
                runtimeWorker,
                EvidenceKind.Infeasible,
                CompletedEngineResult.Solve(conditional, SolveResult.Unsat()),
            ),
        )
    }
}
