package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.meta.coreguided.CoreRefinementMode
import com.eignex.klause.model.PbOp
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.CompletedEngineResult
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.prepareExecutionPlan
import com.eignex.klause.solver.problemProfileOf
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CoreGuidedWorkerConfigTest {
    @Test
    fun `selected propagation deletion should attain the source optimum through the core worker`() {
        val problem = Problem(3, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )).bake()
        val objective = LinearObjective(longArrayOf(1, 100, 100))
        val worker = CoreGuidedWorkerConfig(coreRefinement = CoreRefinementMode.DELETION) {
            it.copy(nativeSat = false, randomSeed = 3L)
        }.materialize(problem, 0, 0, 3L, 1.0, objective, null, null, null, null)

        worker.use {
            requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY },
                ExecutionControl.Never)).use { handle ->
                val result = handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}

                assertEquals(100L, objective.evaluateLong(assertIs<MinimizeResult.Optimal>(result).sample))
                assertEquals(1L, handle.stats.coreGuided.cores)
                assertEquals(2, handle.stats.coreGuided.largestCore)
            }
        }
    }

    @Test
    fun `explicit core workers should consume selected seed reason refinement`() {
        val problem = Problem(3, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        )).bake()
        val objective = LinearObjective(longArrayOf(1, 100, 100))
        var cancelled = false
        val floors = mutableListOf<Double>()
        val recipe = BacktrackCatalog.recipe(BacktrackArm.CoreGuided).editing {
            BacktrackParams(randomSeed = 0L, nativeSat = false, objectiveLowerBoundSink = {
                floors += it
                cancelled = true
            })
        }
        val worker = BacktrackWorkerConfig(recipe).withCoreRefinement(CoreRefinementMode.REASONS).materialize(
            problem, 0, 0, 3L, 1.0, objective, null, null, null, null,
        )

        worker.use {
            requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY },
                ExecutionControl.Never)).use { handle ->
                val paused = handle.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1L) {
                    error("unfinished refinement")
                }

                assertNull(paused)
                assertEquals(listOf(100.0), floors)
                assertEquals("100", handle.stats.coreGuided.lowerBound.toString())
                assertEquals(2, handle.stats.coreGuided.largestCore)
            }
        }
    }

    @Test
    fun `catalog worker should retain a completed core bound across cancellation`() {
        val source = Problem(
            3,
            0,
            emptyArray(),
            arrayOf(
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
                Clause(intArrayOf(Lit.make(1, false), Lit.make(2, false))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(2, false))),
            ),
        )
        val objective = LinearObjective(longArrayOf(-1, -1, -1), constant = 3)
        var cancelled = false
        val floors = mutableListOf<Double>()
        val recipe = BacktrackCatalog.recipe(BacktrackArm.CoreGuided).editing {
            BacktrackParams(randomSeed = 0L, objectiveLowerBoundSink = {
                floors += it
                if (it == 1.0) cancelled = true
            })
        }
        val worker = BacktrackWorkerConfig(recipe).materialize(
            source.bake(), 0, 0, 3L, 1.0, objective, null, null, null, null,
        )
        val handle = requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY }, ExecutionControl.Never))

        val paused = handle.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1) { error("unfinished core") }
        assertNull(paused)
        assertEquals(listOf(1.0), floors)
        assertEquals("1", handle.stats.coreGuided.lowerBound.toString())
        cancelled = false
        val result = assertIs<MinimizeResult.Optimal>(
            handle.runSlice(ExecutionControl { cancelled }, Long.MAX_VALUE, -1) {},
        )

        assertEquals(listOf(1.0, 2.0), floors)
        assertEquals(2L, objective.evaluateLong(result.sample))
        assertEquals("2", result.stats.coreGuided.lowerBound.toString())
        handle.close()
        worker.close()
    }

    @Test
    fun `rounded wide completion should not certify a scalar source bound`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true)))))
        val problem = source.bake()
        val objective = LinearObjective(longArrayOf(9_007_199_254_740_995L))
        val model = ModelIdentity.of(problem, objective)
        val invocation = EngineInvocation(source.prepareExecutionPlan(objective), model, objective)
        val worker = BacktrackWorkerConfig.byLabel("core-guided").materialize(
            problem, 0, 0, 3L, 1.0, objective, null, null, null, null,
        ).let { it.bindSource(SourceWorkerBinding(invocation, provesResults = it.permitsSourceProofs)) }
        val verifier = PortfolioEvidence(model, CandidateVerifier.trusting()).bindInvocation(invocation)
        val handle = requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY }, ExecutionControl.Never))
        val result = assertIs<MinimizeResult.Optimal>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        val checked = verifier.proof(worker, EvidenceKind.Bound, CompletedEngineResult.Minimize(invocation, result))

        assertEquals("9007199254740995", objective.evaluateExact(result.sample).num.toString())
        assertIs<Verification.Indeterminate>(checked)
        handle.close()
        worker.close()
    }

    @Test
    fun `exact scalar completion should certify its source bound`() {
        val source = Problem(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(Lit.make(0, true)))))
        val problem = source.bake()
        val objective = LinearObjective(longArrayOf(5))
        val model = ModelIdentity.of(problem, objective)
        val invocation = EngineInvocation(source.prepareExecutionPlan(objective), model, objective)
        val worker = CoreGuidedWorkerConfig().materialize(
            problem, 0, 0, 3L, 1.0, objective, null, null, null, null,
        ).let { it.bindSource(SourceWorkerBinding(invocation, provesResults = it.permitsSourceProofs)) }
        val verifier = PortfolioEvidence(model, CandidateVerifier.trusting()).bindInvocation(invocation)
        val handle = requireNotNull(worker.newResumableSearch({ Double.POSITIVE_INFINITY }, ExecutionControl.Never))
        val result = assertIs<MinimizeResult.Optimal>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1) {})

        val checked = verifier.proof(worker, EvidenceKind.Bound, CompletedEngineResult.Minimize(invocation, result))

        assertIs<Verification.Accepted<*, *>>(checked)
        handle.close()
        worker.close()
    }

    @Test
    fun `a numerical scenario should refute core queries without exact certification`() {
        // At most one of each adjacent pair on a five-cycle with at least three true: only the relaxation refutes it
        // before search.
        val pairs = (0 until 5).map { i ->
            PseudoBoolean(longArrayOf(1, 1), intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 5, true)), PbOp.LE, 1)
        }
        val atLeastThree = PseudoBoolean(LongArray(5) { 1 }, IntArray(5) { Lit.make(it, true) }, PbOp.GE, 3)
        val problem = Problem(5, 0, emptyArray(), (pairs + atLeastThree).toTypedArray<Factor>()).bake()
        val objective = LinearObjective(LongArray(5) { 1 })
        val scenario = PortfolioScenario.sequential(Kind.COP).copy(
            numericalLp = true,
            btEdit = { it.copy(nativeSat = false, lpPlan = LpPlan(bounding = true)) },
        )
        val facts = ProblemFacts.of(problem, problemProfileOf(problem, true), LpConfig.AGGRESSIVE, objective)
        val config = PortfolioComposition.compose(scenario, facts).filterIsInstance<CoreGuidedWorkerConfig>().single()
        val worker = config.materialize(problem, 0, 0, 3L, 1.0, objective, null, null, null, null)

        val stats = worker.use {
            val search = worker.newResumableSearch({ Double.POSITIVE_INFINITY }, ExecutionControl.Never)
            requireNotNull(search).use { handle ->
                assertIs<MinimizeResult.Infeasible>(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
                handle.stats.lp
            }
        }

        assertTrue(stats.infeasible.sum > 0.0)
        assertEquals(0.0, stats.exactFarkasRay.attempts.sum)
    }
}
