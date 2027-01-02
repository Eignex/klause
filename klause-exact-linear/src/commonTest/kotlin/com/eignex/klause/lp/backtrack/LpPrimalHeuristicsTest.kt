package com.eignex.klause.lp.backtrack

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.boundingEngine
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.lp.engine.tableauEngineFactory
import com.eignex.klause.lp.primal.pinnedDiscreteLeaf
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.NoPropagator
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.withPropagation
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.finite.FinitePointCheck
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpPrimalHeuristicsTest {
    @Test
    fun `the pump should change an integral rounding the consumer declines`() {
        for (coefficient in listOf(1L, -1L)) {
            val problem = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray())
            val objective = LinearObjective(intCoefficients = longArrayOf(coefficient))
            val sink = SolveStatsSink(backend = "pump-test")
            var declined: Long? = null

            val sample = boundingEngine(problem, objective, sink).use { engine ->
                assertNotNull(
                    engine.lpFeasibilityPump(objective, ExecutionControl.Never) { sample ->
                        if (declined == null) declined = sample.ints.single()
                        sample.takeIf { it.ints.single() != declined }
                    },
                )
            }

            assertNotEquals(declined, sample.ints.single())
        }
    }

    @Test
    fun `the pump should explore from an initial discrete target`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        val initial = Sample(BooleanArray(0), longArrayOf(1, 1))
        val proposed = ArrayList<List<Long>>()
        val sink = SolveStatsSink(backend = "pump-test")

        val sample = boundingEngine(problem, objective, sink).use { engine ->
            assertNotNull(
                engine.lpFeasibilityPump(objective, ExecutionControl.Never, initial = initial) { sample ->
                    proposed += sample.ints.toList()
                    sample.takeIf { it.ints.toList() != initial.ints.toList() }
                },
            )
        }

        assertEquals(initial.ints.toList(), proposed.first())
        assertNotEquals(initial.ints.toList(), sample.ints.toList())
    }

    @Test
    fun `the feasibility pump should escape repeated roundings via perturbation`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        val factory = tableauEngineFactory { delegate, _ ->
            object : TableauCutSolver by delegate {
                override fun solve(warm: Basis?): FloatLpResult? = delegate.solve(warm)?.let { result ->
                    FloatLpResult(result.basis, result.objective, result.duals, DoubleArray(result.primal.size) { 0.4 })
                }
                override fun solvePrimal(warm: Basis?): FloatLpResult? = solve(warm)
            }
        }
        val proposed = ArrayList<List<Long>>()
        val found = boundingEngine(problem, objective, SolveStatsSink("pump-perturb"), LpSolveContext(factory))
            .use { engine ->
                assertNotNull(
                    engine.lpFeasibilityPump(objective, ExecutionControl.Never) { sample ->
                        val ints = sample.ints.toList()
                        proposed += ints
                        sample.takeIf { ints != listOf(0L, 0L) }
                    },
                )
            }

        assertEquals(listOf(0L, 0L), proposed.first())
        assertNotEquals(listOf(0L, 0L), found.ints.toList())
        assertTrue(found.ints.sum() >= 1L)
    }

    @Test
    fun `the feasibility pump should resume across slices after a slice work stop`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1))
        var offered = 1_000L
        LpEngine(
            problem,
            objective,
            LpParams(lpPlan = LpPlan(bounding = true, probe = true, rootMaxWork = 200_000_000L)),
            SolveStatsSink(backend = "pump-slice-resume"),
            LpSolveContext(),
            rootWorkAllowance = { offered },
        ).use { engine ->
            RootFeasibilityPump(engine, objective).use { pump ->
                val accept: (Sample) -> Sample? = { sample ->
                    if (sample.ints.toList() == listOf(0L, 0L)) {
                        offered = 0L
                        null
                    } else sample
                }
                assertNull(pump.advance(ExecutionControl.Never, accept))
                assertTrue(pump.pending)

                offered = 100_000L
                val resumed = assertNotNull(pump.advance(ExecutionControl.Never, accept))
                assertNotEquals(listOf(0L, 0L), resumed.ints.toList())
                assertFalse(pump.pending)
            }
        }
    }

    @Test
    fun `LP primal probes should not offer a stopped relaxation iterate`() {
        for (pump in listOf(false, true)) {
            val problem = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray())
            val objective = LinearObjective(intCoefficients = longArrayOf(1))
            val sink = SolveStatsSink(backend = "stopped-primal")
            var offered = 0
            val factory = tableauEngineFactory { delegate, _ ->
                object : TableauCutSolver by delegate {
                    override val lastTermination = LpFloatTermination.WORK
                    override fun solve(warm: Basis?): FloatLpResult? = delegate.solve(warm)?.let { result ->
                        FloatLpResult(result.basis, result.objective, result.duals, result.primal, optimal = false)
                    }
                    override fun solvePrimal(warm: Basis?): FloatLpResult? = solve(warm)
                }
            }

            val proposal = boundingEngine(problem, objective, sink, LpSolveContext(factory)).use { engine ->
                if (pump) {
                    engine.lpFeasibilityPump(objective, ExecutionControl.Never) {
                        offered++
                        it
                    }
                } else {
                    engine.lpRoundingProbe(objective, ExecutionControl.Never) {
                        offered++
                        it
                    }
                }
            }

            assertNull(proposal)
            assertEquals(0, offered)
            assertTrue(sink.snapshot().lp.rootPasses.sum > 0.0)
        }
    }

    @Test
    fun `directed rounding should reuse its LP solve after a declined mixed proposal`() {
        val problem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.GE, 0.0),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.4),
            intDomains = arrayOf(IntDomain(0, 5)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val sink = SolveStatsSink(backend = "rounding-test")
        val proposed = ArrayList<Long>()

        boundingEngine(problem, objective, sink).use { engine ->
            assertNotNull(
                engine.lpRoundingProbe(objective, ExecutionControl.Never) { sample ->
                    proposed += sample.ints.single()
                    sample.takeIf { it.ints.single() == 1L }
                },
            )
        }

        assertEquals(listOf(0L, 1L), proposed)
        assertEquals(1.0, sink.snapshot().lp.rootPasses.sum)
    }

    @Test
    fun `the standalone feasibility pump should warm start distance solves on mixed models`() {
        val problem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.GE, 0.0),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.4),
            intDomains = arrayOf(IntDomain(0, 5)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        var warmStarts = 0
        val factory = tableauEngineFactory { delegate, _ ->
            object : TableauCutSolver by delegate {
                override fun solve(warm: Basis?): FloatLpResult? {
                    if (warm != null) warmStarts++
                    return delegate.solve(warm)
                }
                override fun solvePrimal(warm: Basis?): FloatLpResult? {
                    if (warm != null) warmStarts++
                    return delegate.solvePrimal(warm)
                }
            }
        }
        var declined: Long? = null

        val found = boundingEngine(problem, objective, SolveStatsSink("mixed-pump-warm"), LpSolveContext(factory))
            .use { engine ->
                assertNotNull(
                    engine.lpFeasibilityPump(objective, ExecutionControl.Never) { sample ->
                        if (declined == null) declined = sample.ints.single()
                        sample.takeIf { it.ints.single() != declined }
                    },
                )
            }

        assertNotEquals(declined, found.ints.single())
        assertTrue(warmStarts > 0)
    }

    private val producers: List<Pair<String, LpEngine.(LinearObjective, ExecutionControl) -> Sample?>> = listOf(
        "the rounding probe" to { objective, token -> lpRoundingProbe(objective, token) },
        "the feasibility pump" to { objective, token -> lpFeasibilityPump(objective, token) },
    )

    private fun instance(rng: Random): Pair<Problem, LinearObjective> {
        val n = rng.nextInt(3, 7)
        val factors = ArrayList<Factor>()
        repeat(rng.nextInt(1, 4)) {
            val k = rng.nextInt(2, n + 1)
            val vars = (0 until n).shuffled(rng).take(k).toIntArray()
            val coeffs = IntArray(k) { 1 }
            if (rng.nextBoolean()) {
                factors.add(Linear(coeffs, vars, LinearOp.GE, 1))
            } else {
                factors.add(Linear(coeffs, vars, LinearOp.LE, k - 1))
            }
        }
        val problem = Problem(0, n, Array(n) { IntDomain(0, 1) }, factors.toTypedArray())
        return problem to LinearObjective(intCoefficients = LongArray(n) { rng.nextLong(-2, 3) })
    }

    @Test
    fun `every LP primal proposal should pass composed verification`() {
        val rng = Random(20260902)
        val produced = producers.associate { (name, _) -> name to 0 }.toMutableMap()
        repeat(2) {
            val (problem, objective) = instance(rng)
            val engine = LpEngine(
                problem,
                objective,
                LpParams(lpPlan = LpPlan(bounding = true, probe = true)),
                SolveStatsSink(backend = "lp-proposal-test"),
            )
            val verifier = FinitePointCheck(problem.bake())
            for ((name, produce) in producers) {
                val proposal = engine.produce(objective, ExecutionControl.Never) ?: continue
                produced[name] = produced.getValue(name) + 1
                assertIs<Verification.Accepted<*, *>>(
                    verifier.check(Candidate(proposal, Unit), ExecutionControl.Never),
                    "$name proposed an assignment the composed model refuses",
                )
            }
        }
        assertTrue(produced.values.all { it > 0 }, "a producer seeded nothing to verify: $produced")
    }

    @Test
    fun `pinned leaves should obey the session inert relation checks`() {
        val providers = FactorProjectionProviders.Empty.withPropagation(
            PropagationProjectionProvider {
                PropagationProjection(
                    PropagationCapability.INERT,
                    AssignmentCheckCapability.SOURCE_CERTIFICATION,
                    "Original source certification enforces the clause.",
                ) { NoPropagator }
            },
        )
        val problem = Problem(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2)))).bake(providers)
        for ((first, admitted) in listOf(false to false, true to true)) {
            val session = PropagationSession(problem, ExecutionControl.Never)
            session.pinBool(0, first)
            session.pinBool(1, false)

            val leaf = pinnedDiscreteLeaf(session)

            assertEquals(admitted, leaf != null)
        }
    }
}
