package com.eignex.klause.lp.backtrack

import com.eignex.klause.backtrack.BacktrackOptimizationRequest
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRootHost
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.ExactLpCertifier
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpBoundingTuning
import com.eignex.klause.lp.bounding.LpEffort
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.relaxation.LpGlobalRow
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.SingleIntObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LpRootStepTest {
    @Test
    fun `the root step should raise the bound of a mixed model to its integer optimum`() = withEngine { engine ->
        assertNotNull(LpRootStep.open(engine, ExecutionControl.Never)).use {
            it.advance(ExecutionControl.Never, null) { point -> point }
        }

        val bound = assertNotNull(engine.continuedRootLowerBound)
        assertTrue(bound > 2.9 && bound < 3.1, "bound $bound")
    }

    @Test
    fun `the root step should propose a point with the continuous values of its LP`() = withEngine { engine ->
        val found = assertNotNull(LpRootStep.open(engine, ExecutionControl.Never)).use {
            it.advance(ExecutionControl.Never, null) { point -> point }
        }

        val point = assertNotNull(found)
        assertEquals(1, point.numRealVars)
        assertTrue(point.intValue(0) + point.approximateRealValue(0) >= 2.5 - 1e-6)
    }

    @Test
    fun `the root step should reach the same bound over slices that end inside it`() = withEngine { engine ->
        var slices = 0
        assertNotNull(LpRootStep.open(engine, ExecutionControl.Never)).use {
            while (it.pending && slices < 1_000) {
                slices++
                var polls = 0
                val limit = slices
                it.advance(ExecutionControl { ++polls > limit }, null) { point: Sample -> point }
            }
        }

        assertTrue(slices > 1, "one slice finished the step")
        val bound = assertNotNull(engine.continuedRootLowerBound)
        assertTrue(bound > 2.9 && bound < 3.1, "bound $bound")
    }

    @Test
    fun `the root step should refute a model whose relaxation admits no point`() {
        val pair = { a: Int, b: Int ->
            Linear(intArrayOf(a, b), doubleArrayOf(1.0, 1.0), intArrayOf(), doubleArrayOf(), LinearOp.GE, 1.0)
        }
        val problem = realProblem(
            pair(0, 1), pair(1, 2), pair(0, 2),
            Linear(
                intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 1.0,
            ),
            intDomains = Array(3) { IntDomain(0, 1) },
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(0.25),
        )

        engine(problem, LinearObjective(intCoefficients = longArrayOf(1, 1, 1), realCoefficients = doubleArrayOf(0.0)))
            .use { engine ->
                assertNotNull(LpRootStep.open(engine, ExecutionControl.Never)).use {
                    it.advance(ExecutionControl.Never, null) { point -> point }

                    assertTrue(it.refuted)
                }
            }
    }

    @Test
    fun `a finished root step should complete a proposal with the values of its LP`() = withEngine { engine ->
        assertNotNull(LpRootStep.open(engine, ExecutionControl.Never)).use {
            it.advance(ExecutionControl.Never, null) { null }

            val proposal = Sample(BooleanArray(0), longArrayOf(1))
            val completed = assertNotNull(it.completeReals(proposal, ExecutionControl.Never))

            assertEquals(1.5, completed.approximateRealValue(0), 1e-6)
        }
    }

    @Test
    fun `a deferred root step should pause after separation and dive on the next slice`() = withEngine { engine ->
        assertNotNull(LpRootStep.open(engine, ExecutionControl.Never)).use { step ->
            assertNull(step.advance(ExecutionControl.Never, null, deferDive = true) { point -> point })
            assertTrue(step.pending)
            val bound = assertNotNull(engine.continuedRootLowerBound)
            assertTrue(bound > 2.9 && bound < 3.1, "bound $bound")

            val found = assertNotNull(step.advance(ExecutionControl.Never, null, deferDive = true) { point -> point })
            assertFalse(step.pending)
            assertTrue(found.intValue(0) + found.approximateRealValue(0) >= 2.5 - 1e-6)
        }
    }

    @Test
    fun `lp tree root primal should run post dive heuristics when the dive finds no incumbent`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray()).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val sink = SolveStatsSink("lp-tree-post-dive")
        val session = PropagationSession(problem, ExecutionControl.Never)
        val params = BacktrackParams(
            relaxation = LpBacktrackConfig(lpPlan = LpPlan(bounding = true, cuts = true, probe = true)),
        )
        val tuning = LpTuning(bounding = LpBoundingTuning(ladderFloor = LpEffort.BOUND))
        val host = object : BacktrackRootHost {
            override val session = session
            override val singleObjective: SingleIntObjective? = null
            override val decisionLimit = 100L
            override var provedRootBound = Double.NEGATIVE_INFINITY
            override fun noteProvedRootBound(bound: Double) {
                if (bound > provedRootBound) provedRootBound = bound
            }
            override fun acceptPrimalProposal(
                proposal: Sample,
                token: ExecutionControl,
                onDecline: (String) -> Unit,
            ): MinimizeResult.WithSample? = if (proposal.intValue(0) == 1L) {
                MinimizeResult.BestFound(proposal, 1.0, TerminationReason.BudgetExhausted, sink.snapshot())
            } else {
                onDecline("NON_IMPROVING")
                null
            }
            override fun pooledInitial(): Sample? = null
            override fun solveCancelled(): Boolean = false
            override fun linearDomainLowerBound(): Double? = null
        }
        val request = BacktrackOptimizationRequest(
            problem = problem,
            objective = objective,
            params = params,
            pureContinuousLeaf = false,
            pausable = false,
            scopedSearch = false,
            sink = sink,
            tuning = BacktrackTuning.DEFAULT,
            sharedRootLpPoint = null,
            nodeWorkAllowance = { null },
            rootWorkAllowance = { null },
        )
        try {
            LpOptimizationRelaxation(request, LpSolveContext(numericalDeductions = true), tuning).use { relaxation ->
                relaxation.preparation().forEach { }
                val result = relaxation.root.runPrimal(host)
                assertEquals(1L, assertNotNull(result.incumbent).sample.intValue(0))
            }
        } finally {
            session.releaseRetainedState()
        }
    }

    @Test
    fun `the root step should open in exact mode for an lp tree and publish root bounds`() {
        val problem = Problem.of(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            factors = listOf(Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.GE, 5)),
        )
        val params = LpParams(lpPlan = LpPlan(bounding = true, cuts = true))
            .withTuning(LpTuning(bounding = LpBoundingTuning(ladderFloor = LpEffort.BOUND)))
        val context = LpSolveContext(numericalDeductions = false)
        LpEngine(
            problem, LinearObjective(intCoefficients = longArrayOf(1, 1)), params, SolveStatsSink("exact-root-step"),
            context,
            exactCertifier = ExactLpCertifier(context),
        ).use { engine ->
            val bounds = ArrayList<Double>()
            assertNotNull(LpRootStep.open(engine, ExecutionControl.Never)).use {
                it.advance(ExecutionControl.Never, null, onBound = { b -> bounds.add(b) }) { point -> point }
            }
            assertTrue(bounds.isNotEmpty())
            val bound = assertNotNull(engine.continuedRootLowerBound)
            assertTrue(bound > 2.9 && bound < 3.1, "bound $bound")
            for (row in engine.lpRelaxer?.globalRows.orEmpty()) assertNotNull(row.longCoefficients)
        }
    }

    @Test
    fun `lp global row should reject oversized integer coefficients in exact only mode`() {
        val builder = LpBuilder()
        val col = builder.addVar(0, 10, cost = 1L)
        val relaxation = LpRelaxation(
            builder.build(Sense.MINIMIZE), intArrayOf(0), booleanArrayOf(false), 0L, intArrayOf(col), IntArray(0),
        )
        val oversized = ExactLpRowTerms.fromColumns(intArrayOf(col)) { ExactLpNumber.of(1000L) }
        val bounded = ExactLpRowTerms.fromColumns(intArrayOf(col)) { ExactLpNumber.of(50L) }

        assertNull(LpGlobalRow.of(oversized, ExactLpNumber.of(10L), relaxation, exactOnly = true, maxIntCoeff = 100L))
        val accepted = assertNotNull(
            LpGlobalRow.of(bounded, ExactLpNumber.of(10L), relaxation, exactOnly = true, maxIntCoeff = 100L),
        )
        assertEquals(listOf(50L), accepted.longCoefficients?.toList())
        assertEquals(10L, accepted.longRhs)
    }

    @Test
    fun `the feasibility pump should reuse the root step and restore its objective for real completion`() {
        val pair = { a: Int, b: Int ->
            Linear(intArrayOf(a, b), doubleArrayOf(1.0, 1.0), intArrayOf(), doubleArrayOf(), LinearOp.GE, 1.0)
        }
        val problem = realProblem(
            pair(0, 1), pair(1, 2), pair(0, 2),
            Linear(
                intArrayOf(0, 1, 2), doubleArrayOf(1.0, 1.0, 1.0), intArrayOf(0), doubleArrayOf(-1.0), LinearOp.LE, 1.5,
            ),
            intDomains = Array(3) { IntDomain(0, 1) },
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1), realCoefficients = doubleArrayOf(10.0))
        val sink = SolveStatsSink(backend = "root-step-pump")
        LpEngine(
            problem, objective, LpParams(lpPlan = LpPlan(bounding = true, cuts = true, probe = true)), sink,
            LpSolveContext(numericalDeductions = true),
        ).use { engine ->
            assertNotNull(LpRootStep.open(engine, ExecutionControl.Never)).use { step ->
                step.advance(ExecutionControl.Never, null) { null }
                val warmHitsBefore = sink.snapshot().lp.rootRoute.warmStartHits.sum
                var first: List<Long>? = null
                val found = RootFeasibilityPump(engine, objective, rootStep = step).use { pump ->
                    pump.advance(ExecutionControl.Never) { proposal ->
                        val completed = step.completeReals(proposal, ExecutionControl.Never) ?: return@advance null
                        if (first == null) {
                            first = completed.ints.toList()
                            null
                        } else if (completed.ints.toList() != first) {
                            completed
                        } else null
                    }
                }

                val sample = assertNotNull(found)
                assertTrue(sample.ints.sum() >= 2L)
                assertEquals(1, sample.numRealVars)
                assertEquals(0.5, sample.approximateRealValue(0), 1e-6)
                assertTrue(sink.snapshot().lp.rootRoute.warmStartHits.sum > warmHitsBefore)
            }
        }
    }

    @Test
    fun `the feasibility pump should stop after consecutive infeasible completions`() =
        withInfeasiblePump { engine, obj, _, step ->
            var proposals = 0
            val tuning = BacktrackTuning(pumpRounds = 10, pumpMaxConsecutiveInfeasible = 2)
            RootFeasibilityPump(engine, obj, tuning = tuning, rootStep = step).use { pump ->
                assertNull(pump.advance(ExecutionControl.Never) {
                    proposals++
                    step.completeReals(it, ExecutionControl.Never)
                })
                assertFalse(pump.pending)
            }
            assertEquals(2, proposals)
        }

    @Test
    fun `real completion should reuse live pump factors without warm start refactorization`() =
        withInfeasiblePump { engine, obj, sink, step ->
            var proposals = 0
            var completionRefactors = 0.0
            val tuning = BacktrackTuning(pumpRounds = 10, pumpMaxConsecutiveInfeasible = 3)
            RootFeasibilityPump(engine, obj, tuning = tuning, rootStep = step).use { pump ->
                pump.advance(ExecutionControl.Never) { proposal ->
                    proposals++
                    val before = sink.snapshot().lp.rootRoute.warmStartRefactorizations.sum
                    step.completeReals(proposal, ExecutionControl.Never).also {
                        if (proposals >= 2) {
                            completionRefactors += sink.snapshot().lp.rootRoute.warmStartRefactorizations.sum - before
                        }
                    }
                }
            }
            assertEquals(0.0, completionRefactors)
        }

    private fun withInfeasiblePump(block: (LpEngine, LinearObjective, SolveStatsSink, LpRootStep) -> Unit) {
        val problem = realProblem(
            Linear(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.5),
            Linear(intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), intArrayOf(1), doubleArrayOf(-1.0), LinearOp.LE, 0.5),
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0, 1), doubleArrayOf(1.0, 1.0), LinearOp.LE, 0.3),
            intDomains = Array(2) { IntDomain(0, 1) },
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(0.2, 0.2),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 2), realCoefficients = doubleArrayOf(1.0, 1.0))
        val sink = SolveStatsSink(backend = "pump-infeasible")
        LpEngine(
            problem, objective, LpParams(lpPlan = LpPlan(bounding = true, cuts = false, probe = true)), sink,
            LpSolveContext(numericalDeductions = true),
        ).use { engine ->
            assertNotNull(LpRootStep.open(engine, ExecutionControl.Never)).use { step ->
                step.advance(ExecutionControl.Never, null) { null }
                block(engine, objective, sink, step)
            }
        }
    }

    // Minimizes x + 3y over x + y >= 2.5 with x integer: the relaxation allows 2.5, the best point is x = 3.
    private fun withEngine(check: (LpEngine) -> Unit) {
        val problem = realProblem(
            Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.5),
            intDomains = arrayOf(IntDomain(0, 5)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        engine(
            problem,
            LinearObjective(intCoefficients = longArrayOf(1), realCoefficients = doubleArrayOf(3.0)),
        ).use(check)
    }

    private fun engine(problem: Problem, objective: LinearObjective) = LpEngine(
        problem,
        objective,
        LpParams(lpPlan = LpPlan(bounding = true, cuts = true)),
        SolveStatsSink(backend = "root-step"),
        LpSolveContext(numericalDeductions = true),
    )
}
