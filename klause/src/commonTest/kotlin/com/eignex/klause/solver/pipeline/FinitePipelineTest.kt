package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.Table
import com.eignex.klause.formats.flatzinc.flatZincSemantics
import com.eignex.klause.formats.json.ProblemJson
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.RelaxationProjectionProvider
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveEmphasis
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.presolve.presolvedModelSignature
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.NoPropagator
import com.eignex.klause.propagation.PropagationProjection
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.baked
import com.eignex.klause.solver.AssignmentCheckCapability
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.PropagationCapability
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolvePreparationStage
import com.eignex.klause.solver.result.hasActivity
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class FinitePipelineTest {
    @Test
    fun `finite preparation should exclude stated values outside the model bounds`() {
        val source = ProblemJson.default.decodeFromString(
            """{"ints":[{"lower":1,"upper":1,"values":[[0,1]]}]}""",
        )

        val prepared = FinitePipeline.prepare(FinitePipelineRequest(
            source, FiniteEngine.BACKTRACK, solutionSetSensitive = true,
        ))
        val values = BacktrackSolver(prepared.executableProblem()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { prepared.reconstruct(it).ints.single() }.toList()

        assertEquals(listOf(1L), values)
    }

    @Test
    fun `covering preparation should reach every source solution once under every requested reduction`() {
        val source = Problem(2, 4, Array(4) { IntDomain(0, 2) }, arrayOf(
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 2L),
            Linear(longArrayOf(1, 1), intArrayOf(2, 3), LinearOp.LE, 3L),
            Linear.implied(Lit.make(0, true), longArrayOf(1), intArrayOf(1), LinearOp.LE, 1L),
            Linear.implied(Lit.make(1, true), longArrayOf(1), intArrayOf(2), LinearOp.GE, 1L),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
        ))
        fun solutions(problem: BakedProblem, lift: (Sample) -> Sample) =
            BacktrackSolver(problem).enumerate(BacktrackParams(randomSeed = 0L))
                .map { lift(it).let { point -> point.ints.toList() to point.bools.toList() } }.toList()

        val prepared = FinitePipeline.prepare(FinitePipelineRequest(
            source, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig(
                PresolveEmphasis.DEFAULT, PresolvePass.entries.associateWith { true },
            ), explicitPresolveConfig = true, solutionCoverage = true,
        ))

        val reached = solutions(prepared.executableProblem(), prepared.reconstruct)
        assertTrue(prepared.problem.numFactors < source.numFactors)
        assertEquals(solutions(source.bake()) { it }.toSet(), reached.toSet())
        assertEquals(reached.distinct().size, reached.size)
    }

    @Test
    fun `integer optimization should admit symmetry under a positive tolerance`() {
        for (semantics in listOf(flatZincSemantics, mpsSemantics)) {
            val source = Problem(
                0, 3, Array(3) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 1, 2))),
                semantics = semantics.resolve(),
            )

            val prepared = FinitePipeline.prepare(FinitePipelineRequest(
                source, FiniteEngine.BACKTRACK, LinearObjective(intCoefficients = longArrayOf(1, 1, 1)),
            ))

            assertTrue("objective-symmetry" in assertNotNull(prepared.presolve).passes)
            assertTrue(prepared.problem.factors.any { it is SymmetryHandling })
        }
    }

    @Test
    fun `complete optimization should automatically consume objective symmetry`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 1, 2))))
        val objective = LinearObjective(intCoefficients = longArrayOf(-2, -2, -2), constant = 7)

        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.BACKTRACK)) {
            val prepared = FinitePipeline.prepare(FinitePipelineRequest(source, engine, objective))
            val representatives = BacktrackSolver(prepared.executableProblem())
                .enumerate(BacktrackParams(randomSeed = 0L)).toList()

            assertTrue(prepared.problem.factors.any { it is SymmetryHandling }, engine.id)
            assertEquals(setOf(-5L, -3L, -1L, 1L), representatives.map {
                objective.evaluateLong(prepared.reconstruct(it))
            }.toSet())
            assertEquals(4, representatives.size)
        }
    }

    @Test
    fun `incomplete routes should retain objective permutations`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 1, 2))))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))

        for (engine in listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED, FiniteEngine.ALNS)) {
            val prepared = FinitePipeline.prepare(FinitePipelineRequest(source, engine, objective))

            assertTrue(prepared.problem.factors.none { it is SymmetryHandling }, engine.id)
            assertEquals(24, BacktrackSolver(prepared.executableProblem()).enumerate(BacktrackParams(randomSeed = 0L))
                .count())
        }
    }

    @Test
    fun `incomplete routes should apply an explicitly requested objective symmetry`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 1, 2))))
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val config = PresolveConfig.parse("default,+objective-symmetry")

        for (engine in listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED, FiniteEngine.ALNS)) {
            val prepared = FinitePipeline.prepare(FinitePipelineRequest(
                source, engine, objective, config, explicitPresolveConfig = true,
            ))

            assertTrue(prepared.problem.factors.any { it is SymmetryHandling }, engine.id)
            assertEquals(4, BacktrackSolver(prepared.executableProblem()).enumerate(BacktrackParams(randomSeed = 0L))
                .count())
        }
    }

    @Test
    fun `solution sensitive optimization should retain every source assignment`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 3) }, listOf(AllDifferent(intArrayOf(0, 1, 2))))

        val prepared = FinitePipeline.prepare(FinitePipelineRequest(
            source, FiniteEngine.BACKTRACK, LinearObjective(intCoefficients = longArrayOf(1, 1, 1)),
            solutionSetSensitive = true,
        ))

        assertEquals(24, BacktrackSolver(prepared.executableProblem()).enumerate(BacktrackParams(randomSeed = 0L))
            .count())
    }

    @Test
    fun `disabled source templates should leave presolve LP solving active`() {
        val source = Problem(0, 4, Array(4) { IntDomain(0, 10) }, arrayOf<Factor>(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 3),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 3),
        ))

        val result = FinitePipeline.prepare(FinitePipelineRequest(
            source, FiniteEngine.BACKTRACK,
            objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1)),
            presolveConfig = PresolveConfig.parse("off,+lp-harvest"),
            sourcePreparation = LpSourcePreparation.DISABLED,
        ))

        val stats = assertNotNull(result.presolve).lpStats
        assertTrue(stats.rootPasses.sum > 0.0)
        assertTrue(stats.phases.keys.none { it.startsWith("TEMPLATE_PREPARATION_") })
        assertTrue(stats.phases.filterKeys { it.startsWith("TEMPLATE_ASSEMBLY_") }.values
            .all { phase -> phase.outcomes.values.all { it == 0L } })
    }

    @Test
    fun `completed root SAC refutations should survive finite projection and optional stops`() {
        val source = Problem(
            0, 3, Array(3) { IntDomain(0, 1) },
            listOf(
                Table(intArrayOf(0, 1), longArrayOf(0, 1, 1, 0)),
                Table(intArrayOf(1, 2), longArrayOf(0, 1, 1, 0)),
                Table(intArrayOf(2, 0), longArrayOf(0, 1, 1, 0)),
            ),
        )
        val specs = listOf(
            "default", "off,+probe-int-holes", "off,+probe-int-holes,+strengthen", "default,+probe-int-holes",
        )
        for (spec in specs) {
            for (stopAfterRefutation in listOf(false, true)) {
                val budget = PresolveBudget(Long.MAX_VALUE)
                val token = ExecutionControl {
                    stopAfterRefutation && budget.invocations.any { it.outcome == PresolveInvocationOutcome.REFUTED }
                }

                val preparation = FinitePipeline.prepare(
                    FinitePipelineRequest(
                        source, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.parse(spec),
                        cancellation = token, solveCancellation = ExecutionControl.Never, presolveBudget = budget,
                    ),
                )

                assertTrue(assertNotNull(preparation.presolve).infeasible, spec)
                assertIs<PropagationResult.Unsat>(preparation.executableProblem().baked)
                assertTrue(budget.invocations.any { it.outcome == PresolveInvocationOutcome.REFUTED })
                assertTrue(budget.preparationStages.none { it.stage == PresolvePreparationStage.ENGINE_BAKE })
            }
        }
    }

    @Test
    fun `interrupted root SAC should leave finite preparation indeterminate`() {
        val source = Problem(
            0, 3, Array(3) { IntDomain(0, 1) },
            listOf(
                Table(intArrayOf(0, 1), longArrayOf(0, 1, 1, 0)),
                Table(intArrayOf(1, 2), longArrayOf(0, 1, 1, 0)),
                Table(intArrayOf(2, 0), longArrayOf(0, 1, 1, 0)),
            ),
        )
        for (spec in listOf("default", "off,+probe-int-holes")) {
            val budget = PresolveBudget(Long.MAX_VALUE)

            val preparation = FinitePipeline.prepare(
                FinitePipelineRequest(
                    source, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.parse(spec),
                    cancellation = ExecutionControl { budget.probeCalls > 0L }, solveCancellation =
                    ExecutionControl.Never,
                    presolveBudget = budget,
                ),
            )

            assertFalse(assertNotNull(preparation.presolve).infeasible)
            assertIs<PropagationResult.Implied>(preparation.executableProblem().baked)
            assertTrue(budget.invocations.any { it.outcome == PresolveInvocationOutcome.INTERRUPTED })
        }
    }

    @Test
    fun `the engine bake should report containing work after the elective allowance is spent`() {
        val problem = Problem(
            0, 2, Array(2) { IntDomain(0, 5) },
            arrayOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1)),
        )
        val budget = PresolveBudget(0L)

        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(
                problem, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.NONE,
                cancellation = budget.orSpent(ExecutionControl.Never), solveCancellation = ExecutionControl.Never,
                presolveBudget = budget,
            ),
        )

        val effort = assertNotNull(assertNotNull(preparation.presolve).effort)
        val bake = effort.preparationStages.single { it.stage == PresolvePreparationStage.ENGINE_BAKE }
        assertEquals(0L, effort.work)
        assertEquals(PresolveInvocationOutcome.COMPLETE, bake.outcome)
        assertEquals(0L, bake.work)
        assertTrue(bake.nativeWork > 0L)
        assertTrue(effort.invocations.isEmpty())
    }

    @Test
    fun `an auxiliary engine bake should decline when root construction cannot fit`() {
        val problem = Problem(1, 0, emptyArray(), emptyList())
        val budget = PresolveBudget(50L)
        val token = budget.orSpent(ExecutionControl.Never)

        val prepared = FinitePipeline.prepare(
            FinitePipelineRequest(
                problem, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.NONE,
                solveCancellation = token, presolveBudget = budget,
            ),
            optionalEngineBake = true,
        )

        assertNull(prepared.executionPlan)
    }

    @Test
    fun `unchanged finite preparation should retain completed empty analysis effort`() {
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2, 4))))
        val budget = PresolveBudget(Long.MAX_VALUE)

        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(
                problem, FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.parse("off,+strengthen"),
                presolveBudget = budget,
            ),
        )

        val stats = assertNotNull(preparation.presolve)
        val effort = assertNotNull(stats.effort)
        assertTrue(stats.passes.isEmpty())
        assertFalse(stats.lpStats.hasActivity())
        assertTrue(effort.invocations.isNotEmpty())
        assertTrue(effort.invocations.all { it.outcome == PresolveInvocationOutcome.COMPLETE_MISS })
        assertEquals(
            setOf(PresolveLane.SOURCE, PresolveLane.FINITE), effort.invocations.map { it.lane }.toSet(),
        )
        assertEquals(budget.spent(), effort.work)
    }

    @Test
    fun `unchanged finite preparation should retain interrupted empty analysis effort`() {
        val problem = Problem(3, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2, 4))))
        val budget = PresolveBudget(1L)

        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(
                problem, FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.parse("off,+strengthen"),
                cancellation = budget.orSpent(ExecutionControl.Never),
                solveCancellation = ExecutionControl.Never,
                presolveBudget = budget,
            ),
        )

        val stats = assertNotNull(preparation.presolve)
        val effort = assertNotNull(stats.effort)
        assertTrue(stats.passes.isEmpty())
        assertFalse(stats.lpStats.hasActivity())
        assertEquals(PresolveInvocationOutcome.INTERRUPTED, effort.invocations.single().outcome)
        assertEquals(budget.spent(), effort.work)
    }

    @Test
    fun `prebake LP reasoning should use the selected relaxation rows`() {
        val span = 1L shl 40
        val source = Problem(
            0,
            2,
            Array(2) { IntDomain(0, span) },
            arrayOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 2)),
        )
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider {
                PropagationProjection(
                    PropagationCapability.INERT,
                    AssignmentCheckCapability.SOURCE_CERTIFICATION,
                    "The original source is checked at complete points.",
                ) { NoPropagator }
            },
            relaxation = RelaxationProjectionProvider { null },
        )
        val plan = source.prepareExecutionPlan(providers, preferFinite = true)

        val prepared = FinitePipeline.prepare(
            FinitePipelineRequest(
                source,
                FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.NONE,
                preparedPlan = plan,
            ),
        ).executableProblem()

        assertEquals(IntDomain(0, span), prepared.rootIntDomain(0))
        assertEquals(IntDomain(0, span), prepared.rootIntDomain(1))
    }

    @Test
    fun `finite preparation should keep selected deduction through the deferred bake`() {
        val source = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 2)),
            arrayOf(Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 1)),
        )
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider {
                PropagationProjection(
                    PropagationCapability.INERT,
                    AssignmentCheckCapability.SOURCE_CERTIFICATION,
                    "The source row is checked at a complete point.",
                ) { NoPropagator }
            },
        )
        val plan = source.prepareExecutionPlan(providers, preferFinite = true)

        val prepared = FinitePipeline.prepare(
            FinitePipelineRequest(
                source,
                FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.NONE,
                preparedPlan = plan,
            ),
        ).executableProblem()

        assertEquals(IntDomain(0, 2), prepared.rootIntDomain(0))
        assertEquals(setOf(1L, 2L), BacktrackSolver(prepared).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(0) }.toSet())
    }

    @Test
    fun `a source presolve rewrite should select deduction for its rewritten factor`() {
        val row = Linear(intArrayOf(2), intArrayOf(0), LinearOp.GE, 2)
        val source = Problem(0, 1, arrayOf(IntDomain(0, 2)), arrayOf(row))
        val providers = FactorProjectionProviders(
            propagation = PropagationProjectionProvider { factor ->
                if (factor !== row) {
                    BuiltInPropagationProjectionProvider.select(factor)
                } else {
                    PropagationProjection(
                        PropagationCapability.INERT,
                        AssignmentCheckCapability.SOURCE_CERTIFICATION,
                        "The original source row is checked at a complete point.",
                    ) { NoPropagator }
                }
            },
        )
        val plan = source.prepareExecutionPlan(providers, preferFinite = true)

        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(
                source,
                FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.parse("strengthen"),
                explicitPresolveConfig = true,
                preparedPlan = plan,
            ),
        )
        val prepared = preparation.executableProblem()

        assertEquals(IntDomain(1, 2), prepared.rootIntDomain(0))
        assertEquals(setOf(1L, 2L), BacktrackSolver(prepared).enumerate(BacktrackParams(randomSeed = 0L))
            .map { it.intValue(0) }.toSet())
        val execution = assertNotNull(preparation.executionPlan)
        assertSame(source, execution.originalSource)
        assertSame(prepared, execution.model)
        assertSame(providers, assertNotNull(execution.factorProjections).providers)
    }

    @Test
    fun `an unbounded leaf ray should survive presolve as a source model verdict`() {
        // y = x + 1 is eliminated by presolve; x in [0,3], r >= 0 with x - r <= 1 lets minimizing -r descend for ever.
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 5)),
            factors = arrayOf<Factor>(
                Linear(longArrayOf(1L, -1L), intArrayOf(1, 0), LinearOp.EQ, 1L),
                Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), LinearOp.LE, 1L),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.BACKTRACK)) {
            val result = FinitePipeline.solve(
                FiniteSolveRequest(
                    shape = FiniteSolveShape(problem, true, false, null, objective, null, null),
                    engine = engine, presolveConfig = PresolveConfig.DEFAULT, explicitPresolveConfig = true,
                    solutionSetSensitive = false, cancellation = ExecutionControl.Never, presolveBudget = null,
                    cores = 1, engineParams = emptyList(), randomSeed = 1L, defaultArms = 1, lpConfig = LpConfig(),
                    zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget = null,
                    solveBudgetMillis = null, allSolutions = false, solutionCap = null,
                    deadlineExceeded = { false }, onEvent = null, onPortfolioEvent = null,
                ),
                FiniteSolveCallbacks(onSample = {}, onImprovement = {}),
            )

            val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
            assertTrue(assertNotNull(result.preparation.presolve).constraintsRemoved > 0)
            assertEquals(FiniteSolveVerdict.UNBOUNDED, outcome.verdict, "$engine")
            assertTrue(assertNotNull(outcome.unboundedDirection).single().signum() > 0)
            val sample = assertNotNull(outcome.bestSample)
            assertEquals(sample.ints[0] + 1L, sample.ints[1])
        }
    }

    @Test
    fun `prebake strengthening should short circuit a wide model on solve cancellation`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(
                longArrayOf(0, 0),
                longArrayOf(1_000_000_000, 1_000_000_000),
                null,
                null,
            ),
            factors = arrayOf<Factor>(
                Linear(longArrayOf(2, 4), intArrayOf(0, 1), LinearOp.EQ, 3),
            ),
        )
        var cancellationPolls = 0

        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(
                problem = problem,
                engine = FiniteEngine.BACKTRACK,
                cancellation = ExecutionControl {
                    cancellationPolls++
                    false
                },
            ),
        )

        assertTrue(preparation.presolve?.infeasible == true)
        assertSame(problem, preparation.problem)
        assertFalse(preparation.problem is BakedProblem)
        assertFailsWith<IllegalArgumentException> { preparation.executableProblem() }
        assertTrue(cancellationPolls > 0)
    }

    @Test
    fun `finite preparation should sign the engine model after a deferred bake`() {
        val problem = binaryDisjunction()
        val spent = PresolveBudget(0L)

        val prepared = FinitePipeline.prepare(
            FinitePipelineRequest(
                problem = problem,
                engine = FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.NONE,
                cancellation = spent.orSpent(ExecutionControl.Never),
                solveCancellation = ExecutionControl.Never,
                presolveBudget = spent,
            ),
        )

        val expected = presolvedModelSignature(prepared.executableProblem(), prepared.objective)
        assertEquals(expected, assertNotNull(prepared.presolve).modelSignature)
    }

    @Test
    fun `a spent presolve allowance should still hand the engine a fully baked model`() {
        val problem = Problem(
            numBoolVars = 0,
            intBounds = IntBounds.fromModelBounds(longArrayOf(0, 0), longArrayOf(5, 5), null, null),
            factors = arrayOf<Factor>(Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1)),
        )
        val spent = PresolveBudget(0L)

        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(
                problem = problem,
                engine = FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.NONE,
                cancellation = spent.orSpent(ExecutionControl.Never),
                solveCancellation = ExecutionControl.Never,
                presolveBudget = spent,
            ),
        )

        assertEquals(1L, preparation.executableProblem().rootIntDomain(0).max)
    }

    @Test
    fun `automatic preparation should keep a comparison disjunction over 0-1 columns in the Boolean lane`() {
        val preparation = FinitePipeline.prepare(FinitePipelineRequest(binaryDisjunction(), FiniteEngine.BACKTRACK))

        val prepared = preparation.executableProblem()
        val integerRows = prepared.factors.filter { it is ComparisonClause || it is Linear }
        assertTrue(integerRows.isEmpty(), "$integerRows")
    }

    @Test
    fun `explicit comparison folding should fold a disjunction over 0-1 columns`() {
        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(
                binaryDisjunction(), FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.parse("default,+comparison-clause"), explicitPresolveConfig = true,
            ),
        )

        assertTrue(preparation.executableProblem().factors.any { it is ComparisonClause })
    }

    @Test
    fun `a kept 0-1 comparison disjunction should reconstruct source indicator values`() {
        val preparation = FinitePipeline.prepare(FinitePipelineRequest(binaryDisjunction(), FiniteEngine.BACKTRACK))

        val samples = BacktrackSolver(preparation.executableProblem()).enumerate(BacktrackParams(randomSeed = 0L))
            .map(preparation.reconstruct).toList()

        assertTrue(samples.isNotEmpty())
        for (sample in samples) {
            val (x0, x1) = sample.ints
            assertEquals(x0 >= 1L, sample.bools[0])
            assertEquals(x1 >= 1L, sample.bools[1])
            assertTrue(sample.bools[0] || sample.bools[1])
            assertTrue(x0 + x1 <= 1L)
        }
    }

    private fun binaryDisjunction() = Problem(
        numBoolVars = 2,
        numIntVars = 2,
        intDomains = Array(2) { IntDomain(0, 1) },
        factors = arrayOf<Factor>(
            Linear.reified(Lit.make(0, true), intArrayOf(1), intArrayOf(0), LinearOp.GE, 1),
            Linear.reified(Lit.make(1, true), intArrayOf(1), intArrayOf(1), LinearOp.GE, 1),
            Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
        ),
    )

    @Test
    fun `reconstruction should recover an affine eliminated variable`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 3), IntDomain(0, 10)),
            factors = arrayOf<Factor>(Linear(intArrayOf(-2, 1), intArrayOf(0, 1), LinearOp.EQ, 1)),
        ).bake()

        val preparation = FinitePipeline.prepare(
            FinitePipelineRequest(problem, FiniteEngine.BACKTRACK),
        )

        assertTrue(preparation.problem.factors.isEmpty())
        val reconstructed = (0L..3L).map { x ->
            val sample = preparation.reconstruct(Sample(BooleanArray(0), longArrayOf(x, 0)))
            assertTrue(sample.ints[0] in 0L..3L)
            assertTrue(sample.ints[1] in 0L..10L)
            assertEquals(1L, sample.ints[1] - 2L * sample.ints[0])
            sample.ints.toList()
        }.toSet()
        val declaredSolutions = (0L..3L).flatMap { x ->
            (0L..10L).filter { y -> y - 2L * x == 1L }.map { y -> listOf(x, y) }
        }.toSet()
        assertEquals(declaredSolutions, reconstructed)
    }

    @Test
    fun `harvesting should leave the model at the presolve fixpoint`() {
        val config = PresolveConfig.parse("default,+lp-harvest")
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 4,
            intDomains = arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3)),
            factors = arrayOf<Factor>(
                Linear(intArrayOf(1, -1, -1, -1), intArrayOf(3, 0, 1, 2), LinearOp.GE, 0),
                Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
                Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
                Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
            ),
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 0L, 1L))

        val once = FinitePipeline.prepare(
            FinitePipelineRequest(problem, FiniteEngine.BACKTRACK, objective, config),
        )
        assertTrue(once.problem.finiteIntDomain(3).min >= 2)

        val again = FinitePipeline.prepare(
            FinitePipelineRequest(once.problem, FiniteEngine.BACKTRACK, objective, config),
        )
        assertSame(once.problem, again.problem)
    }

    @Test
    fun `default presolve on mixed boolean-integer rows should retain finite propagation support`() {
        val mixed = Linear.exact(
            intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofIntVar(0), Term.ofIntVar(1)),
            listOf(BigFraction.ofLong(2), BigFraction.ofLong(2), BigFraction.ofLong(2)),
            LinearOp.LE,
            BigFraction.ofLong(5),
        )
        val link = Linear(intArrayOf(1, -1), intArrayOf(0, 1), LinearOp.EQ, 0)
        val source = Problem(
            numBoolVars = 1,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 2), IntDomain(0, 2)),
            factors = arrayOf<Factor>(mixed, link),
        )

        val prepared = FinitePipeline.prepare(
            FinitePipelineRequest(
                source,
                FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.DEFAULT,
                solutionSetSensitive = true,
            ),
        )
        val solutions = BacktrackSolver(prepared.executableProblem()).enumerate(BacktrackParams(randomSeed = 0L))
            .map { prepared.reconstruct(it) }
            .map { Triple(it.bools[0], it.ints[0], it.ints[1]) }
            .toSet()

        val expected = buildSet {
            for (b in listOf(false, true)) {
                for (x in 0L..2L) {
                    val lhs = (if (b) 2L else 0L) + 4L * x
                    if (lhs <= 5L) add(Triple(b, x, x))
                }
            }
        }
        assertEquals(expected, solutions)
    }

    @Test
    fun `finite preparation should skip root bake when a provider rejects a rewritten factor`() {
        val source = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 1)),
            factors = arrayOf<Factor>(
                Linear(intArrayOf(1), intArrayOf(0), LinearOp.EQ, 1),
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
            ),
        )
        val rejectClauses = FactorProjectionProviders(
            propagation = PropagationProjectionProvider { factor ->
                if (factor is Clause) null else BuiltInPropagationProjectionProvider.select(factor)
            },
        )
        val plan = source.prepareExecutionPlan(rejectClauses, preferFinite = true)

        val prepared = FinitePipeline.prepare(
            FinitePipelineRequest(
                source,
                FiniteEngine.BACKTRACK,
                presolveConfig = PresolveConfig.DEFAULT,
                preparedPlan = plan,
            ),
        )
        val presolveOutcome = PresolvePipeline.run(
            PresolvePipeline.prepareSource(source, PresolveConfig.DEFAULT, finiteLane = true),
            linearObjective = null,
            config = PresolveConfig.DEFAULT,
            solutionSetSensitive = false,
            projections = rejectClauses.prepare(source),
        )

        assertFalse(assertNotNull(prepared.executionPlan).capabilities.admission(
            FiniteEngine.BACKTRACK, ExecutionOperation.SATISFY,
        ).runnable)
        assertFalse(prepared.problem is BakedProblem)
        assertFalse(presolveOutcome.problem is BakedProblem)
    }
}
