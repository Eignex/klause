package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.toBacktrackParams
import com.eignex.klause.backtrack.tolerantReals
import com.eignex.klause.boolProblem
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchGroup
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.ir.VariableSelection
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.PortfolioPlan
import com.eignex.klause.solver.pipeline.finite.PortfolioPlanRequest
import com.eignex.klause.solver.pipeline.finite.planPortfolio
import com.eignex.klause.solver.pipeline.finite.portfolioExecutor
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class PortfolioBuilderTest {
    private val continuous = realProblem(
        Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), LinearOp.GE, 2L),
        intDomains = arrayOf(IntDomain(0, 5)),
        realLower = doubleArrayOf(0.0),
        realUpper = doubleArrayOf(3.0),
    ).bake()

    private fun numericalFactory(problem: BakedProblem, scenario: PortfolioScenario): FinitePortfolioFactory =
        PortfolioBuilder.factories(problem, scenario, null, null, null, null, problemProfileOf(problem, false))
            .single()

    @Test
    fun `a native factory should guide its first descent from accepted canonical incumbents`() {
        val problem = boolProblem(8, Cardinality(IntArray(8) { Lit.make(it, true) }, min = 3, max = 8)).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(7L, 3L, 5L, 9L, 1L, 8L, 2L, 6L))
        val canonical = IncumbentExchange.minimizing<Sample>().apply {
            offer(Sample(BooleanArray(8) { it < 3 }, longArrayOf()), 15.0)
        }
        var reads = 0
        val recipe = BacktrackRecipe("guided") { _, onEvent ->
            BacktrackParams(
                randomSeed = 0L, variableSelector = InputOrder, valueSelector = SolutionGuided(IndomainMin),
                phaseSaving = true,
                relaxation = LpBacktrackConfig(
                    lpPlan = LpPlan(bounding = true, rootMaxWork = 1L, rootCutHarvest = false),
                ),
                onEvent = onEvent,
            )
        }
        val scenario = PortfolioScenario(1, 1, Kind.COP, EngineMix.BACKTRACK, btPool = listOf { recipe })
        val factory = PortfolioBuilder.factories(
            problem, scenario, objective, null, null, null, problemProfileOf(problem, true),
            acceptedIncumbents = IncumbentSource {
                reads++
                canonical.current()
            },
        ).single()
        val first = factory.materialize(0, 0L, null).use {
            it.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).first()
        }
        assertTrue(reads > 0)
        assertEquals(15.0, assertIs<MinimizeResult.WithSample>(first).objective)
    }

    @Test
    fun `automatic and early core admission should preserve ordinary roster while toggling early trial`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray()).bake()
        val objective = LinearObjective(longArrayOf(1, 2))
        val scenario = PortfolioScenario.sequential(Kind.COP)
        val baseline = PortfolioBuilder.build(problem, scenario, objective)
        val early = PortfolioBuilder.build(problem, scenario.copy(earlyCoreAdmission = true), objective)
        (baseline + early).useAll {
            assertEquals(baseline.map { it.label }, early.map { it.label })
            assertEquals(
                baseline.filter { it.label != "bt/core-guided" }.map { it.improvementOnly },
                early.filter { it.label != "bt/core-guided" }.map { it.improvementOnly },
            )
            assertTrue(baseline.any { it.family == ArmFamily.Backtrack && !it.improvementOnly })
            assertTrue(baseline.any { it.family == ArmFamily.LocalSearch && !it.improvementOnly })
            val ordinary = baseline.single { it.label == "bt/core-guided" }
            val candidate = early.single { it.label == "bt/core-guided" }
            assertTrue(ordinary.improvementOnly && !candidate.improvementOnly)
            assertTrue(ordinary.auxiliaryProof && candidate.auxiliaryProof)
            assertTrue(ordinary.retainInitialProofCoverage && candidate.retainInitialProofCoverage)
            assertTrue(!ordinary.earlyCoreTrial && candidate.earlyCoreTrial)
        }
    }

    @Test
    fun `source heuristic views should be skipped for backtrack only pools and fetched lazily for heuristic pools`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 2)), emptyArray()).bake()
        for ((engine, params) in listOf(FiniteEngine.BACKTRACK to emptyList(),
            FiniteEngine.MIXED to listOf("ls=0", "bt=1"))) {
            val plan = assertIs<PortfolioPlan.Execute>(
                FinitePipeline.planPortfolio(
                    PortfolioPlanRequest(engine, false, 1, params, 3, 1, LpConfig.OFF, null, null),
                ),
            )
            var views = 0
            val factories = PortfolioBuilder.factories(
                problem, plan.scenario, null, null, null, null, problemProfileOf(problem, false),
                sourceHints = {
                    views++
                    null
                },
            )
            assertTrue(factories.isNotEmpty() && factories.all { it.family == ArmFamily.Backtrack })
            assertEquals(0, views)
        }

        for ((engine, expected) in listOf(
            EngineMix.LOCAL_SEARCH to ExecutionStrategy.LOCAL_SEARCH,
            EngineMix.ALNS to ExecutionStrategy.ALNS,
        )) {
            var views = 0
            var selected = emptySet<ExecutionStrategy>()
            val factories = PortfolioBuilder.factories(
                problem, PortfolioScenario(1, 2, Kind.CSP, engine), null, null, null, null,
                problemProfileOf(problem, false), sourceHints = { s ->
                    views++
                    selected = s
                    null
                },
            )
            assertTrue(factories.isNotEmpty())
            assertEquals(setOf(expected), selected)
            assertEquals(1, views)
        }

        var deferredViews = 0
        val parallel = PortfolioBuilder.factories(
            problem, PortfolioScenario.parallel(4, Kind.COP), null, null, null, null,
            problemProfileOf(problem, true), sourceHints = {
                deferredViews++
                null
            },
        )
        assertEquals(0, deferredViews)
        parallel.first { it.family != ArmFamily.Backtrack }.materialize(0, 0L, null).close()
        assertEquals(1, deferredViews)
    }

    @Test
    fun `an annotated roster should give its source order initial admission`() {
        val annotation = SearchHints(
            listOf(
                SearchGroup(intArrayOf(), intArrayOf(0, 1, 2)),
                SearchGroup(intArrayOf(), intArrayOf(3), VariableSelection.InputOrder),
            ),
        ).toBacktrackParams(0, 4)
        val scenario = PortfolioScenario.sequential(Kind.COP).copy(annotationArm = annotation)
        val objective = LinearObjective(intCoefficients = longArrayOf(0L, 0L, 0L, 1L))
        for (subcircuit in listOf(false, true)) {
            val problem = intProblem(
                Circuit(intArrayOf(0, 1, 2), subcircuit = subcircuit),
                *Array(4) { IntDomain(0, if (it == 3) 1 else 2) },
            ).bake()
            val workers = PortfolioBuilder.build(problem, scenario, objective)
            workers.useAll {
                val generic = workers.single { it.label == "bt/annotation" }
                assertFalse(generic.improvementOnly)
                assertEquals(ArmFamily.Backtrack, generic.family)
                assertTrue(generic.permitsSourceProofs && generic.controlsObjectiveCutoff)
                assertNotNull(generic.sourceBinding)
                assertSame(workers.first().sharingInvocation, generic.sharingInvocation)
            }
        }
    }

    @Test
    fun `an annotated roster should attach standby lp only on multi core`() {
        val singleAnn = SearchHints(listOf(SearchGroup(intArrayOf(), intArrayOf(0), VariableSelection.InputOrder)))
            .toBacktrackParams(0, 1)
        val realObj = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val singleFactories = PortfolioBuilder.factories(
            continuous, PortfolioScenario.sequential(Kind.COP).copy(annotationArm = singleAnn),
            realObj, null, null, null, problemProfileOf(continuous, true),
        )
        val parallelFactories = PortfolioBuilder.factories(
            continuous, PortfolioScenario.parallel(4, Kind.COP).copy(annotationArm = singleAnn),
            realObj, null, null, null, problemProfileOf(continuous, true),
        )
        assertTrue(singleFactories.none { it.descriptor?.standbyForLp == true })
        assertTrue(parallelFactories.any { it.descriptor?.standbyForLp == true })
    }

    @Test
    fun `numerical heuristic workers should materialize exact witnesses`() {
        val problem = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0)).bake()
        for (engine in listOf(EngineMix.LOCAL_SEARCH, EngineMix.ALNS)) {
            val exactWorker =
                numericalFactory(problem, PortfolioScenario(1, 1, Kind.CSP, engine)).materialize(0, 3L, null)
            exactWorker.use {
                val result = it.solve(ExecutionControl.Never, maxInstructions = 10_000)
                assertFalse("exact-neighborhood" in it.label)
                assertNotNull(assertIs<SolveResult.Sat>(result).assignment.exactReals)
            }
        }
    }

    @Test
    fun `numerical heuristic workers should respect tolerance checks`() {
        val problem = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0)).bake()
        for (engine in listOf(EngineMix.LOCAL_SEARCH, EngineMix.ALNS)) {
            val tolerantScenario = PortfolioScenario(
                1, 1, Kind.CSP, engine, reportLsResiduals = true, reportLsPhaseTimes = true,
                toleranceCheck = { s -> s.reals.size == 1 && s.reals[0] in 0.0..1.0 },
            )
            val tolerantWorker = numericalFactory(problem, tolerantScenario).materialize(0, 3L, NodeBudget(10_000))
            tolerantWorker.use {
                val sample =
                    assertIs<SolveResult.Sat>(it.solve(ExecutionControl.Never, maxInstructions = 10_000)).assignment
                assertNull(sample.exactReals)
                assertTrue(sample.reals.single() in 0.0..1.0)
            }
        }
    }

    @Test
    fun `numerical heuristic workers should honor exhausted budgets before checking tolerance`() {
        val problem = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0)).bake()
        var checks = 0
        val exhausted = PortfolioScenario(1, 1, Kind.CSP, EngineMix.LOCAL_SEARCH, toleranceCheck = {
            checks++
            true
        })
        numericalFactory(problem, exhausted).materialize(0, 3L, NodeBudget(0)).use {
            assertIs<SolveResult.Unknown>(it.solve(ExecutionControl.Never, maxInstructions = 10_000))
            assertEquals(0, checks)
        }
    }

    @Test
    fun `restricted workers should not refute feasible sources`() {
        val problem = boolProblem(1, Clause(intArrayOf(Lit.make(0, false)))).bake()
        val scenario = PortfolioScenario(
            1, 1, Kind.CSP, EngineMix.BACKTRACK,
            btEdit = { it.copy(assumptions = Assumptions(bools = mapOf(0 to true))) },
        )
        assertIs<SolveResult.Unknown>(Portfolio.thompson(PortfolioBuilder.build(problem, scenario)).use { it.solve() })
    }

    @Test
    fun `clause sharing should require peer backtrack arms`() {
        val empty = Problem(0, 0, emptyArray(), emptyArray()).bake()
        for (cores in listOf(1, 2)) {
            val workers = PortfolioBuilder.build(empty, PortfolioScenario(cores, 1, Kind.CSP, EngineMix.BACKTRACK))
            workers.useAll { for (w in workers) assertEquals(cores > 1, Signal.ClauseUses in w.signals) }
        }
    }

    @Test
    fun `continuous models should omit lp arms when bounding ceiling is disabled`() {
        for (ceiling in listOf(LpConfig.OFF, LpConfig(overrides = mapOf(LpTechnique.BOUNDING to false)))) {
            val workers =
                PortfolioBuilder.build(continuous, PortfolioScenario.sequential(Kind.COP).copy(lpCeiling = ceiling))
            workers.useAll {
                assertEquals(
                    listOf("bt/satOptimized", "bt/conflictDriven"),
                    workers.filter { it.label.startsWith("bt/") }.map { it.label },
                )
                assertEquals(3, workers.count { it.family == ArmFamily.LocalSearch })
            }
        }
    }

    @Test
    fun `continuous local search worker should produce exact real witness`() {
        val lsWorker =
            PortfolioBuilder.build(continuous, PortfolioScenario(1, 1, Kind.CSP, EngineMix.LOCAL_SEARCH)).single()
        val lsSat = assertIs<SolveResult.Sat>(lsWorker.solve(ExecutionControl.Never, maxInstructions = 10_000))
        assertNotNull(lsSat.assignment.exactReals)
    }

    @Test
    fun `continuous tolerant models should satisfy under local search and backtrack`() {
        val tolerant = tolerantReals(
            arrayOf(
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(3.0), LinearOp.EQ, 6.0000000001),
            ),
            doubleArrayOf(0.0), doubleArrayOf(2.0),
        ).bake()
        for (engine in listOf(EngineMix.LOCAL_SEARCH, EngineMix.BACKTRACK)) {
            val res = PortfolioBuilder.build(tolerant, PortfolioScenario(1, 1, Kind.CSP, engine)).single()
                .use { it.solve(ExecutionControl.Never, maxInstructions = 10_000) }
            assertIs<SolveResult.Sat>(res, "$engine")
        }
    }

    @Test
    fun `continuous optimization should preserve exact fractional costs`() {
        val fractional = realProblem(
            Linear(longArrayOf(-1), intArrayOf(0), doubleArrayOf(3.0), intArrayOf(0), LinearOp.EQ, 0),
            intDomains = arrayOf(IntDomain(0, 2)), realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
        ).bake()
        val obj = LinearObjective(constant = 1L shl 62, realCoefficients = doubleArrayOf(-1.0))
        val fracScenario = PortfolioScenario(1, 1, Kind.COP, EngineMix.BACKTRACK, seed = 17, lpCeiling = LpConfig.OFF)
        val sample = assertIs<MinimizeResult.Optimal>(
            FinitePipeline.portfolioExecutor(fractional, fracScenario, obj, null).use { it.minimize() },
        ).sample
        assertEquals(2L, sample.intValue(0))
        assertEquals("2/3", sample.exactReals?.single().toString())
    }
}
