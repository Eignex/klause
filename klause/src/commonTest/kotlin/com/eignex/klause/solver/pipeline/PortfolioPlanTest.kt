package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.portfolio.BacktrackArm
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FixedBacktrackPlanRequest
import com.eignex.klause.solver.pipeline.finite.PortfolioPlan
import com.eignex.klause.solver.pipeline.finite.PortfolioPlanRequest
import com.eignex.klause.solver.pipeline.finite.clausalDefaultScenario
import com.eignex.klause.solver.pipeline.finite.clausalProofShares
import com.eignex.klause.solver.pipeline.finite.continuousLpShares
import com.eignex.klause.solver.pipeline.finite.planFixedBacktrack
import com.eignex.klause.solver.pipeline.finite.planPortfolio
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.BACKTRACK_OVERRIDE_KEYS
import com.eignex.klause.solver.source.EngineParams
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.autoArms
import com.eignex.klause.solver.source.backtrackOverride
import com.eignex.klause.solver.source.buildPortfolioScenario
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PortfolioPlanTest {
    private val satisfaction = PortfolioScenario.sequential(Kind.CSP)
    private val clausal = ProblemProfile(ProblemClass.Sat, optimizing = false, wide = false, scheduling = false)
    private val optimization = PortfolioScenario.sequential(Kind.COP)
    private val mixedInteger =
        ProblemProfile(ProblemClass.MixedInteger, optimizing = true, wide = false, scheduling = false)
    private val lpIdentities = listOf(BacktrackArm.SatOptimized, BacktrackArm.LpDefault, null)
    private val continuousObjective = LinearObjective(realCoefficients = doubleArrayOf(1.0))

    private fun mixedOptimization(params: List<String>, seed: Long = 1L, cores: Int = 1) =
        buildPortfolioScenario(EngineParams(params).reader(), seed, cores, Kind.COP, EngineMix.MIXED, 6)

    // Scenarios that the automatic policy of a sequential clausal satisfaction leaves alone.
    private fun requestedScenarios() = listOf(
        satisfaction.copy(cores = 2),
        satisfaction.copy(kind = Kind.COP),
        satisfaction.copy(engine = EngineMix.BACKTRACK),
        satisfaction.copy(btPool = listOf { BacktrackCatalog.byLabel("clausal-balanced") }),
        satisfaction.copy(lsPool = listOf { LocalSearchCatalog.byLabel("probsat/plain") }),
        satisfaction.copy(btEdit = { it }),
        satisfaction.copy(annotationArm = BacktrackParams(randomSeed = 0L)),
    )

    @Test
    fun `root maintenance policy should resolve without editing backtrack recipes`() {
        for (requested in listOf(null, false, true)) {
            val settings = requested?.let { listOf("root-maintenance=$it") }.orEmpty()

            val plan = FinitePipeline.planPortfolio(PortfolioPlanRequest(
                engine = FiniteEngine.BACKTRACK,
                optimize = false,
                cores = 1,
                executionOptions = ExecutionOptions.parse(settings),
                randomSeed = 17L,
                defaultArms = 6,
                lpCeiling = LpConfig.AGGRESSIVE,
                zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                nodeBudget = null,
                annotationArm = null,
            ))
            val scenario = assertIs<PortfolioPlan.Execute>(plan).scenario

            assertEquals(requested != false, scenario.rootMaintenance)
            assertEquals(null, scenario.btEdit)
        }
    }

    @Test
    fun `diagnostic work should require a single lane`() {
        val params = listOf("portfolio-work=1000")

        val scenario = mixedOptimization(params, seed = 17L)

        assertEquals(1000L, scenario.diagnosticWorkLimit)
        assertFailsWith<PipelineConfigException> {
            mixedOptimization(params, seed = 17L, cores = 2)
        }
    }

    @Test
    fun `automatic sequential clausal satisfaction should use one arm per family`() {
        val resolved = clausalDefaultScenario(satisfaction, clausal, autoArms(1), explicitArms = false)

        assertEquals(2, resolved.arms)
    }

    @Test
    fun `explicit counts and recipes should keep the requested pool size`() {
        for (control in requestedScenarios()) {
            assertEquals(
                control.arms,
                clausalDefaultScenario(control, clausal, autoArms(1), explicitArms = false).arms,
            )
        }
        assertEquals(6, clausalDefaultScenario(satisfaction, clausal, autoArms(1), explicitArms = true).arms)
        val pseudoBoolean = clausal.copy(problemClass = ProblemClass.PseudoBoolean)
        assertEquals(6, clausalDefaultScenario(satisfaction, pseudoBoolean, autoArms(1), explicitArms = false).arms)
        assertEquals(
            12,
            clausalDefaultScenario(satisfaction.copy(arms = 12), clausal, 12, explicitArms = false).arms,
        )
    }

    @Test
    fun `explicit or non clausal search should keep unreserved scheduling`() {
        val identities = listOf(null, BacktrackArm.ClausalBalanced)

        for (control in requestedScenarios()) {
            assertTrue(clausalProofShares(control, clausal, identities).isEmpty())
        }
        val pseudoBoolean = clausal.copy(problemClass = ProblemClass.PseudoBoolean)
        assertTrue(clausalProofShares(satisfaction, pseudoBoolean, identities).isEmpty())
        assertTrue(clausalProofShares(satisfaction, clausal, listOf(BacktrackArm.SatOptimized)).isEmpty())
    }

    @Test
    fun `portfolio should resolve distinct slice schedules`() {
        val controls = listOf(
            emptyList<String>() to Triple(5_000L, 150_000L, 1.5),
            listOf("slice-work=1000", "slice-max-work=1000", "slice-growth=1") to Triple(1_000L, 1_000L, 1.0),
            listOf("slice-work=20000", "slice-max-work=60000", "slice-growth=2") to Triple(20_000L, 60_000L, 2.0),
        )
        for ((params, expected) in controls) {
            val scenario = mixedOptimization(params)

            assertEquals(expected, Triple(scenario.sliceWork, scenario.maxSliceWork, scenario.sliceGrowth))
            val copied = scenario.copy(seed = 7L)
            assertEquals(expected, Triple(copied.sliceWork, copied.maxSliceWork, copied.sliceGrowth))
        }
    }

    @Test
    fun `portfolio should reject invalid slice schedules`() {
        for (params in listOf(
            listOf("slice-work=0"),
            listOf("slice-work=-1"),
            listOf("slice-max-work=4999"),
            listOf("slice-growth=0.5"),
            listOf("slice-growth=NaN"),
            listOf("slice-growth=Infinity"),
            listOf("portfolio-work=0"),
            listOf("portfolio-work=-1"),
            listOf("sharing-memory-bytes=-1"),
        )) {
            assertFailsWith<PipelineConfigException> {
                mixedOptimization(params)
            }
        }
    }

    @Test
    fun `curated sequential continuous optimization should reserve LP descent time`() {
        val shares = continuousLpShares(optimization, mixedInteger, lpIdentities, continuousObjective)

        assertEquals(listOf(0.0, 0.5, 0.0), shares.toList())
    }

    @Test
    fun `continuous majority general integers should leave LP time to family scheduling`() {
        val shares = continuousLpShares(
            optimization, mixedInteger, lpIdentities, continuousObjective, continuousMajority = true,
        )

        assertTrue(shares.isEmpty())
    }

    @Test
    fun `continuous majority binary models should keep LP descent reservation`() {
        val shares = continuousLpShares(
            optimization, mixedInteger, lpIdentities, continuousObjective,
            continuousMajority = true, binaryIntegers = true,
        )

        assertEquals(listOf(0.0, 0.5, 0.0), shares.toList())
    }

    @Test
    fun `explicit and inapplicable scenarios should keep their requested scheduling`() {
        val identities = listOf(BacktrackArm.SatOptimized, BacktrackArm.LpDefault)
        val scenarios = listOf(
            optimization.copy(cores = 2),
            optimization.copy(kind = Kind.CSP),
            optimization.copy(engine = EngineMix.BACKTRACK),
            optimization.copy(lpCeiling = LpConfig.OFF),
            optimization.copy(lpCeiling = LpConfig(overrides = mapOf(LpTechnique.BOUNDING to false))),
            optimization.copy(btPool = listOf { BacktrackCatalog.byLabel("lp-default") }),
        )

        for (explicit in scenarios) {
            assertTrue(continuousLpShares(explicit, mixedInteger, identities, continuousObjective).isEmpty())
        }
        val finite = mixedInteger.copy(problemClass = ProblemClass.FiniteCp)
        assertTrue(continuousLpShares(optimization, finite, identities, continuousObjective).isEmpty())
        val withoutLp = listOf(BacktrackArm.SatOptimized, BacktrackArm.ConflictDriven)
        assertTrue(continuousLpShares(optimization, mixedInteger, withoutLp, continuousObjective).isEmpty())
    }

    @Test
    fun `finite objectives should keep unreserved scheduling with continuous constraints`() {
        val identities = listOf(BacktrackArm.SatOptimized, BacktrackArm.LpDefault)

        for (objective in listOf(
            null,
            LinearObjective(intCoefficients = longArrayOf(1L)),
            LinearObjective(realCoefficients = doubleArrayOf(0.0)),
        )) {
            assertTrue(continuousLpShares(optimization, mixedInteger, identities, objective).isEmpty())
        }
    }

    @Test
    fun `root LP overrides should preserve independent node techniques`() {
        val params = EngineParams(listOf("lp-root-cuts=false"))
        val edit = checkNotNull(backtrackOverride(params.reader(), allowSelectors = true))
        val base = BacktrackParams(randomSeed = 0L, lpPlan = LpPlan(bounding = true, cuts = true))

        val edited = edit(base)
        params.finish("backtrack", BACKTRACK_OVERRIDE_KEYS.joinToString())

        assertFalse(edited.lpPlan.rootCutHarvest)
        assertTrue(edited.lpPlan.cuts)
        assertTrue(edited.lpPlan.bounding)
    }

    @Test
    fun `portfolio reseeding should accept an off control and nonnegative thresholds`() {
        for ((params, expected) in listOf(
            emptyList<String>() to 3,
            listOf("reseed-stale-threshold=0") to 0,
            listOf("reseed-stale-threshold=2") to 2,
            listOf("reseed-stale-threshold=4") to 4,
        )) {
            val scenario = mixedOptimization(params)

            assertEquals(expected, scenario.reseedStaleThreshold)
        }
    }

    private fun plan(annotated: BacktrackParams?, params: List<String> = emptyList()) =
        FinitePipeline.planFixedBacktrack(
            FixedBacktrackPlanRequest(
                annotatedParams = annotated,
                engineParams = params,
                randomSeed = 1L,
                cancellation = ExecutionControl.Never,
                nodeBudget = null,
                solveBudgetMillis = null,
                lpConfig = LpConfig.AUTO,
                zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                onEvent = null,
            ),
        )

    @Test
    fun `unannotated model should branch on the lp`() {
        assertTrue(plan(null).params.lpPlan.branching)
    }

    @Test
    fun `explicit lp-branching param should not override a stated search`() {
        assertFalse(plan(BacktrackParams(randomSeed = 0L), listOf("lp-branching=true")).params.lpPlan.branching)
    }
}
