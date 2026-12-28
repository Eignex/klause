package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.boolProblem
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.portfolio.BacktrackArm
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.CLAUSAL_COP_DEFAULT_ARMS
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LINEAR_MIP_COP_DEFAULT_ARMS
import com.eignex.klause.portfolio.LINEAR_MIP_LP_SHARE
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.MAXSAT_CORE_SHARE
import com.eignex.klause.portfolio.PortfolioBuilder
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.ProblemFacts
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.source.BACKTRACK_OVERRIDE_KEYS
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
import kotlin.test.assertTrue

class PortfolioPlanTest {
    private val satisfaction = PortfolioScenario.sequential(Kind.CSP)
    private val clausal = ProblemProfile(ProblemClass.Sat, optimizing = false, wide = false, scheduling = false)
    private val optimization = PortfolioScenario.sequential(Kind.COP)
    private val mixedInteger =
        ProblemProfile(ProblemClass.MixedInteger, optimizing = true, wide = false, scheduling = false)
    private val lpIdentities = listOf(BacktrackArm.SatOptimized, BacktrackArm.LpDefault, null)
    private val continuousObjective = LinearObjective(realCoefficients = doubleArrayOf(1.0))

    private fun mixedOptimization(
        params: List<String>,
        seed: Long = 1L,
        cores: Int = 1,
        tuning: List<String> = emptyList(),
    ): PortfolioScenario {
        val options = ExecutionOptions.parse(params).withTuning(tuning)
        return buildPortfolioScenario(
            options.reader(), seed, cores, Kind.COP, EngineMix.MIXED, 6,
            portfolioTuning = options.tuning.portfolio,
        )
    }

    // Scenarios that the automatic policy of a clausal satisfaction leaves alone.
    private fun requestedScenarios() = listOf(
        satisfaction.copy(kind = Kind.COP),
        satisfaction.copy(engine = EngineMix.BACKTRACK),
        satisfaction.copy(btPool = listOf { BacktrackCatalog.byLabel("clausal-balanced") }),
        satisfaction.copy(lsPool = listOf { LocalSearchCatalog.byLabel("probsat/plain") }),
        satisfaction.copy(btEdit = { it }),
        satisfaction.copy(annotationArm = BacktrackParams(randomSeed = 0L)),
    )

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
    fun `automatic sequential pseudo Boolean satisfaction should use four arms`() {
        val pseudoBoolean = clausal.copy(problemClass = ProblemClass.PseudoBoolean)

        val resolved = clausalDefaultScenario(satisfaction, pseudoBoolean, autoArms(1), explicitArms = false)

        assertEquals(4, resolved.arms)
    }

    @Test
    fun `automatic sequential clausal and linear MIP optimization should tighten default pool sizes`() {
        val clausalCop = clausal.copy(optimizing = true)
        val clausalFacts = ProblemFacts(clausalCop, booleanObjective = true) { false }
        val intMipProfile = ProblemProfile(ProblemClass.FiniteCp, optimizing = true, wide = false, scheduling = false)
        val intMipFacts = ProblemFacts(intMipProfile, integerLinear = true) { true }
        val nonLinearCpFacts = ProblemFacts(intMipProfile) { true }

        assertEquals(
            CLAUSAL_COP_DEFAULT_ARMS,
            defaultOptimizationScenario(optimization, clausalCop, clausalFacts, autoArms(1), false).arms,
        )
        assertEquals(
            LINEAR_MIP_COP_DEFAULT_ARMS,
            defaultOptimizationScenario(optimization, intMipProfile, intMipFacts, autoArms(1), false).arms,
        )
        assertEquals(
            PortfolioScenario.DEFAULT_ARMS,
            defaultOptimizationScenario(optimization, intMipProfile, nonLinearCpFacts, autoArms(1), false).arms,
        )
        assertEquals(
            PortfolioScenario.DEFAULT_ARMS,
            defaultOptimizationScenario(optimization, clausalCop, clausalFacts, autoArms(1), true).arms,
        )
    }

    @Test
    fun `curated sequential MaxSAT optimization should reserve primary core guided share`() {
        val model = boolProblem(2, Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false)))).bake()
        val objective = LinearObjective(boolWeights = longArrayOf(1L, 2L))
        val clausalCop = clausal.copy(optimizing = true)
        val workers = PortfolioBuilder.build(
            model,
            optimization.copy(arms = CLAUSAL_COP_DEFAULT_ARMS),
            objective,
        )

        try {
            val shares = maxSatCoreShares(optimization.copy(arms = CLAUSAL_COP_DEFAULT_ARMS), clausalCop, workers)

            assertEquals(listOf(MAXSAT_CORE_SHARE, 0.0, 0.0, 0.0), shares.toList())
        } finally {
            workers.forEach { it.close() }
        }
    }

    @Test
    fun `curated linear MIP optimization should reserve half the schedule for LP bounding`() {
        val intMipProfile = ProblemProfile(ProblemClass.FiniteCp, optimizing = true, wide = false, scheduling = false)
        val intMipFacts = ProblemFacts(intMipProfile, integerLinear = true) { true }
        val mixedFacts = ProblemFacts(mixedInteger, mixedIntegerLinear = true) { true }
        val pbFacts = ProblemFacts(
            ProblemProfile(ProblemClass.PseudoBoolean, optimizing = true, wide = false, scheduling = false),
            pseudoBooleanLinear = true,
        ) { true }
        val nonLinearFacts = ProblemFacts(intMipProfile) { true }

        assertEquals(
            listOf(0.0, LINEAR_MIP_LP_SHARE, 0.0),
            linearMipLpShares(optimization, intMipProfile, intMipFacts, lpIdentities).toList(),
        )
        assertEquals(
            listOf(0.0, LINEAR_MIP_LP_SHARE, 0.0),
            linearMipLpShares(optimization, mixedInteger, mixedFacts, lpIdentities).toList(),
        )
        assertEquals(
            listOf(0.0, LINEAR_MIP_LP_SHARE, 0.0),
            linearMipLpShares(optimization, pbFacts.profile, pbFacts, lpIdentities).toList(),
        )
        assertTrue(
            linearMipLpShares(
                optimization, mixedInteger, mixedFacts, lpIdentities, hasNumericalCompanion = true,
            ).isEmpty(),
        )
        assertTrue(linearMipLpShares(optimization, intMipProfile, nonLinearFacts, lpIdentities).isEmpty())
    }

    @Test
    fun `explicit counts and recipes should keep the requested pool size`() {
        for (control in requestedScenarios() + satisfaction.copy(cores = 2)) {
            assertEquals(
                control.arms,
                clausalDefaultScenario(control, clausal, autoArms(1), explicitArms = false).arms,
            )
        }
        assertEquals(6, clausalDefaultScenario(satisfaction, clausal, autoArms(1), explicitArms = true).arms)
        val finiteCp = clausal.copy(problemClass = ProblemClass.FiniteCp)
        assertEquals(6, clausalDefaultScenario(satisfaction, finiteCp, autoArms(1), explicitArms = false).arms)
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
    fun `curated parallel clausal satisfaction should also reserve proof share`() {
        val identities = listOf(null, BacktrackArm.ClausalBalanced)

        assertEquals(listOf(0.0, 0.98), clausalProofShares(satisfaction.copy(cores = 2), clausal, identities).toList())
    }

    @Test
    fun `portfolio should resolve distinct slice schedules`() {
        val controls = listOf(
            emptyList<String>() to Triple(5_000L, 150_000L, 1.5),
            listOf(
                "portfolio.slice-work=1000",
                "portfolio.slice-max-work=1000",
                "portfolio.slice-growth=1",
            ) to Triple(1_000L, 1_000L, 1.0),
            listOf(
                "portfolio.slice-work=20000",
                "portfolio.slice-max-work=60000",
                "portfolio.slice-growth=2",
            ) to Triple(20_000L, 60_000L, 2.0),
        )
        for ((tuning, expected) in controls) {
            val scenario = mixedOptimization(emptyList(), tuning = tuning)

            assertEquals(expected, Triple(scenario.sliceWork, scenario.maxSliceWork, scenario.sliceGrowth))
            val copied = scenario.copy(seed = 7L)
            assertEquals(expected, Triple(copied.sliceWork, copied.maxSliceWork, copied.sliceGrowth))
        }
    }

    @Test
    fun `portfolio should reject invalid slice schedules`() {
        for (tuning in listOf(
            listOf("portfolio.slice-work=0"),
            listOf("portfolio.slice-work=-1"),
            listOf("portfolio.slice-max-work=4999"),
            listOf("portfolio.slice-growth=0.5"),
            listOf("portfolio.slice-growth=NaN"),
            listOf("portfolio.slice-growth=Infinity"),
        )) {
            assertFailsWith<PipelineConfigException> {
                mixedOptimization(emptyList(), tuning = tuning)
            }
        }
        for (params in listOf(
            listOf("portfolio-work=0"),
            listOf("portfolio-work=-1"),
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
    fun `curated parallel continuous optimization should also reserve LP descent time`() {
        val shares = continuousLpShares(
            optimization.copy(cores = 4), mixedInteger, lpIdentities, continuousObjective,
        )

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
        val params = ExecutionOptions.parse(listOf("lp-root-cuts=false")).reader()
        val edit = checkNotNull(backtrackOverride(params, allowSelectors = true))
        val base = BacktrackParams(randomSeed = 0L, lpPlan = LpPlan(bounding = true, cuts = true))

        val edited = edit(base)
        params.finish("backtrack", BACKTRACK_OVERRIDE_KEYS.joinToString())

        assertFalse(edited.lpPlan.rootCutHarvest)
        assertTrue(edited.lpPlan.cuts)
        assertTrue(edited.lpPlan.bounding)
    }

    @Test
    fun `portfolio reseeding should accept an off control and nonnegative thresholds`() {
        for ((tuning, expected) in listOf(
            emptyList<String>() to 3,
            listOf("portfolio.reseed-stale-threshold=0") to 0,
            listOf("portfolio.reseed-stale-threshold=2") to 2,
            listOf("portfolio.reseed-stale-threshold=4") to 4,
        )) {
            val scenario = mixedOptimization(emptyList(), tuning = tuning)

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
