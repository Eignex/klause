package com.eignex.klause.solver.pipeline

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.localsearch.ObjectiveGuidance
import com.eignex.klause.localsearch.movesource.MoveSourceCatalog
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.editing
import com.eignex.klause.solver.source.EngineParams
import com.eignex.klause.solver.source.applyFixedBacktrackParams
import com.eignex.klause.solver.source.autoArms
import com.eignex.klause.solver.source.buildPortfolioScenario
import com.eignex.klause.solver.source.ineffectiveNumerics
import com.eignex.klause.solver.source.resolveBtRecipes
import com.eignex.klause.solver.source.resolveLocalSearchRecipes
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class EngineParamsTest {
    @Test
    fun `ineffective numeric settings should retain input order and unknown keys`() {
        val provided = listOf("smooth-prob", "noise", "unknown", "initial-temp", "cb", "smooth-prob")

        val unused = ineffectiveNumerics("walksat", setOf("sa"), provided)

        assertEquals(listOf("smooth-prob", "unknown", "cb", "smooth-prob"), unused)
    }

    @Test
    fun `row admission should reach workers independently of integer learning`() {
        for (admission in listOf(false, true)) {
            val base = com.eignex.klause.backtrack.BacktrackParams(
                integerRowLearning = true, integerRowAdmission = !admission)
            val settings = listOf("integer-row-admission=$admission")

            val workers = listOf(true, false).map {
                applyFixedBacktrackParams(base, EngineParams(settings).reader(), allowSelectors = it)
            }

            for (worker in workers) {
                assertEquals(admission, worker.integerRowAdmission)
                assertEquals(true, worker.integerRowLearning)
            }
        }
    }

    @Test
    fun `learned memory controls should reach fixed and portfolio workers without enabling defaults`() {
        val base = com.eignex.klause.backtrack.BacktrackParams()
        val settings = listOf(
            "learned-memory-bytes=4096", "learned-memory-work=1234", "learned-memory-scratch-bytes=789",
        )

        val fixed = applyFixedBacktrackParams(base, EngineParams(settings).reader(), allowSelectors = true)
        val worker = applyFixedBacktrackParams(base, EngineParams(settings).reader(), allowSelectors = false)

        assertEquals(null, base.learnedMemoryBytes)
        for (configured in listOf(fixed, worker)) {
            assertEquals(4096L, configured.learnedMemoryBytes)
            assertEquals(1234L, configured.learnedMemoryWork)
            assertEquals(789L, configured.learnedMemoryScratchBytes)
        }
    }

    @Test
    fun `companion timing controls should remain separate from admission`() {
        val selected = scenario(1, listOf("companion-active-ms=7000", "portfolio-progress=true"))

        assertEquals(7_000L, selected.companionActiveMillis)
        assertTrue(selected.reportPortfolioProgress)
    }

    @Test
    fun `companion lifetime should require a bounded positive value`() {
        for (value in listOf("0", "-1", "60001")) {
            assertFailsWith<PipelineConfigException> { scenario(1, listOf("companion-active-ms=$value")) }
        }
    }

    @Test
    fun `explicit default arm count should be retained`() {
        val selected = scenario(1, listOf("arms=6"))

        assertTrue(selected.explicitArms)
        assertEquals(PortfolioScenario.DEFAULT_ARMS, selected.arms)
    }

    @Test
    fun `root inprocessing controls should remain opt in and reach backtrack workers`() {
        val base = com.eignex.klause.backtrack.BacktrackParams()
        assertEquals(false, base.rootSimplification)
        assertEquals(0, base.rootProbeBatch)
        assertEquals(false, base.rootProbeBinaryGate)
        assertEquals(false, base.rootProbeGeneralGate)
        val configured = applyFixedBacktrackParams(base, EngineParams(listOf(
            "root-simplification=true", "root-simplify-batch=7", "root-probe-batch=3", "root-probe-work=256",
            "root-probe-implications=false",
            "root-probe-binary-gate=true",
            "root-probe-general-gate=true",
        )).reader(), allowSelectors = false)
        assertEquals(true, configured.rootSimplification)
        assertEquals(7, configured.rootSimplifyBatch)
        assertEquals(3, configured.rootProbeBatch)
        assertEquals(256L, configured.rootProbeWork)
        assertEquals(false, configured.rootProbeImplications)
        assertEquals(true, configured.rootProbeBinaryGate)
        assertEquals(true, configured.rootProbeGeneralGate)
    }

    @Test
    fun `inprocessing spending and trigger controls should reach backtrack workers`() {
        val configured = applyFixedBacktrackParams(com.eignex.klause.backtrack.BacktrackParams(), EngineParams(listOf(
            "inprocessing-work=100", "inprocessing-root-work=11", "inprocessing-probe-work=12",
            "inprocessing-subsume-work=13", "inprocessing-vivify-work=14", "inprocessing-interval=15",
            "inprocessing-growth=16", "inprocessing-cooldown=17", "inprocessing-warmup-work=18",
            "inprocessing-probe-interval=20",
        )).reader(), allowSelectors = false)

        assertEquals(listOf(100L, 11L, 12L, 13L, 14L, 15L, 17L, 18L), listOf(configured.inprocessingWork,
            configured.inprocessingRootWork, configured.inprocessingProbeWork, configured.inprocessingSubsumeWork,
            configured.inprocessingVivifyWork, configured.inprocessingInterval, configured.inprocessingCooldown,
            configured.inprocessingWarmupWork))
        assertEquals(16, configured.inprocessingGrowth)
        assertEquals(20L, configured.inprocessingProbeInterval)
    }

    @Test
    fun `early objective core admission should reject parallel portfolios`() {
        assertFailsWith<PipelineConfigException> { scenario(2, listOf("core-early=true")) }
    }

    @Test
    fun `objective guidance must not create an automatic recipe pool`() {
        assertFailsWith<PipelineConfigException> {
            resolveLocalSearchRecipes(EngineParams(listOf("objective-guidance=functional")))
        }
    }

    @Test
    fun `explicit objective guidance expands one recipe into fresh composition slots`() {
        val resolved = resolveLocalSearchRecipes(EngineParams(listOf(
            "arm=cbls-plateau/ils-basin", "objective-guidance=functional,canonical",
        )))

        val recipes = resolved.pool!!.map { it() }

        assertEquals(listOf(ObjectiveGuidance.Functional, ObjectiveGuidance.Canonical),
            recipes.map { it.objectiveGuidance })
        assertEquals(listOf("cbls-plateau/ils-basin/functional", "cbls-plateau/ils-basin/canonical"),
            recipes.map { it.label })
        assertTrue(recipes[0].strategy !== recipes[1].strategy)
    }

    @Test
    fun `invalid objective guidance is rejected before worker creation`() {
        assertFailsWith<PipelineConfigException> {
            resolveLocalSearchRecipes(EngineParams(listOf("objective-guidance=geometirc")))
        }
    }

    private fun scenario(cores: Int, params: List<String> = emptyList(), mix: EngineMix = EngineMix.MIXED) =
        buildPortfolioScenario(
            EngineParams(params).reader(),
            fallbackSeed = null,
            cores = cores,
            kind = Kind.COP,
            defaultEngine = mix,
            defaultArms = autoArms(cores),
        )

    private fun pool(vararg params: String) = resolveBtRecipes(EngineParams(params.toList()), Kind.COP)

    private val anArm: String get() = BacktrackCatalog.labels(Kind.COP).first()

    @Test
    fun `the arms param should override the pool and be clamped up to the core count`() {
        assertEquals(20, scenario(cores = 4, params = listOf("arms=20")).arms)
        assertEquals(8, scenario(cores = 8, params = listOf("arms=2")).arms)
    }

    @Test
    fun `ls and bt params should set both the engine mix and the arm count`() {
        val bt = scenario(cores = 1, params = listOf("ls=0", "bt=3"))
        assertEquals(EngineMix.BACKTRACK, bt.engine)
        assertEquals(3, bt.arms)
        val ls = scenario(cores = 1, params = listOf("ls=4", "bt=0"))
        assertEquals(EngineMix.LOCAL_SEARCH, ls.engine)
        assertEquals(4, ls.arms)
    }

    @Test
    fun `a pinned backtrack arm should accept an override`() {
        val resolved = pool("bt-arm=$anArm", "lp-branching=false")

        assertEquals(1, resolved.pool?.size)
        val recipe = resolved.pool!!.single()().editing(resolved.edit)
        assertEquals(anArm, recipe.label)
        assertTrue(!recipe.build(1L, null).lpPlan.branching)
    }

    @Test
    fun `a pinned local search arm should accept a sources edit`() {
        val params = EngineParams(listOf("arm=cbls/fixed", "sources=+pair-swap"))

        val recipe = resolveLocalSearchRecipes(params).pool!!.single()()

        assertEquals("cbls/fixed", recipe.label)
        assertTrue(recipe.strategy.sources.any { it.source.id == MoveSourceCatalog.idOf("pair-swap") })
    }
}
