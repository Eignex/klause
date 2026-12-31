package com.eignex.klause.solver.source

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FixedBacktrackPlanRequest
import com.eignex.klause.solver.pipeline.finite.planFixedBacktrack
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ExecutionOptionsTest {
    @Test
    fun `companion strategy limits should leave shared decisions and open strategy controls intact`() {
        for (options in listOf(
            ExecutionOptions(
                ExecutionOption.maxDecisions(3), ExecutionOption.maxFlips(2),
                ExecutionOption.maxInstructions(1), ExecutionOption.alnsIterations(0),
            ),
            ExecutionOptions.parse(listOf("max-decisions=3", "max-flips=2", "max-instructions=1", "alns-iterations=0")),
        )) {
            val remaining = options.without(ExecutionOptionScope.COMPANION_STRATEGY).reader()

            assertEquals(3L, remaining[ExecutionOption.maxDecisions])
            assertEquals(0, remaining[ExecutionOption.alnsIterations])
            remaining.finish("strategy", "")
        }
    }

    @Test
    fun `identical repeated allowances should retain an explicit zero`() {
        for (options in listOf(
            ExecutionOptions(ExecutionOption.nodeLimit(0), ExecutionOption.nodeLimit(0)),
            ExecutionOptions.parse(listOf("node-limit=00", "node-limit=0")),
        )) {
            assertEquals(0L, options.reader().defaulted(ExecutionOption.nodeLimit, 7L))
        }
    }

    @Test
    fun `removing a malformed setting should preserve other deferred failures`() {
        val options = ExecutionOptions.parse(listOf("ls=bad", "bt=bad"))

        val remaining = options.without(ExecutionOption.localSearchArms)

        assertTrue(remaining.explicitArms)
        assertFailsWith<PipelineConfigException> { remaining.reader()[ExecutionOption.backtrackArms] }
        assertFalse(remaining.without(ExecutionOption.backtrackArms).explicitArms)
    }

    @Test
    fun `resource settings should retain automatic unlimited and zero as distinct policies`() {
        for ((raw, expected) in listOf("auto" to 13L, "unlimited" to null, "0" to 0L, "7" to 7L)) {
            val options = ExecutionOptions.parse(listOf("nra-work-limit=$raw"))

            assertEquals(expected, options.reader().defaulted(ExecutionOption.nraWorkLimit, 13L))
        }
    }

    @Test
    fun `conflicting resource settings should reject both typed and parsed declarations`() {
        for (options in listOf(
            ExecutionOptions(ExecutionOption.nodeLimit(3L), ExecutionOption.nodeLimit(null)),
            ExecutionOptions.parse(listOf("node-limit=3", "node-limit=unlimited")),
            ExecutionOptions.parse(listOf("node-limit=3", "node-limit=4", "nra-work-limit=0", "nra-work-limit=1")),
        )) {
            assertFailsWith<PipelineConfigException> { options.reader()[ExecutionOption.nodeLimit] }
        }
    }

    @Test
    fun `typed portfolio settings should preserve parsed settings and seed precedence`() {
        val typed = ExecutionOptions(
            ExecutionOption.seed(2L),
            ExecutionOption.seed(7L),
            ExecutionOption.arms(3),
        )
        val parsed = ExecutionOptions.parse(
            listOf(
                "seed=2",
                "seed=7",
                "arms=3",
            ),
        )
        val controls = listOf(typed, parsed)

        val scenarios = controls.map {
            buildPortfolioScenario(it.reader(), 99L, 4, Kind.COP, EngineMix.MIXED, 6)
        }

        assertEquals(scenarios.first(), scenarios.last())
        assertEquals(7L, scenarios.first().seed)
        assertEquals(4, scenarios.first().cores)
        assertEquals(4, scenarios.first().arms)
    }

    @Test
    fun `frontend values should keep route diagnostic precedence`() {
        for ((pairs, reported, masked) in listOf(
            Triple(listOf("seed=bad", "malformed"), "malformed", "seed"),
            Triple(listOf("arms=bad", "seed=bad"), "seed", "arms"),
            Triple(listOf("unrecognized=1", "portfolio-work=0"), "portfolio-work", "unrecognized"),
        )) {
            val failure = assertFailsWith<PipelineConfigException> {
                buildPortfolioScenario(
                    ExecutionOptions.parse(pairs).reader(),
                    null,
                    1,
                    Kind.CSP,
                    EngineMix.BACKTRACK,
                    6,
                )
            }

            assertTrue(reported in failure.message.orEmpty())
            assertFalse(masked in failure.message.orEmpty())
        }
    }

    @Test
    fun `typed fixed requests should apply seed overrides`() {
        val request = FixedBacktrackPlanRequest(
            annotatedParams = null,
            executionOptions = ExecutionOptions(
                ExecutionOption.seed(7L),
                ExecutionOption.dryRunSolver(true),
            ),
            randomSeed = 99L, cancellation = ExecutionControl.Never, nodeBudget = null, solveBudgetMillis = null,
            lpConfig = LpConfig.OFF, onEvent = null,
        )

        val plan = FinitePipeline.planFixedBacktrack(request)

        assertEquals(7L, plan.params.randomSeed)
        assertTrue(plan.dryRun)
    }

    @Test
    fun `arms option default description should match autoArms`() {
        assertEquals("max(6, cores + 2)", ExecutionOption.arms.defaultValue)
        for (cores in listOf(1, 4, 5, 8)) {
            assertEquals(maxOf(6, cores + 2), autoArms(cores))
        }
    }
}
