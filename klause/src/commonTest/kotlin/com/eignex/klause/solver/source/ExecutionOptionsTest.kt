package com.eignex.klause.solver.source

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ExecutionOptionsTest {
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
}
