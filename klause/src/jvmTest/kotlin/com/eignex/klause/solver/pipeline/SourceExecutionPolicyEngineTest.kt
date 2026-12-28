package com.eignex.klause.solver.pipeline

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.finite.finite
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.prepareSource
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse

@RunWith(Parameterized::class)
class SourceExecutionPolicyEngineTest(private val engine: FiniteEngine) {
    private val source = SourceAttachment(Problem(0, 0, emptyArray(), emptyArray()))

    private fun finiteRequest(policy: SourceExecutionPolicy, options: ExecutionOptions = ExecutionOptions()) =
        SourceExecutionRequest(prepareSource(source, engine = engine), policy, options).finite()

    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun engines(): List<FiniteEngine> = FiniteEngine.entries
    }

    @Test
    fun `fixed policy should reject an enabled LP ceiling`() {
        val policy = SourceExecutionPolicy(lpCeiling = LpConfig.AUTO)

        if (engine == FiniteEngine.FIXED) {
            assertFailsWith<PipelineConfigException> { finiteRequest(policy) }
        } else {
            assertEquals(LpEmphasis.DEFAULT, finiteRequest(policy).lpConfig.emphasis)
        }
    }

    @Test
    fun `application LP defaults should leave fixed execution without relaxation`() {
        val request = finiteRequest(SourceExecutionPolicy(portfolioLpCeiling = LpConfig.OFF))

        assertEquals(LpEmphasis.OFF, request.lpConfig.emphasis)
        assertFalse(request.lpConfig.resolved(LpTechnique.CUTS))
    }
}
