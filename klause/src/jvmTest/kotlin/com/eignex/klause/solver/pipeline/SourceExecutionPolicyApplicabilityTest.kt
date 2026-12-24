package com.eignex.klause.solver.pipeline

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.solver.execution.SourceExecutionKind
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.executionKind
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.freeIntegerSource
import com.eignex.klause.solver.source.prepareSource
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith

@RunWith(Parameterized::class)
class SourceExecutionPolicyApplicabilityTest(private val sourceText: String?) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{index}")
        fun sources(): List<String?> = listOf(
            "(declare-const x Real) (assert (> x 0))",
            "(declare-const x Real) (assert (= (* x x) 2))",
            "(declare-const x Int) (assert (= (* x x) 2))",
            "(declare-const x Real) (assert (= (sin x) 0))",
            null,
        )
    }

    private fun nativeInvocation() = prepareSource(sourceText?.let { admitSmt(it).source } ?: freeIntegerSource())

    @Test
    fun `native sources should reject explicit finite LP policy before constructing workers`() {
        val invocation = nativeInvocation()
        var calls = 0

        assertFailsWith<PipelineConfigException> {
            SourceExecutionRequest(
                invocation,
                SourceExecutionPolicy(lpCeiling = LpConfig.OFF),
                finiteRequest = { shape ->
                    calls++
                    SourceExecutionPolicy().finiteRequest(shape, invocation.request.engine)
                },
            )
        }
        assertEquals(0, calls)
    }

    @Test
    fun `native sources should reject explicit pricing even when it equals the default`() {
        val invocation = nativeInvocation()

        assertFailsWith<PipelineConfigException> {
            SourceExecutionRequest(
                invocation,
                SourceExecutionPolicy(
                    zeroObjectivePricing = LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                )
            )
        }
    }

    @Test
    fun `native presolve tuning should require canonical source preparation`() {
        val invocation = nativeInvocation()
        val options = ExecutionOptions(ExecutionOption.presolveMaxRounds(2))

        if (invocation.executionKind == SourceExecutionKind.LINEAR || invocation.canonicalPolynomial) {
            assertEquals(2, SourceExecutionRequest(invocation, options).presolveConfig?.maxRounds)
        } else {
            assertFailsWith<PipelineConfigException> { SourceExecutionRequest(invocation, options) }
        }
    }

    @Test
    fun `preparation diagnostics should require a supported source phase`() {
        val invocation = nativeInvocation()
        val options = ExecutionOptions(ExecutionOption.dryRunPresolve(true))

        if (invocation.executionKind == SourceExecutionKind.LINEAR && sourceText != null) {
            assertEquals(true, SourceExecutionRequest(invocation, options).prepareOnly)
        } else {
            assertFailsWith<PipelineConfigException> { SourceExecutionRequest(invocation, options) }
        }
    }

    @Test
    fun `disabled preparation diagnostics should retain native execution admission`() {
        val invocation = nativeInvocation()

        val request = SourceExecutionRequest(invocation, ExecutionOptions(ExecutionOption.dryRunPresolve(false)))

        assertEquals(false, request.prepareOnly)
    }
}
