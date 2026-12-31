package com.eignex.klause.solver.pipeline

import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.prepareSource
import kotlin.test.Test
import kotlin.test.assertFailsWith

class SourceExecutionPolicyTest {
    @Test
    fun `native formula sources should reject unavailable individual reductions`() {
        val invocation = prepareSource(admitSmt("(declare-const x Int) (assert (= (* x x) 2))").source)

        assertFailsWith<PipelineConfigException> {
            SourceExecutionRequest(invocation, ExecutionOptions(),
                presolveConfig = PresolveConfig.parse("off,+probe-open"))
        }
        SourceExecutionRequest(invocation, ExecutionOptions(), presolveConfig = PresolveConfig.parse("off"))
    }
}
