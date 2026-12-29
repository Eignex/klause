package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.open.OpenTheoryExecution
import kotlin.test.assertIs

internal fun SourceExecutionResult.verdict() = assertIs<OpenTheoryExecution.Satisfy>(assertLinear(this)).result
