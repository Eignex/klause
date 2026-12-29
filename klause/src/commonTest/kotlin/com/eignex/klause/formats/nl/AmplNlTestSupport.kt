package com.eignex.klause.formats.nl

import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertNotNull

internal fun logicalModel(body: String, bound: String = "0 -2 2"): String =
    nlHeaderRows("1 0 0 0 0 1", nonlinearVariables = "1 0 0") +
        listOf("L0", body, "b", bound, "").joinToString("\n")

internal fun PreparedLinearSource.checkAt(
    vararg reals: Double,
    stop: ExecutionControl = ExecutionControl.Never,
): LinearSourceCheck = check(Sample(booleanArrayOf(), longArrayOf(), reals), stop)

internal fun prepareNumericalSource(model: AmplNlModel): PreparedLinearSource {
    val invocation = prepareSource(SourceAttachment(model, ProblemSettings()))
    return assertNotNull(invocation.linearSource)
}
