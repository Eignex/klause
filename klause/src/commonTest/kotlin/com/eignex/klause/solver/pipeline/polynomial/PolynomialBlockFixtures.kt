package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertIs

internal fun executeSmt(
    script: String,
    polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
    nonlinearInteger: NonlinearIntegerTheoryParams? = null,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
): Pair<SourceExecutionResult.Polynomial, Map<String, Int>> {
    val parsed = admitSmt(script)
    val invocation = SourceSetup.prepare(
        SourceSetupRequest(
            parsed.source,
            ExecutionOperation.SATISFY,
            FiniteEngine.BACKTRACK,
            boundCancellation = boundCancellation,
        ),
    )
    val request = if (nonlinearInteger != null) {
        SourceExecutionRequest(invocation, nonlinearInteger)
    } else {
        SourceExecutionRequest(invocation, polynomial = polynomial)
    }
    val result = assertIs<SourceExecutionResult.Polynomial>(SourceSetup.execute(request))
    val names = parsed.realVarNames.ifEmpty { parsed.intVarNames }
    return result to names
}
