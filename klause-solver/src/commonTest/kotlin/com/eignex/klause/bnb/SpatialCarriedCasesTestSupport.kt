package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.formats.flatzinc.SolveDirective
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.util.io.StringCharSource
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

internal fun execute(
    source: SourceAttachment,
    operation: ExecutionOperation,
    nodeLimit: Long,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
): SourceExecutionResult {
    val inv = prepareSource(source, operation, FiniteEngine.FIXED, objective = objective, maximize = maximize)
    return SourceSetup.execute(
        SourceExecutionRequest(
            inv,
            finiteRequest = { shape ->
                finiteRequest(
                    shape,
                    presolveConfig = PresolveConfig.parse("off"),
                    explicitPresolveConfig = true,
                    presolveBudget = PresolveBudget(8_000_000L),
                    randomSeed = 1L,
                    nodeBudget = NodeBudget(nodeLimit),
                )
            },
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(
                    backtrack = BacktrackParams(randomSeed = 0L, nodeBudget = NodeBudget(nodeLimit)),
                ),
            ),
        ),
        SourceExecutionCallbacks(),
    )
}

internal fun executeLp(
    lpText: String,
    operation: ExecutionOperation,
    nodeLimit: Long = 10_000L,
): SourceExecutionResult = execute(SourceAttachment(Lp.parse(lpText), ProblemSettings()), operation, nodeLimit)

internal fun executeMps(
    mpsText: String,
    operation: ExecutionOperation,
    nodeLimit: Long = 10_000L,
): SourceExecutionResult = execute(SourceAttachment(Mps.parse(mpsText), ProblemSettings()), operation, nodeLimit)

internal fun executeNl(
    nlText: String,
    operation: ExecutionOperation,
    nodeLimit: Long = 10_000L,
): SourceExecutionResult = execute(SourceAttachment(AmplNl.parse(nlText), ProblemSettings()), operation, nodeLimit)

internal fun executeFzn(
    fznText: String,
    operation: ExecutionOperation,
    nodeLimit: Long = 5_000L,
): SourceExecutionResult {
    val program = parseFlatZinc(StringCharSource(fznText))
    return execute(
        SourceAttachment(program.problem), operation, nodeLimit,
        program.linearObjective(), program.solve is SolveDirective.Maximize,
    )
}

internal fun SourceExecutionResult.optimization(): OpenTheoryExecution.Optimize =
    assertIs<OpenTheoryExecution.Optimize>(assertLinear(this))

internal fun SourceExecutionResult.optimal(): OpenTheoryOptimum.Optimal =
    assertIs<OpenTheoryOptimum.Optimal>(optimization().result)

// The assignment, null when a bounded result holds none, and the objective of a solve that closed its gap.
internal fun OpenTheoryExecution.Optimize.closedGap(): Pair<OpenTheoryAssignment?, Double> = when (val r = result) {
    is OpenTheoryOptimum.Optimal -> r.assignment to r.value.toDouble()
    is OpenTheoryOptimum.Bounded -> {
        assertEquals(com.eignex.klause.result.TerminationReason.SearchExhausted, r.reason)
        r.incumbent to assertNotNull(evidence.nonrationalGapBound).toDouble()
    }
    else -> error("unexpected optimum result: $r")
}

internal fun parseRealDouble(text: String): Double {
    val slash = text.indexOf('/')
    if (slash < 0) return text.toDouble()
    return text.substring(0, slash).toDouble() / text.substring(slash + 1).toDouble()
}
