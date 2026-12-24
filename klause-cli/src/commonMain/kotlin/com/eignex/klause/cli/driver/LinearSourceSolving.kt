package com.eignex.klause.cli.driver

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.stats.printPresolveDiagnostics
import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.util.process.printErrorLine

internal fun solveLinearSource(
    solvable: Solvable,
    rendering: SourceRendering.LinearSource,
    controls: SourceExecutionRequest,
    context: RunContext,
    output: OutputProtocol,
    publication: ArithmeticPublication,
) {
    output.begin(solvable.optimize, solvable.maximize)
    var lastPoint: LinearSourceWitness? = null
    var lastAccepted = false
    fun publish(point: LinearSourceWitness): Boolean {
        if (lastPoint === point) return lastAccepted
        lastPoint = point
        val value = point.checkedObjective
        lastAccepted = if (value != null) {
            publication.publish(rendering.render(point), value)
        } else {
            publication.publishWitness(rendering.render(point))
            true
        }
        return lastAccepted
    }
    val result = SourceSetup.execute(
        controls,
        SourceExecutionCallbacks(
            onLinearSourceIncumbent = { publish(it) },
            finite = FiniteSolveCallbacks({}, { improvement ->
                // Source publication precedes this callback within the serialized incumbent install.
                val value = lastPoint?.objective
                if (context.statistics && lastAccepted && value != null) {
                    output.onImprovement(improvement.workerLabel, value, improvement.elapsedMs)
                }
            }),
        ),
    )
    if (result is SourceExecutionResult.Finite) {
        when (val outcome = result.result.outcome) {
            FiniteSolveOutcome.PreparedOnly -> {
                printFiniteLinearSourcePreparation(result.result.preparation.problem)
                printPresolveDiagnostics(result.result.preparation.presolve)
                return
            }

            is FiniteSolveOutcome.DryRun -> {
                printErrorLine(outcome.heading)
                outcome.lines.forEach(::printErrorLine)
                return
            }

            is FiniteSolveOutcome.Completed -> Unit
        }
    }
    reportResult(
        linearSourceStatement(result, solvable.optimize, context.numerical, ::publish),
        output, publication, context.statistics, solvable.routingLpStats, solvable.routingElapsedMs,
    )
}

internal fun printFiniteLinearSourcePreparation(problem: Problem) {
    printErrorLine(
        "source preparation: factors ${problem.numFactors}, ints ${problem.numIntVars}, " +
            "reals ${problem.numRealVars}",
    )
    val groups = problem.factors.indices.groupBy { problem.factors[it]::class.simpleName ?: "?" }
    for ((name, indices) in groups.entries.sortedBy { it.key }) {
        val implied = indices.count { problem.impliedFactorMask?.get(it) == true }
        printErrorLine("source preparation factor $name: total=${indices.size}, implied=$implied")
    }
}
