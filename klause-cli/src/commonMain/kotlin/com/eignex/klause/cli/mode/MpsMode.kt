package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.driver.interruptedSolvable
import com.eignex.klause.cli.driver.mipFunctionSolvable
import com.eignex.klause.cli.openInputText
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsModel
import com.eignex.klause.formats.mps.functionSource
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.formats.mps.numericalFunctionSource
import com.eignex.klause.formats.mps.toLinearSourceProblem
import com.eignex.klause.formats.mps.toProblem
import com.eignex.klause.formats.mps.toQuadraticSourceProblem
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.util.io.useSource
import kotlin.time.TimeSource

internal object MpsMode : CliMode {
    override val names = listOf("mps")
    override val extensions = listOf("mps", "qps")
    override fun newSession(): ModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.MPS) {
        override fun load(path: String, context: RunContext): Solvable {
            val start = TimeSource.Monotonic.markNow()
            resetOutput()
            val overrides = context.sourceOverrides(mpsSemantics)
            val parsed = openInputText(path).useSource { Mps.parse(it, overrides) }
            if (parsed.hasFunctionConstraints) {
                val policy = parsed.semantics.resolve(overrides)
                if (policy.relaxesFeasibility) {
                    return solveNumericalQuadraticSource(policy, parsed.rowNames, context, start) {
                        parsed.numericalFunctionSource(overrides, it)
                    }
                }
                val elapsed = start.elapsedNow().inWholeMilliseconds
                describeSource(policy, parsed.rowNames, context, analytic = true)
                val source = checkNotNull(parsed.functionSource(context.config.problemSettings(), overrides))
                return mipFunctionSolvable(source, context, elapsed)
            }
            if (parsed.isQuadratic) {
                val elapsed = start.elapsedNow().inWholeMilliseconds
                val policy = parsed.semantics.resolve(overrides)
                if (policy.relaxesFeasibility) {
                    return solveNumericalQuadraticSource(policy, parsed.constraints.map { it.name }, context, start) {
                        parsed.toQuadraticSourceProblem(overrides, it)
                    }
                }
                describeSource(policy, emptyList(), context)
                return quadraticSolvable(parsed, context, overrides, elapsed)
            }
            return context.routingPreparationCancellation().use { scope ->
                val stop = scope.control
                val source = parsed.toLinearSourceProblem(cancellation = stop) ?: return interruptedSolvable(
                    if (stop()) TerminationReason.Timeout else TerminationReason.Cancelled,
                    start.elapsedNow().inWholeMilliseconds,
                )
                warnDroppedCoefficients(parsed, source, context.diagnostic)
                solveSource(source, parsed.constraints.map { it.name }, context, start.elapsedNow().inWholeMilliseconds)
            }
        }
    }
}

private fun quadraticSolvable(
    parsed: MpsModel,
    context: RunContext,
    overrides: SemanticOverrides,
    elapsedMs: Long,
): Solvable {
    val compiled = parsed.toProblem(context.config.problemSettings(), overrides)
    fun render(point: OpenTheoryAssignment): String = buildString {
        append("v")
        for (column in compiled.columns) {
            val value = when {
                column.real -> point.realValue(column.id)
                column.bool -> if (point.boolValue(column.id)) "1" else "0"
                else -> point.intValue(column.id)
            }
            append(" ${column.name}=$value")
        }
    }
    return attachedSourceSolvable(SourceAttachment(compiled.model), context, ::render, elapsedMs,
        sense = if (compiled.maximize) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE,
        quadraticObjective = compiled.objective?.toQuadraticObjectiveSpec(),
        renderFinite = { render(OpenTheoryAssignment.Sampled(it)) })
}

// A dropped entry changes the rows every engine and check reads, so the caller learns how many went and how
// to keep them.
private fun warnDroppedCoefficients(parsed: MpsModel, source: LinearSourceProblem, diagnostic: (String) -> Unit) {
    val threshold = source.semantics.effective.magnitudes?.smallCoefficient ?: return
    val rows = source.rows
    var dropped = 0L
    for ((index, row) in parsed.constraints.withIndex()) dropped += row.indices.size - rows[index].terms.size
    if (dropped == 0L) return
    diagnostic(
        "klause-cli: warning: dropped $dropped MPS constraint coefficients of magnitude at most " +
            "${threshold.numerator}/${threshold.denominator}; --source-small-coefficient 0 keeps them and " +
            "--source-small-coefficient <N> sets a higher or lower threshold",
    )
}
