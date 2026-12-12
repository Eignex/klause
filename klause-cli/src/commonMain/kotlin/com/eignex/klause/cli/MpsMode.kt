package com.eignex.klause.cli

import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsModel
import com.eignex.klause.formats.mps.functionSource
import com.eignex.klause.formats.mps.mpsSemantics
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
import com.eignex.util.io.openTextFile
import com.eignex.util.io.useSource
import kotlin.time.TimeSource

internal object MpsMode : CliMode {
    override val names = listOf("mps")
    override val extensions = listOf("mps", "qps")
    override fun newSession(): ModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.MPS) {
        override fun load(path: String, common: CommonOptions): Solvable {
            val start = TimeSource.Monotonic.markNow()
            resetOutput()
            val overrides = common.sourceOverrides(mpsSemantics)
            val parsed = openTextFile(path).useSource { Mps.parse(it, overrides) }
            if (parsed.hasFunctionConstraints) {
                val elapsed = start.elapsedNow().inWholeMilliseconds
                val policy = parsed.semantics.resolve(overrides)
                describeSource(policy, emptyList(), common, analytic = true)
                if (policy.relaxesFeasibility) return interruptedSolvable(TerminationReason.Unsupported, elapsed)
                val source = checkNotNull(parsed.functionSource(common.config.problemSettings(), overrides))
                return mipFunctionSolvable(source, common, elapsed)
            }
            if (parsed.isQuadratic) {
                val elapsed = start.elapsedNow().inWholeMilliseconds
                val policy = parsed.semantics.resolve(overrides)
                if (policy.relaxesFeasibility) return common.routingPreparationCancellation().use { scope ->
                    val stop = scope.control
                    val source = parsed.toQuadraticSourceProblem(overrides, stop) ?: return interruptedSolvable(
                        if (stop()) TerminationReason.Timeout else TerminationReason.Cancelled,
                        start.elapsedNow().inWholeMilliseconds,
                    )
                    solveSource(source, parsed.constraints.map { it.name }, common,
                        start.elapsedNow().inWholeMilliseconds)
                }
                describeSource(policy, emptyList(), common)
                return quadraticSolvable(parsed, common, overrides, elapsed)
            }
            return common.routingPreparationCancellation().use { scope ->
                val stop = scope.control
                val source = parsed.toLinearSourceProblem(cancellation = stop) ?: return interruptedSolvable(
                    if (stop()) TerminationReason.Timeout else TerminationReason.Cancelled,
                    start.elapsedNow().inWholeMilliseconds,
                )
                warnDroppedCoefficients(parsed, source, common.diagnostic)
                solveSource(source, parsed.constraints.map { it.name }, common, start.elapsedNow().inWholeMilliseconds)
            }
        }
    }
}

private fun quadraticSolvable(
    parsed: MpsModel,
    common: CommonOptions,
    overrides: SemanticOverrides,
    elapsedMs: Long,
): Solvable {
    val compiled = parsed.toProblem(common.config.problemSettings(), overrides)
    fun render(point: OpenTheoryAssignment): String = buildString {
        append("v")
        for (column in compiled.columns) {
            val value = if (column.real) point.realValue(column.id) else point.intValue(column.id)
            append(" ${column.name}=$value")
        }
    }
    return attachedSourceSolvable(SourceAttachment(compiled.model), common, ::render, elapsedMs,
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
