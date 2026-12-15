package com.eignex.klause.cli

import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.lp.LpModel
import com.eignex.klause.formats.lp.lpSemantics
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.Term
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.util.io.openTextFile
import com.eignex.util.io.useSource
import kotlin.time.TimeMark
import kotlin.time.TimeSource

internal object LpMode : CliMode {
    override val names = listOf("lp")
    override val extensions = listOf("lp")
    override fun newSession(): ModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.LP) {
        override fun load(path: String, common: CommonOptions): Solvable {
            val start = TimeSource.Monotonic.markNow()
            resetOutput()
            val overrides = common.sourceOverrides(lpSemantics)
            val model = openTextFile(path).useSource { Lp.parse(it, overrides) }
            describeObjective(model.objectiveSense)
            if (model.hasFunctionConstraints) {
                if (model.semantics.relaxesFeasibility) {
                    return solveNumericalQuadraticSource(model.semantics, model.rowNames, common, start,
                        model::numericalFunctionSource)
                }
                describeSource(model.semantics, model.rowNames, common, analytic = true)
                return common.routingPreparationCancellation().use { scope ->
                    val source = model.functionSource(common.config.problemSettings(), scope.control)
                    val elapsed = start.elapsedNow().inWholeMilliseconds
                    if (source == null) interruptedSolvable(TerminationReason.Timeout, elapsed)
                    else mipFunctionSolvable(source, common, elapsed)
                }
            }
            if (model.isQuadratic) {
                if (model.semantics.relaxesFeasibility) {
                    return solveNumericalQuadraticSource(model.semantics, model.rowNames, common, start,
                        model::toQuadraticSourceProblem)
                }
                describeSource(model.semantics, model.rowNames, common)
                return exactQuadraticSolvable(model, common, start)
            }
            return solveSource(model.source, model.rowNames, common, start.elapsedNow().inWholeMilliseconds)
        }
    }
}

private fun exactQuadraticSolvable(model: LpModel, common: CommonOptions, start: TimeMark): Solvable {
    val compiled = common.routingPreparationCancellation().use { scope ->
        model.exactQuadraticModel(common.config.problemSettings(), scope.control)
    }
    val elapsed = start.elapsedNow().inWholeMilliseconds
    if (compiled == null) return interruptedSolvable(TerminationReason.Timeout, elapsed)
    fun render(point: OpenTheoryAssignment): String = buildString {
        append("v")
        for ((name, column) in compiled.columns) {
            val value = if (Term.isReal(column)) point.realValue(Term.realVar(column))
            else point.intValue(Term.intVar(column))
            append(" $name=$value")
        }
    }
    return attachedSourceSolvable(SourceAttachment(compiled.model), common, ::render, elapsed,
        sense = compiled.sense, quadraticObjective = compiled.objective?.toQuadraticObjectiveSpec(),
        renderFinite = { render(OpenTheoryAssignment.Sampled(it)) })
}
