package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.driver.interruptedSolvable
import com.eignex.klause.cli.driver.mipFunctionSolvable
import com.eignex.klause.cli.openInputText
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.lp.LpModel
import com.eignex.klause.formats.lp.lpSemantics
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.Term
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.util.io.useSource
import kotlin.time.TimeMark
import kotlin.time.TimeSource

internal object LpMode : CliMode {
    override val names = listOf("lp")
    override val extensions = listOf("lp")
    override fun newSession(): ModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.LP) {
        override fun load(path: String, context: RunContext): Solvable {
            val start = TimeSource.Monotonic.markNow()
            resetOutput()
            val overrides = context.sourceOverrides(lpSemantics)
            val model = openInputText(path).useSource { Lp.parse(it, overrides) }
            describeObjective(model.objectiveSense, context)
            if (model.hasFunctionConstraints) {
                if (model.semantics.relaxesFeasibility) {
                    return solveNumericalQuadraticSource(model.semantics, model.rowNames, context, start,
                        model::numericalFunctionSource)
                }
                describeSource(model.semantics, model.rowNames, context, analytic = true)
                return context.routingPreparationCancellation().use { scope ->
                    val source = model.functionSource(context.config.problemSettings(), scope.control)
                    val elapsed = start.elapsedNow().inWholeMilliseconds
                    if (source == null) interruptedSolvable(TerminationReason.Timeout, elapsed)
                    else mipFunctionSolvable(source, context, elapsed)
                }
            }
            if (model.isQuadratic) {
                if (model.semantics.relaxesFeasibility) {
                    return solveNumericalQuadraticSource(model.semantics, model.rowNames, context, start,
                        model::toQuadraticSourceProblem)
                }
                describeSource(model.semantics, model.rowNames, context)
                return exactQuadraticSolvable(model, context, start)
            }
            return solveSource(model.source, model.rowNames, context, start.elapsedNow().inWholeMilliseconds)
        }
    }
}

private fun exactQuadraticSolvable(model: LpModel, context: RunContext, start: TimeMark): Solvable {
    val compiled = context.routingPreparationCancellation().use { scope ->
        model.exactQuadraticModel(context.config.problemSettings(), scope.control)
    }
    val elapsed = start.elapsedNow().inWholeMilliseconds
    if (compiled == null) return interruptedSolvable(TerminationReason.Timeout, elapsed)
    fun render(point: OpenTheoryAssignment): String = buildString {
        append("v")
        for ((name, column) in compiled.columns) {
            val value = when {
                Term.isReal(column) -> point.realValue(Term.realVar(column))
                Term.isBool(column) -> {
                    val lit = Term.lit(column)
                    if (Lit.evaluate(lit, point.boolValue(Lit.variable(lit)))) "1" else "0"
                }
                else -> point.intValue(Term.intVar(column))
            }
            append(" $name=$value")
        }
    }
    return attachedSourceSolvable(SourceAttachment(compiled.model), context, ::render, elapsed,
        sense = compiled.sense, quadraticObjective = compiled.objective?.toQuadraticObjectiveSpec(),
        renderFinite = { render(OpenTheoryAssignment.Sampled(it)) })
}
