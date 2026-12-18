package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.openInputBinary
import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.nl.AmplNlModel
import com.eignex.klause.formats.nl.amplNlSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRealProblem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.SourceAttachment
import kotlin.time.TimeSource

internal object AmplNlMode : CliMode {
    override val names = listOf("nl", "ampl-nl")
    override val extensions = listOf("nl")
    override fun newSession(): ModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.AMPL_NL) {
        override fun load(path: String, context: RunContext): Solvable {
            val start = TimeSource.Monotonic.markNow()
            resetOutput()
            val overrides = context.sourceOverrides(amplNlSemantics)
            val model = openInputBinary(path).use { AmplNl.parse(it, overrides) }
            describeObjective(model.sense, context)
            val source = model.source
            if (model.isNumericalPolynomial) {
                return solveNumericalQuadraticSource(source.semantics, emptyList(), context, start,
                    model::toNumericalPolynomialSource)
            }
            val elapsed = start.elapsedNow().inWholeMilliseconds
            if (source !is LinearSourceProblem) describeSource(source.semantics, emptyList(), context, analytic = true)
            val settings = context.config.problemSettings()
            return when (source) {
                is LinearSourceProblem -> solveSource(source, emptyList(), context, elapsed)

                is PolynomialRealProblem -> model.solveFormula(SourceAttachment(source, settings),
                    emptyMap(), source.realVarNames, context, elapsed)

                is NonlinearIntegerProblem -> model.solveFormula(SourceAttachment(source, settings),
                    source.intVarNames, source.realVarNames, context, elapsed)

                is TranscendentalProblem -> model.solveFormula(SourceAttachment(source, settings),
                    source.intVarNames, source.realVarNames, context, elapsed)

                else -> error("unknown NL source type")
            }
        }
    }
}

private fun AmplNlModel.solveFormula(
    attachment: SourceAttachment,
    integers: Map<String, Int>,
    reals: Map<String, Int>,
    context: RunContext,
    elapsed: Long,
): Solvable {
    val render: (OpenTheoryAssignment) -> String = { assignment ->
        buildString {
            append("v")
            for (index in 0 until variableCount) {
                val name = "x$index"
                val integer = integers[name]
                val value = if (integer != null) assignment.intValue(integer) else
                    assignment.realValue(reals.getValue(name))
                append(" $name=$value")
            }
        }
    }
    return attachedSourceSolvable(attachment, context, render, elapsed, objective, sense ?: ObjectiveSense.MINIMIZE)
}
