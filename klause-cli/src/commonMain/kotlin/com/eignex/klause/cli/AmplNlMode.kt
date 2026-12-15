package com.eignex.klause.cli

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
import com.eignex.util.io.openBinaryFile
import kotlin.time.TimeSource

internal object AmplNlMode : CliMode {
    override val names = listOf("nl", "ampl-nl")
    override val extensions = listOf("nl")
    override fun newSession(): ModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.AMPL_NL) {
        override fun load(path: String, common: CommonOptions): Solvable {
            val start = TimeSource.Monotonic.markNow()
            resetOutput()
            val overrides = common.sourceOverrides(amplNlSemantics)
            val model = openBinaryFile(path).use { AmplNl.parse(it, overrides) }
            describeObjective(model.sense)
            val source = model.source
            if (model.isNumericalPolynomial) {
                return solveNumericalQuadraticSource(source.semantics, emptyList(), common, start,
                    model::toNumericalPolynomialSource)
            }
            val elapsed = start.elapsedNow().inWholeMilliseconds
            if (source !is LinearSourceProblem) describeSource(source.semantics, emptyList(), common, analytic = true)
            val settings = common.config.problemSettings()
            return when (source) {
                is LinearSourceProblem -> solveSource(source, emptyList(), common, elapsed)

                is PolynomialRealProblem -> model.solveFormula(SourceAttachment(source, settings),
                    emptyMap(), source.realVarNames, common, elapsed)

                is NonlinearIntegerProblem -> model.solveFormula(SourceAttachment(source, settings),
                    source.intVarNames, source.realVarNames, common, elapsed)

                is TranscendentalProblem -> model.solveFormula(SourceAttachment(source, settings),
                    source.intVarNames, source.realVarNames, common, elapsed)

                else -> error("unknown NL source type")
            }
        }
    }
}

private fun AmplNlModel.solveFormula(
    attachment: SourceAttachment,
    integers: Map<String, Int>,
    reals: Map<String, Int>,
    common: CommonOptions,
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
    return attachedSourceSolvable(attachment, common, render, elapsed, objective, sense ?: ObjectiveSense.MINIMIZE)
}
