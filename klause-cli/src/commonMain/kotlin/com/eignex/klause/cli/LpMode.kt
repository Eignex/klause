package com.eignex.klause.cli

import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.lp.lpSemantics
import com.eignex.klause.ir.SourceFormat
import com.eignex.util.io.openTextFile
import com.eignex.util.io.useSource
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
            if (model.hasFunctionConstraints) {
                if (model.semantics.relaxesFeasibility) {
                    return solveNumericalQuadraticSource(model.semantics, model.rowNames, common, start,
                        model::numericalFunctionSource)
                }
                val elapsed = start.elapsedNow().inWholeMilliseconds
                describeSource(model.semantics, model.rowNames, common, analytic = true)
                val source = checkNotNull(model.functionSource(common.config.problemSettings()))
                return mipFunctionSolvable(source, common, elapsed)
            }
            return solveSource(model.source, model.rowNames, common, start.elapsedNow().inWholeMilliseconds)
        }
    }
}
