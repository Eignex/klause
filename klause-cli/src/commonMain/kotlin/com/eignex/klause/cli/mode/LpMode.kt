package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.openInputText
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.lp.lpSemantics
import com.eignex.klause.ir.SourceFormat
import com.eignex.util.io.useSource

internal object LpMode : CliMode {
    override val names = listOf("lp")
    override val extensions = listOf("lp")
    override fun newSession(): ModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.LP) {
        override fun load(path: String, context: RunContext): Solvable {
            resetOutput()
            val overrides = context.sourceOverrides(lpSemantics)
            val model = openInputText(path).useSource { Lp.parse(it, overrides) }
            context.clock.sourceRead()
            describeObjective(model.embeddedObjectiveSense, context)
            return solveDeferredMip(model, context, analyticOnDecline = model.hasFunctionConstraints)
        }
    }
}
