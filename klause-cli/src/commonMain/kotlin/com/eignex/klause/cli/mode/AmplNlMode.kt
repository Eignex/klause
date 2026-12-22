package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.openInputBinary
import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.nl.amplNlSemantics
import com.eignex.klause.ir.SourceFormat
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
            describeObjective(model.embeddedObjectiveSense, context)
            return solveDeferredMip(model, context, start, analyticOnDecline = true)
        }
    }
}
