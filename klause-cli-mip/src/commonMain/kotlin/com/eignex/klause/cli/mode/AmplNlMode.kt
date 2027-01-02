package com.eignex.klause.cli.mode
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolverModeSession
import com.eignex.klause.cli.openInputBinary
import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.nl.amplNlSemantics
import com.eignex.klause.ir.SourceFormat

@InternalKlauseApi
object AmplNlMode : CliMode {
    override val names = listOf("nl", "ampl-nl")
    override val extensions = listOf("nl")
    override fun newSession(): SolverModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.AMPL_NL) {
        override fun load(path: String, context: RunContext): Solvable {
            val overrides = context.sourceOverrides(amplNlSemantics)
            val model = openInputBinary(path).use { AmplNl.parse(it, overrides) }
            context.clock.sourceRead()
            describeObjective(model.embeddedObjectiveSense, context)
            return solveDeferredMip(model, context, analyticOnDecline = true)
        }
    }
}
