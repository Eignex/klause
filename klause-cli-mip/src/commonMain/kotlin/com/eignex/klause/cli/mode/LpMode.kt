package com.eignex.klause.cli.mode
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolverModeSession
import com.eignex.klause.formats.lp.Lp
import com.eignex.klause.formats.lp.lpSemantics
import com.eignex.klause.ir.SourceFormat

@InternalKlauseApi
object LpMode : CliMode {
    override val names = listOf("lp")
    override val extensions = listOf("lp")
    override fun newSession(): SolverModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.LP) {
        override fun load(path: String, context: RunContext): Solvable {
            val model = context.readSource(path, lpSemantics) { source, overrides -> Lp.parse(source, overrides) }
            describeObjective(model.embeddedObjectiveSense, context)
            return solveDeferredMip(model, context, analyticOnDecline = model.hasFunctionConstraints)
        }
    }
}
