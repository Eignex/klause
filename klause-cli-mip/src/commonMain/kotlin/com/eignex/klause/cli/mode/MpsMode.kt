package com.eignex.klause.cli.mode
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolverModeSession
import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.MpsLoweringException
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.SourceFormat

@InternalKlauseApi
object MpsMode : CliMode {
    override val names = listOf("mps")
    override val extensions = listOf("mps", "qps")
    override fun newSession(): SolverModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.MPS) {
        override fun load(path: String, context: RunContext): Solvable = try {
            val parsed = context.readSource(path, mpsSemantics) { source, overrides -> Mps.parse(source, overrides) }
            solveDeferredMip(parsed, context, analyticOnDecline = parsed.hasFunctionConstraints)
        } catch (e: MpsLoweringException) {
            throw FormatException("MPS", e.message.orEmpty().removePrefix("MPS: "), e)
        }
    }
}
