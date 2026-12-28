package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.SourceFormat

internal object MpsMode : CliMode {
    override val names = listOf("mps")
    override val extensions = listOf("mps", "qps")
    override fun newSession(): ModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.MPS) {
        override fun load(path: String, context: RunContext): Solvable {
            val parsed = context.readSource(path, mpsSemantics) { source, overrides -> Mps.parse(source, overrides) }
            return solveDeferredMip(parsed, context, analyticOnDecline = parsed.hasFunctionConstraints)
        }
    }
}
