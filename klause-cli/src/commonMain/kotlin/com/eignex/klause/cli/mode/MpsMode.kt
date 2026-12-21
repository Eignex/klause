package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.openInputText
import com.eignex.klause.formats.mps.Mps
import com.eignex.klause.formats.mps.mpsSemantics
import com.eignex.klause.ir.SourceFormat
import com.eignex.util.io.useSource
import kotlin.time.TimeSource

internal object MpsMode : CliMode {
    override val names = listOf("mps")
    override val extensions = listOf("mps", "qps")
    override fun newSession(): ModeSession = Session()

    private class Session : LinearSourceSession(SourceFormat.MPS) {
        override fun load(path: String, context: RunContext): Solvable {
            val start = TimeSource.Monotonic.markNow()
            resetOutput()
            val overrides = context.sourceOverrides(mpsSemantics)
            val parsed = openInputText(path).useSource { Mps.parse(it, overrides) }
            return solveDeferredMip(parsed, context, start, analyticOnDecline = parsed.hasFunctionConstraints)
        }
    }
}
