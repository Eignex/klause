package com.eignex.klause.cli

import com.eignex.klause.formats.nl.AmplNl
import com.eignex.klause.formats.nl.amplNlSemantics
import com.eignex.klause.ir.SourceFormat
import com.eignex.util.io.openTextFile
import com.eignex.util.io.useSource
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
            val source = openTextFile(path).useSource { AmplNl.parse(it, overrides) }
            return solveSource(source, emptyList(), common, start.elapsedNow().inWholeMilliseconds)
        }
    }
}
