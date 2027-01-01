package com.eignex.klause.cli

import co.touchlab.kermit.LogWriter
import co.touchlab.kermit.Logger
import co.touchlab.kermit.Severity
import co.touchlab.kermit.StaticConfig
import com.eignex.klause.InternalKlauseApi
import com.eignex.util.process.printErrorLine

// With `-v` off the minimum severity is Assert, so nothing the CLI emits passes and hot paths stay cheap.
private class DiagnosticCommentWriter(
    private val prefix: String,
    private val emit: (String) -> Unit,
) : LogWriter() {
    override fun log(severity: Severity, message: String, tag: String, throwable: Throwable?) {
        emit("$prefix $message")
        throwable?.let { emit("$prefix ${it.stackTraceToString()}") }
    }
}

@InternalKlauseApi
fun cliLogger(
    verbose: Boolean,
    emit: (String) -> Unit = ::printErrorLine,
    commentPrefix: String = "%",
): Logger = Logger(
    config = StaticConfig(
        minSeverity = if (verbose) Severity.Verbose else Severity.Assert,
        logWriterList = listOf(DiagnosticCommentWriter(commentPrefix, emit)),
    ),
    tag = "klause-cli",
)
