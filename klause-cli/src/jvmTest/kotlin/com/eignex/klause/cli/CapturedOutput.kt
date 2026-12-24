package com.eignex.klause.cli

import java.io.ByteArrayOutputStream
import java.io.PrintStream
import kotlin.test.assertTrue

internal fun captureStdout(block: () -> Unit): String = captureOutput(System.out, System::setOut, block)

internal fun captureStderr(block: () -> Unit): String = captureOutput(System.err, System::setErr, block)

private fun captureOutput(previous: PrintStream, install: (PrintStream) -> Unit, block: () -> Unit): String {
    val bytes = ByteArrayOutputStream()
    PrintStream(bytes, false, Charsets.UTF_8).use { stream ->
        install(stream)
        try {
            block()
        } finally {
            install(previous)
        }
    }
    return bytes.toString(Charsets.UTF_8)
}

// Each of `lines` is a whole line of `output`.
internal fun assertPrints(output: String, vararg lines: String) {
    for (line in lines) assertTrue(line in output.lines(), "no line $line in:\n$output")
}

// Each of `parts` occurs somewhere in `output`.
internal fun assertMentions(output: String, vararg parts: String) {
    for (part in parts) assertTrue(part in output, "no $part in:\n$output")
}
