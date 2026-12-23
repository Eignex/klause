package com.eignex.klause.cli

import java.io.File
import kotlin.test.assertEquals

// Runs the CLI with `args` followed by the path of a file that holds `text`, and returns its standard output.
internal fun solveSource(suffix: String, text: String, vararg args: String): String {
    val file = File.createTempFile("klause-source", suffix)
    try {
        file.writeText(text)
        return captureStdout { assertEquals(0, runCli(arrayOf(*args, file.absolutePath))) }
    } finally {
        file.delete()
    }
}

internal fun solveMip(
    text: String,
    vararg args: String,
    suffix: String = ".mps",
    engine: String? = "cp",
): String {
    val selection = if (engine == null) emptyArray() else arrayOf("-e", engine)
    return solveSource(suffix, text, "-p", "1", *selection, *args)
}

internal fun reportedObjective(output: String): Double =
    output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()
