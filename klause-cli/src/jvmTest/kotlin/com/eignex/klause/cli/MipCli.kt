package com.eignex.klause.cli

import java.io.File
import kotlin.test.assertEquals

// A file that holds `text` until the JVM exits.
internal fun sourceFile(suffix: String, text: String): File = File.createTempFile("klause-source", suffix).apply {
    deleteOnExit()
    writeText(text)
}

// The standard output of a CLI run that exits with code 0.
internal fun acceptedCli(vararg args: String): String {
    var code = -1
    val output = captureStdout { code = runCli(arrayOf(*args)) }
    assertEquals(0, code, output)
    return output
}

// The standard error of a CLI run that exits with the usage error code 2.
internal fun refusedCli(vararg args: String): String {
    var code = -1
    val error = captureStderr { code = runCli(arrayOf(*args)) }
    assertEquals(2, code, error)
    return error
}

// Runs the CLI with `args` followed by the path of a file that holds `text`, and returns its standard output.
internal fun solveSource(suffix: String, text: String, vararg args: String): String {
    val file = File.createTempFile("klause-source", suffix)
    try {
        file.writeText(text)
        return acceptedCli(*args, file.absolutePath)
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
