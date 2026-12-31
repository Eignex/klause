package com.eignex.klause.cli

import java.io.File
import java.io.InputStream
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

internal val functionWork = arrayOf("--param", "nra-work-limit=100000")

internal fun solveLp(text: String, vararg args: String, engine: String = "cp"): String =
    solveNumerical(".lp", text, *args, engine = engine)

internal fun solveNumerical(suffix: String, text: String, vararg args: String, engine: String = "cp"): String =
    solveMip(text, "--param", "node-limit=100", *args, suffix = suffix, engine = engine)

// An LP source with one general constraint. A section without content is left out, except `Subject To`.
internal fun lpSource(
    constraint: String,
    vararg bounds: String,
    maximize: String? = null,
    minimize: String? = null,
    row: String? = null,
    generals: String? = null,
    binaries: String? = null,
): String = listOfNotNull(
    maximize?.let { "Maximize\n    $it" },
    minimize?.let { "Minimize\n    $it" },
    "Subject To",
    row?.let { "    $it" },
    bounds.takeIf { it.isNotEmpty() }?.joinToString("\n    ", prefix = "Bounds\n    "),
    "General Constraints\n    $constraint",
    generals?.let { "Generals\n    $it" },
    binaries?.let { "Binaries\n    $it" },
    "End",
).joinToString("\n")

internal fun reportedObjective(output: String): Double =
    output.lineSequence().last { it.startsWith("o ") }.substringAfter("o ").toDouble()

// Runs [block] with [text] on standard input and calls [onRead] when the input is first read.
internal fun <T> withStdin(text: String, onRead: () -> Unit, block: () -> T): T {
    val previous = System.`in`
    val bytes = text.byteInputStream()
    var unread = true
    System.setIn(object : InputStream() {
        override fun read(): Int = ByteArray(1).let { if (read(it, 0, 1) < 0) -1 else it[0].toInt() and 0xff }

        override fun read(b: ByteArray, off: Int, len: Int): Int {
            if (unread) onRead()
            unread = false
            return bytes.read(b, off, len)
        }
    })
    return try {
        block()
    } finally {
        System.setIn(previous)
    }
}
