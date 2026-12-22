package com.eignex.klause.cli

import java.io.File
import kotlin.test.assertEquals

internal fun solveMip(
    text: String,
    vararg args: String,
    suffix: String = ".mps",
    engine: String? = "cp",
): String {
    val file = File.createTempFile("klause-mip", suffix)
    try {
        file.writeText(text)
        val selection = if (engine == null) emptyArray() else arrayOf("-e", engine)
        return captureStdout {
            assertEquals(0, runCli(arrayOf("-p", "1", *selection, *args, file.absolutePath)))
        }
    } finally {
        file.delete()
    }
}
