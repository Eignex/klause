package com.eignex.klause.cli.minizinc

internal expect fun defaultMiniZincDir(): String

internal expect fun detectSelfExecutablePath(): String?

internal expect fun ensureDirectory(path: String)

internal expect fun writeTextFile(path: String, content: String)

internal expect fun deleteFileIfExists(path: String): Boolean

internal expect fun deleteDirectoryRecursively(path: String): Boolean

internal expect fun pathSeparator(): String
