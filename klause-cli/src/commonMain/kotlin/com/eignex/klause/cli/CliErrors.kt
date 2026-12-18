package com.eignex.klause.cli

// Thrown rather than exiting in place so argument parsing stays testable; [runCli] prints it and exits 2.
internal class CliUsageException(message: String) : RuntimeException(message)

// Wraps file-open and read failures so missing/unreadable paths report cleanly with exit code 2.
internal class CliIoException(message: String, cause: Throwable? = null) : RuntimeException(message, cause)

internal fun usageError(msg: String): Nothing = throw CliUsageException(msg)
