package com.eignex.klause.cli

import com.eignex.klause.InternalKlauseApi

// Thrown rather than exiting in place so argument parsing stays testable; `runCli` prints it and exits 2.
@InternalKlauseApi
class CliUsageException(message: String) : RuntimeException(message)

// Wraps file-open and read failures so missing/unreadable paths report cleanly with exit code 2.
@InternalKlauseApi
class CliIoException(message: String, cause: Throwable? = null) : RuntimeException(message, cause)

@InternalKlauseApi
fun usageError(msg: String): Nothing = throw CliUsageException(msg)
