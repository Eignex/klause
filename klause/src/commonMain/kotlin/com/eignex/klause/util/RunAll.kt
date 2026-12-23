package com.eignex.klause.util

// Runs every action, then throws the first failure with the later ones suppressed.
@Suppress("TooGenericExceptionCaught")
internal inline fun <T> Iterable<T>.runAll(action: (T) -> Unit) {
    var failure: Throwable? = null
    for (item in this) {
        try {
            action(item)
        } catch (caught: Throwable) {
            if (failure == null) failure = caught else failure.addSuppressed(caught)
        }
    }
    failure?.let { throw it }
}

internal fun runAll(vararg actions: () -> Unit) = actions.asList().runAll { it() }
