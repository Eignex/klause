package com.eignex.klause.util

// Runs every action, then throws the first failure with the later ones suppressed.
@Suppress("TooGenericExceptionCaught")
internal inline fun <T> Iterable<T>.runAll(action: (T) -> Unit) {
    var failure: Throwable? = null
    for (item in this) {
        try {
            action(item)
        } catch (caught: Throwable) {
            if (failure == null) failure = caught else if (failure !== caught) failure.addSuppressed(caught)
        }
    }
    failure?.let { throw it }
}

// Runs `cleanup` while this failure is on its way out. The failure stays primary; a throwable cannot suppress itself.
@Suppress("TooGenericExceptionCaught")
internal inline fun Throwable.suppressing(cleanup: () -> Unit) {
    try {
        cleanup()
    } catch (caught: Throwable) {
        if (caught !== this) addSuppressed(caught)
    }
}

internal fun runAll(vararg actions: () -> Unit) = actions.asList().runAll { it() }
