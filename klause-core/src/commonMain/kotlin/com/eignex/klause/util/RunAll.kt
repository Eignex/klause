package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi

// Runs every action, then throws the first failure with the later ones suppressed.
@Suppress("TooGenericExceptionCaught")
@InternalKlauseApi
inline fun <T> Iterable<T>.runAll(action: (T) -> Unit) {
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

// Runs `action`, then `last` however `action` ends. A failure of `last` is suppressed into that of `action`.
@Suppress("TooGenericExceptionCaught")
@InternalKlauseApi
inline fun <T> runFinally(last: () -> Unit, action: () -> T): T {
    var failure: Throwable? = null
    try {
        return action()
    } catch (primary: Throwable) {
        failure = primary
        throw primary
    } finally {
        failure.suppressing(last)
    }
}

// Runs `cleanup` while this failure, if any, is on its way out. The failure stays primary; a throwable cannot suppress
// itself.
@Suppress("TooGenericExceptionCaught")
@InternalKlauseApi
inline fun Throwable?.suppressing(cleanup: () -> Unit) {
    try {
        cleanup()
    } catch (caught: Throwable) {
        if (this == null) throw caught
        if (caught !== this) addSuppressed(caught)
    }
}

// Suppresses `secondary` where recording it may itself fail under heap exhaustion; this failure stays intact.
@Suppress("TooGenericExceptionCaught")
@InternalKlauseApi
fun Throwable.suppressSafely(secondary: Throwable) {
    if (secondary === this) return
    try {
        addSuppressed(secondary)
    } catch (_: Throwable) {
        return
    }
}

@InternalKlauseApi
fun runAll(vararg actions: () -> Unit) = actions.asList().runAll { it() }

// Runs `cleanup` and returns the failure to report: this one, or else that of `cleanup`.
@Suppress("TooGenericExceptionCaught")
@InternalKlauseApi
inline fun Throwable?.orFailureOf(cleanup: () -> Unit): Throwable? = try {
    cleanup()
    this
} catch (caught: Throwable) {
    this?.suppressSafely(caught)
    this ?: caught
}
