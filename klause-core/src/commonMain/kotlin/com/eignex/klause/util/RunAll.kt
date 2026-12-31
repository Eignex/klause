package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import kotlin.contracts.ExperimentalContracts
import kotlin.contracts.InvocationKind
import kotlin.contracts.contract

// Runs every action, then throws the first failure with the later ones suppressed.
@InternalKlauseApi
inline fun <T> Iterable<T>.runAll(action: (T) -> Unit) {
    var failure: Throwable? = null
    for (item in this) failure = failure.orFailureOf { action(item) }
    failure?.let { throw it }
}

// A cleanup failure must leave the action failure primary.
@OptIn(ExperimentalContracts::class)
@InternalKlauseApi
inline fun <T> cleanupOnFailure(cleanup: () -> Unit, action: () -> T): T {
    contract { callsInPlace(action, InvocationKind.EXACTLY_ONCE) }
    return withFinalizer({ it?.suppressing(cleanup) }, action)
}

// A non-local return must run the finalizer just like an ordinary return, with no primary failure.
@OptIn(ExperimentalContracts::class)
@Suppress("TooGenericExceptionCaught")
@InternalKlauseApi
inline fun <T> withFinalizer(finish: (Throwable?) -> Unit, action: () -> T): T {
    contract { callsInPlace(action, InvocationKind.EXACTLY_ONCE) }
    var failure: Throwable? = null
    try {
        return action()
    } catch (primary: Throwable) {
        failure = primary
        throw primary
    } finally {
        finish(failure)
    }
}

@InternalKlauseApi
inline fun <T> runFinally(last: () -> Unit, action: () -> T): T =
    withFinalizer({ it.suppressing(last) }, action)

// Runs `cleanup` while this failure, if any, is on its way out. The failure stays primary; a throwable cannot suppress
// itself.
@Suppress("TooGenericExceptionCaught")
@InternalKlauseApi
inline fun Throwable?.suppressing(cleanup: () -> Unit) {
    try {
        cleanup()
    } catch (caught: Throwable) {
        if (this == null) throw caught
        suppressSafely(caught)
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
