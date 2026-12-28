package com.eignex.klause.util

// Preparation cursors return null while work remains and their result once it is done. `awaitResult` is inline so that
// awaiting inside a loop allocates no continuation per call.
internal suspend inline fun <T : Any, R : Any> SequenceScope<R?>.awaitResult(cursor: Iterator<T?>): T =
    awaitNext { cursor.next() }

internal suspend inline fun <T : Any, R : Any> SequenceScope<R?>.awaitNext(next: () -> T?): T {
    while (true) {
        next()?.let { return it }
        yield(null)
    }
}

internal fun <T : Any> Iterator<T?>.complete(): T {
    while (true) next()?.let { return it }
}

// Hands over a value after pausing, which makes a large allocation a step of its own.
internal suspend inline fun <T, V> SequenceScope<T?>.paused(value: V): V {
    yield(null)
    return value
}
