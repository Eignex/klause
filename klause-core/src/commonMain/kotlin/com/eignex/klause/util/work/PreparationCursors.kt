package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi

// Preparation cursors return null while work remains and their result once it is done. `awaitResult` is inline so that
// awaiting inside a loop allocates no continuation per call.
@InternalKlauseApi
suspend inline fun <T : Any, R : Any> SequenceScope<R?>.awaitResult(cursor: Iterator<T?>): T =
    awaitNext { cursor.next() }

@InternalKlauseApi
suspend inline fun <T : Any, R : Any> SequenceScope<R?>.awaitNext(next: () -> T?): T {
    while (true) {
        next()?.let { return it }
        yield(null)
    }
}

@InternalKlauseApi
fun <T : Any> Iterator<T?>.complete(): T {
    while (true) next()?.let { return it }
}

// Hands over a value after pausing, which makes a large allocation a step of its own.
@InternalKlauseApi
suspend inline fun <T, V> SequenceScope<T?>.paused(value: V): V {
    yield(null)
    return value
}

// Runs a nested preparation inside this one, pausing after each of its steps. Inline, so it adds no frame to resume.
@InternalKlauseApi
suspend inline fun <T, R : Any> SequenceScope<T?>.prepared(steps: Sequence<R?>): R {
    var result: R? = null
    for (next in steps) {
        if (next != null) result = next
        yield(null)
    }
    return checkNotNull(result)
}
