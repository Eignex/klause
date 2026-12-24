package com.eignex.klause.util

// Preparation cursors return null while work remains and their result once it is done. `awaitResult` is inline so that
// awaiting inside a loop allocates no continuation per call.
internal suspend inline fun <T : Any, R : Any> SequenceScope<R?>.awaitResult(cursor: Iterator<T?>): T {
    while (true) {
        cursor.next()?.let { return it }
        yield(null)
    }
}

internal fun <T : Any> Iterator<T?>.complete(): T {
    while (true) next()?.let { return it }
}
