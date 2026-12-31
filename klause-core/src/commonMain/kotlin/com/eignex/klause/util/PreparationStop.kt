@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.ExperimentalAtomicApi

internal class EncodingPreparationCancellation(private val parent: ExecutionControl) : ExecutionControl(parent) {
    override val containingStop get() = parent
    private val stopped = AtomicBoolean(false)

    override fun isCancelled(): Boolean {
        if (stopped.load()) return true
        if (parent()) stopped.store(true)
        return stopped.load()
    }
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
