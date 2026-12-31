@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.ExperimentalAtomicApi

@InternalKlauseApi
fun ExecutionControl.encodingPreparationScope(): ExecutionControl =
    if (this is EncodingPreparationCancellation) this else EncodingPreparationCancellation(this)

// Polling the parent before its scope can consume a transient stop without latching it.
@InternalKlauseApi
fun ExecutionControl.withPreparationStop(stop: ExecutionControl): ExecutionControl {
    if (this === stop || (stop is EncodingPreparationCancellation && this === stop.containingStop)) return stop
    return this or stop
}

private class EncodingPreparationCancellation(private val parent: ExecutionControl) : ExecutionControl(parent) {
    override val containingStop get() = parent
    private val stopped = AtomicBoolean(false)

    override fun isCancelled(): Boolean {
        if (stopped.load()) return true
        if (parent()) stopped.store(true)
        return stopped.load()
    }

    override fun deadline() = parent.deadline()
    override val accounting get() = parent.accounting
    override val admission get() = admissionFrom(parent)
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
