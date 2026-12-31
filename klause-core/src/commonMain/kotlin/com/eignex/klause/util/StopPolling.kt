package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.jvm.JvmField

@InternalKlauseApi
class StopPolling(@JvmField val quantum: Int = STOP_POLL_INTERVAL) {
    @JvmField var remaining = 0

    fun reset() {
        remaining = 0
    }

    fun rearm() {
        remaining = quantum
    }

    @Suppress("NOTHING_TO_INLINE") // JVM callers use the owned fields without accessor or C1 inline depth costs.
    inline fun due(work: Int): Boolean {
        remaining -= work
        if (remaining > 0) return false
        remaining = quantum
        return true
    }
}

/** Bind one executing worker's bounded checkpoints. Direct stop observations remain immediate. */
fun ExecutionControl.withBoundedPolling(): ExecutionControl =
    if (this === ExecutionControl.Never) this else WorkerStopControl(unboundStopControl())

@InternalKlauseApi
fun ExecutionControl.ensureBoundedPolling(): ExecutionControl = if (stopPolling == null) withBoundedPolling() else this

@InternalKlauseApi
fun ExecutionControl.unboundStopControl(): ExecutionControl = if (this is WorkerStopControl) original else this

private class WorkerStopControl(val original: ExecutionControl) : ExecutionControl(original) {
    override val containingStop get() = original
    override val stopPolling = StopPolling()
}

@InternalKlauseApi
fun followStopControl(current: () -> ExecutionControl): ExecutionControl = object : ExecutionControl() {
    override fun isCancelled(): Boolean = current()()
    override fun deadline() = current().deadline()
    override val workScheduled get() = current().workScheduled
    override val stopPolling get() = current().stopPolling
}

// Forwards everything to the delegate in force, for an owner that outlives the invocation it runs under.
@InternalKlauseApi
class MutableExecutionControl(
    var delegate: ExecutionControl = ExecutionControl.Never,
) : ExecutionControl() {
    override fun isCancelled(): Boolean = delegate()
    override fun deadline() = delegate.deadline()
    override val accounting get() = delegate.accounting
    override val admission get() = admissionFrom(delegate)
    override val workScheduled: Boolean get() = delegate.workScheduled
    override val stopPolling get() = delegate.stopPolling
}

@OptIn(ExperimentalAtomicApi::class)
@InternalKlauseApi
fun ExecutionControl.withStopFlag(flag: AtomicBoolean): ExecutionControl {
    val parent = this
    return object : ExecutionControl() {
        override fun isCancelled(): Boolean = flag.load() || parent()
        override fun deadline() = parent.deadline()
        override val workScheduled get() = parent.workScheduled
        override val stopPolling get() = parent.stopPolling
    }
}
