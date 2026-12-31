package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi
import kotlin.coroutines.Continuation
import kotlin.coroutines.EmptyCoroutineContext
import kotlin.coroutines.createCoroutine
import kotlin.coroutines.resume
import kotlin.coroutines.resumeWithException
import kotlin.coroutines.suspendCoroutine

@InternalKlauseApi
sealed interface WorkStep<out T> {
    @InternalKlauseApi
    data object Paused : WorkStep<Nothing>

    @InternalKlauseApi
    class Completed<T>(val value: T) : WorkStep<T>
}

@InternalKlauseApi
class WorkCursor<T>(
    private val completed: () -> Unit = {},
    operation: suspend WorkCursor<T>.() -> T,
) : AutoCloseable {
    private var outcome: Result<T>? = null
    private var continuation: Continuation<Unit>? = operation.createCoroutine(this, object : Continuation<T> {
        override val context = EmptyCoroutineContext
        override fun resumeWith(result: Result<T>) {
            outcome = result
            completed()
        }
    })
    private var closed = false
    private var advancing = false
    private var allowance = 0L
    private var workMark = 0L
    private var lastWork = 0L
    private var pause: () -> Boolean = { false }
    val isAdvancing: Boolean get() = advancing
    val work: Long get() = lastWork

    fun advance(workLimit: Long = 0L, shouldPause: () -> Boolean = { false }): WorkStep<T> {
        check(!closed) { "work cursor is closed" }
        check(!advancing) { "work cursor is already advancing" }
        require(workLimit >= 0L)
        outcome?.let { return WorkStep.Completed(it.getOrThrow()) }
        allowance = workLimit
        workMark = lastWork
        pause = shouldPause
        val pending = checkNotNull(continuation)
        continuation = null
        advancing = true
        try {
            pending.resume(Unit)
        } finally {
            advancing = false
            pause = { false }
        }
        return outcome?.let { WorkStep.Completed(it.getOrThrow()) } ?: WorkStep.Paused
    }

    // Runs the operation to its end in one advance and closes the cursor.
    fun complete(): T = use {
        when (val step = advance()) {
            is WorkStep.Completed -> step.value
            WorkStep.Paused -> error("synchronous work cursor suspended")
        }
    }

    fun shouldPause(work: Long): Boolean {
        require(work >= lastWork) { "cursor work must be cumulative" }
        lastWork = work
        return (allowance > 0L && work - workMark >= allowance) || pause()
    }

    suspend fun checkpoint(work: Long) {
        if (shouldPause(work)) pauseAt(work)
    }

    suspend fun pauseAt(work: Long) {
        require(work >= lastWork) { "cursor work must be cumulative" }
        lastWork = work
        suspendCoroutine<Unit> { continuation = it }
    }

    suspend fun <R> await(cursor: WorkCursor<R>): R = cursor.use {
        val before = work
        var step = cursor.advance(shouldPause = { shouldPause(before + cursor.work) })
        while (step is WorkStep.Paused) {
            pauseAt(before + cursor.work)
            step = cursor.advance(shouldPause = { shouldPause(before + cursor.work) })
        }
        (step as WorkStep.Completed<R>).value
    }

    override fun close() {
        if (closed) return
        check(!advancing) { "work cursor is already advancing" }
        closed = true
        val pending = continuation ?: return
        continuation = null
        val stop = CursorClosed()
        pending.resumeWithException(stop)
        outcome?.exceptionOrNull()?.takeUnless { it === stop }?.let { throw it }
        stop.suppressedExceptions.firstOrNull()?.let { throw it }
    }

    private class CursorClosed : RuntimeException()
}

@InternalKlauseApi
fun <T> immediateWork(operation: suspend () -> T): T =
    WorkCursor<T> { operation() }.complete()
