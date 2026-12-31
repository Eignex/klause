package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.WorkReservation
import com.eignex.klause.util.suppressing
import com.eignex.klause.util.withFinalizer
import kotlin.jvm.JvmField

// A cursor belongs to one arithmetic owner. Scope exit settles every admitted debit, including exceptional exits.
@Suppress("TooGenericExceptionCaught") // settlement must preserve arbitrary primary and cleanup failures
@InternalKlauseApi
class ArithmeticExecution(
    @JvmField val cancellation: ExecutionControl,
    @PublishedApi
    internal val interrupted: () -> Nothing,
) {
    @JvmField var source: ArithmeticWorkSource? = null

    @JvmField var accounting: WorkMeter? = null

    @JvmField var metered = false

    @JvmField val unchecked: Boolean = cancellation === ExecutionControl.Never

    @JvmField var depth = 0

    @JvmField var quantum = ARITHMETIC_QUANTUM

    @JvmField var untilPoll = quantum

    @JvmField var admittedUntil = 0

    @JvmField var reservation: WorkReservation? = null

    @JvmField var used = 0

    @JvmField var stopped = false

    val batching: Boolean get() = depth != 0
    val admittedWork: Long get() = if (reservation == null) 0L else used.toLong()

    inline fun <T> operation(quantum: Int = ARITHMETIC_QUANTUM, body: () -> T): T {
        if (unchecked) {
            require(quantum > 0)
            return body()
        }
        val previousQuantum = this.quantum
        val entered = begin(quantum)
        return withFinalizer({ failure ->
            if (entered) {
                end(failure)
            } else {
                this.quantum = previousQuantum
                untilPoll = minOf(untilPoll, previousQuantum)
                reservation?.let {
                    admittedUntil = minOf(admittedUntil, used + minOf(previousQuantum,
                        it.capacity - used))
                }
            }
        }, body)
    }

    inline fun <T> handoff(body: () -> T): T {
        if (unchecked) return body()
        checkpoint()
        return withFinalizer(::finishHandoff, body)
    }

    fun finishHandoff(failure: Throwable?) {
        if (unchecked) return
        failure.suppressing {
            settle()
            bind()
            poll()
        }
    }

    fun begin(quantum: Int): Boolean {
        require(quantum > 0)
        if (depth != 0) {
            if (quantum < this.quantum) {
                checkpoint()
                this.quantum = quantum
                untilPoll = quantum
            }
            return false
        }
        if (cancellation === ExecutionControl.Never) return false
        this.quantum = quantum
        untilPoll = quantum
        stopped = false
        checkpoint()
        depth = 1
        return true
    }

    fun end(failure: Throwable?) {
        check(depth == 1)
        try {
            failure.suppressing { checkpoint() }
        } finally {
            depth = 0
        }
    }

    inline fun step(crossinline beforeDebit: () -> Unit = {}) {
        if (cancellation === ExecutionControl.Never) {
            beforeDebit()
            return
        }
        if (depth == 0) {
            stepOutsideOperation { beforeDebit() }
            return
        }
        if (stopped) interrupted()
        if (!metered) {
            beforeDebit()
            accounting?.charge(1L)
            if (--untilPoll == 0) poll()
            return
        }
        if (reservation == null) reserve()
        beforeDebit()
        used++
        if (used == admittedUntil) admittedBoundary()
    }

    @PublishedApi
    internal fun reserve() {
        while (reservation == null) {
            // A sibling can temporarily hold the remaining credit without having spent it.
            reservation = source!!.reserve(ARITHMETIC_RESERVATION)
            if (reservation == null) checkpoint()
        }
        admittedUntil = minOf(checkNotNull(reservation).capacity, untilPoll)
    }

    @PublishedApi
    internal fun admittedBoundary() {
        if (used == checkNotNull(reservation).capacity) checkpoint() else poll()
    }

    @PublishedApi
    internal fun stepOutsideOperation(beforeDebit: () -> Unit) {
        stopped = false
        var grant: WorkReservation?
        do {
            // A refused grant can lead to a different owner or to accounting without admission.
            checkpoint()
            if (!metered) {
                beforeDebit()
                accounting?.charge(1L)
                checkpoint()
                return
            }
            grant = checkNotNull(source).reserve(1)
        } while (grant == null)
        try {
            beforeDebit()
        } catch (failure: Throwable) {
            grant.settle(0)
            throw failure
        }
        grant.settle(1)
        checkpoint()
    }

    inline fun advance(units: Int, beforeDebit: (Int) -> Unit) {
        require(units >= 0)
        if (unchecked) {
            beforeDebit(units)
            return
        }
        check(depth != 0)
        var remaining = units
        while (remaining > 0) {
            if (stopped) interrupted()
            if (metered && reservation == null) reserve()
            val count = minOf(remaining, if (metered) admittedUntil - used else untilPoll)
            beforeDebit(count)
            remaining -= count
            if (metered) {
                used += count
                if (used == admittedUntil) admittedBoundary()
            } else {
                accounting?.charge(count.toLong())
                untilPoll -= count
                if (untilPoll == 0) poll()
            }
        }
    }

    fun pollingCost(units: Int) {
        if (unchecked || depth == 0 || units == 0) return
        if (metered && reservation != null) {
            if (units >= admittedUntil - used) poll() else admittedUntil -= units
        } else {
            if (units >= untilPoll) poll() else untilPoll -= units
        }
    }

    fun checkpoint() {
        if (unchecked) return
        settle()
        if (depth == 0) bind()
        poll()
    }

    private fun bind() {
        source = cancellation.admission
        metered = source?.metered == true
        accounting = cancellation.accounting
    }

    @PublishedApi
    internal fun poll() {
        untilPoll = quantum
        admittedUntil = reservation?.let { used + minOf(quantum, it.capacity - used) } ?: 0
        val cancelled = cancellation() || source?.exhausted == true
        if (depth != 0) stopped = stopped || cancelled
        if (cancelled || (depth != 0 && stopped)) interrupted()
    }

    fun boundary() {
        if (!unchecked) checkpoint()
    }

    fun flush() = settle()

    fun resume() {
        stopped = false
        checkpoint()
    }

    @Suppress("IteratorNotThrowingNoSuchElementException") // next delegates the wrapped iterator's exhaustion contract
    fun <T> iterator(values: Iterator<T>): Iterator<T> = object : Iterator<T> {
        override fun hasNext(): Boolean = operation { values.hasNext() }
        override fun next(): T = operation { values.next() }
    }

    private fun settle() {
        val held = reservation
        val consumed = used
        if (held != null) untilPoll = minOf(untilPoll, (admittedUntil - used).coerceAtLeast(1))
        reservation = null
        used = 0
        held?.settle(consumed)
    }
}
