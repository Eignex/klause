package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkReservation
import com.eignex.kumulant.core.Concurrency
import com.eignex.util.concurrent.AtomicCells

@InternalKlauseApi
class WorkCreditPool(val limit: Long?, val concurrency: Concurrency = Concurrency.None) {
    private val counter = WorkCounter(concurrency)
    private var serialAvailable = limit ?: 0L
    private val sharedAvailable = if (concurrency == Concurrency.None || limit == null) {
        null
    } else {
        AtomicCells.newLong(
            limit,
        )
    }
    val spent: Long get() = counter.value

    // A sibling may hold credit while no reservation can be granted. Exhaustion depends
    // on settled work, so such contention cannot terminate the containing operation.
    val exhausted: Boolean get() = limit?.let { spent >= it } == true

    init {
        require(limit == null || limit >= 0L)
    }

    fun reserve(maximum: Int): WorkReservation? {
        require(maximum > 0)
        if (limit == null) return WorkReservation(maximum) { record(it.toLong()) }
        val available = sharedAvailable
        if (available == null) {
            val granted = minOf(maximum.toLong(), serialAvailable.coerceAtLeast(0L)).toInt()
            if (granted == 0) return null
            serialAvailable -= granted
            return WorkReservation(granted) { settle(granted, it) }
        }
        while (true) {
            val current = available.load()
            val granted = minOf(maximum.toLong(), current.coerceAtLeast(0L)).toInt()
            if (granted == 0) return null
            if (available.compareAndSet(current, current - granted)) {
                return WorkReservation(granted) { used -> settle(granted, used) }
            }
        }
    }

    fun debit(units: Long) {
        require(units >= 0L)
        if (units == 0L) return
        if (limit != null) adjustAvailable(-units)
        record(units)
    }

    private fun record(units: Long) {
        counter.add(units)
    }

    private fun settle(granted: Int, used: Int) {
        adjustAvailable((granted - used).toLong())
        record(used.toLong())
    }

    private fun adjustAvailable(units: Long) {
        val available = sharedAvailable
        if (available == null) {
            serialAvailable = adjust(serialAvailable, units)
            return
        }
        while (true) {
            val current = available.load()
            val next = adjust(current, units)
            if (current == next || available.compareAndSet(current, next)) return
        }
    }

    private fun adjust(current: Long, units: Long): Long = when {
        units < 0 && current < Long.MIN_VALUE - units -> Long.MIN_VALUE
        units > 0 && current > Long.MAX_VALUE - units -> Long.MAX_VALUE
        else -> current + units
    }
}

private fun settlePools(first: WorkReservation?, rest: List<WorkReservation>?, used: Int) {
    first?.settle(used)
    rest?.forEach { it.settle(used) }
}

@Suppress("TooGenericExceptionCaught") // failed parent admission must return every child reservation
internal inline fun reserveWork(
    maximum: Int,
    pools: List<WorkCreditPool>,
    parent: ArithmeticWorkSource?,
    crossinline committed: (Int) -> Unit,
): WorkReservation? {
    val containingOwner = parent?.takeIf { it.metered }
    // The usual arithmetic budget has just one pool, even when its parent is metered.
    val first = if (pools.isEmpty()) null else pools[0].reserve(maximum) ?: return null
    val rest = if (pools.size > 1) ArrayList<WorkReservation>(pools.size - 1) else null
    var capacity = first?.capacity ?: maximum
    if (rest != null) {
        for (i in 1 until pools.size) {
            val grant = pools[i].reserve(capacity)
            if (grant == null) {
                settlePools(first, rest, 0)
                return null
            }
            rest.add(grant)
            capacity = grant.capacity
        }
    }
    val containing = try {
        containingOwner?.reserve(capacity)
    } catch (failure: Throwable) {
        settlePools(first, rest, 0)
        throw failure
    }
    if (containingOwner != null && containing == null) {
        settlePools(first, rest, 0)
        return null
    }
    return WorkReservation(capacity.coerceAtMost(containing?.capacity ?: capacity)) { used ->
        try {
            settlePools(first, rest, used)
            committed(used)
        } finally {
            containing?.settle(used)
        }
    }
}

// Admits work against [pools] first, then against the source that contains [owner]. An owner without a metered
// source is charged as the work settles.
@InternalKlauseApi
abstract class PooledWorkSource(
    owner: ExecutionControl,
    private val pools: List<WorkCreditPool>,
) : ArithmeticWorkSource {
    private val containing = owner.admission
    private val meter = owner.accounting

    protected abstract val drained: Boolean
    protected open fun settled(units: Long) = Unit

    override val quotaOwner get() = containing?.quotaOwner
    override val quotaRemaining get() = containing?.quotaRemaining
    override val quotaAvailable get() = containing?.quotaAvailable
    override val exhausted get() = drained || containing?.exhausted == true
    override fun reserve(maximum: Int): WorkReservation? = reserveWork(maximum, pools, containing) {
        settled(it.toLong())
        if (containing?.metered != true) meter?.charge(it.toLong())
    }
}
