package com.eignex.klause.meta.alns

import com.eignex.klause.util.ExecutionControl

internal class OrientationGrant(private val work: Long, val stop: ExecutionControl) {
    var remaining = work
        private set
    val spent: Long get() = work - remaining

    fun account(units: Long) {
        remaining -= units.coerceIn(0L, remaining)
    }

    fun take(): Boolean {
        if (remaining <= 0L || stop()) return false
        account(1L)
        stop.charge(1)
        return true
    }
}

internal class OrientationCalculation<T : Any>(steps: Sequence<T?>) {
    private val cursor = steps.iterator()
    var result: T? = null
        private set
    var completed = false
        private set

    fun advance(grant: OrientationGrant): T? {
        while (!completed && grant.take()) {
            if (!cursor.hasNext()) {
                completed = true
            } else {
                result = cursor.next()
                completed = result != null
            }
        }
        return result
    }
}
