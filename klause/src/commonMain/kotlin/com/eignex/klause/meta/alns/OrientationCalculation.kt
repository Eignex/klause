package com.eignex.klause.meta.alns

import com.eignex.klause.util.ExecutionControl

internal class OrientationGrant(work: Long, val stop: ExecutionControl) {
    var remaining = work
        private set
    var spent = 0L
        private set

    fun account(units: Long) {
        spent += units.coerceIn(0L, Long.MAX_VALUE - spent)
        repay(units)
    }

    fun repay(units: Long) {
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
    private var cursor: Iterator<T?>? = steps.iterator()
    var result: T? = null
        private set
    val completed: Boolean get() = cursor == null

    fun advance(grant: OrientationGrant): T? {
        val active = cursor ?: return result
        while (grant.take()) {
            if (!active.hasNext()) {
                cursor = null
                break
            }
            result = active.next()
            if (result != null) {
                cursor = null
                break
            }
        }
        return result
    }

    fun clear() {
        cursor = null
        result = null
    }
}
