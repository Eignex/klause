package com.eignex.klause.bound

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.PollStride
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

// Tracks counted work and cooperative cancellation inside one combinatorial bound evaluation.
internal class BoundWorkMeter(
    private val cancellation: ExecutionControl,
    private val limit: Long,
) {
    private val poll = PollStride()

    var spent: Long = 0L
        private set

    var stopped: Boolean = false
        private set

    val remaining: Long
        get() = if (limit == Long.MAX_VALUE) Long.MAX_VALUE else (limit - spent).coerceAtLeast(0L)

    fun canAfford(units: Long): Boolean {
        if (stopped) return false
        if (limit != Long.MAX_VALUE && units > remaining) {
            stopped = true
            return false
        }
        return true
    }

    fun pollCancelled(): Boolean {
        if (!stopped && cancellation()) stopped = true
        return stopped
    }

    fun charge(units: Long = 1L): Boolean {
        if (stopped) return false
        if (units > 0L) spent = saturatedAdd(spent, units)
        if (limit != Long.MAX_VALUE && spent > limit) {
            stopped = true
            return false
        }
        if (poll.due(units) && cancellation()) {
            stopped = true
            return false
        }
        return true
    }
}

// Work-credit cadence for a combinatorial bound arm in branch-and-bound. Each pruning check earns
// `workPerCheck` units of credit. Cheap bounds stay within one node's credit and run at every check;
// larger bounds accumulate credit across nodes and double their required grant after an incomplete
// attempt until the full check fits, then adapt back down when domains narrow.
@InternalKlauseApi
class BoundWorkFunding(private val workPerCheck: Long) {
    private var credit: Long = 0L
    private var requiredGrant: Long = workPerCheck

    fun observeCheck(): Long {
        if (workPerCheck <= 0L) return Long.MAX_VALUE
        credit = saturatedAdd(credit, workPerCheck)
        if (credit < requiredGrant) return 0L
        return credit
    }

    fun recordOutcome(spent: Long, completed: Boolean) {
        if (workPerCheck <= 0L) return
        val used = spent.coerceAtLeast(0L)
        credit = (credit - used).coerceAtLeast(0L)
        if (completed) {
            requiredGrant = maxOf(workPerCheck, used)
            if (credit > requiredGrant) credit = requiredGrant
        } else {
            requiredGrant = saturatedMul(requiredGrant, 2L)
        }
    }
}
