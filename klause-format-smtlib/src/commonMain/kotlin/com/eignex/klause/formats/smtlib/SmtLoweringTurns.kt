package com.eignex.klause.formats.smtlib

import com.eignex.klause.engine.CONTINUED_SEARCH_SHARE
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.saturatedAdd
import kotlin.time.TimeSource

// Runs [lower] and lets this session go on beside it. The lowering of a large script alone can take most of the run,
// and the session would only wait for it.
internal inline fun <T> SmtLiveSession.beside(
    stop: ExecutionControl,
    phase: ExecutionControl,
    lower: (ExecutionControl) -> T,
): T {
    val turns = SmtLoweringTurns(this, stop, phase)
    return try {
        lower(turns)
    } finally {
        turns.close()
    }
}

// Gives a session that is behind CONTINUED_SEARCH_SHARE of the run a turn at the checkpoints of a lowering, and stops
// the lowering once the session has an answer. Work measures the run when it is scheduled by work, and time otherwise.
// [phase] holds the ceiling of the lowering, which the turns do not count against.
internal class SmtLoweringTurns(
    private val live: SmtLiveSession,
    private val owner: ExecutionControl,
    private val phase: ExecutionControl,
) : ExecutionControl(owner), AutoCloseable {
    private val began = live.opening
    private var nanos = began?.nanos ?: 0L
    private var lowered = 0L

    // A lowered source can keep this control, and the session then belongs to a worker.
    private var open = began != null

    private val limits = live.allowance
    private val maxNanos = limits.cancellation.deadline()?.let { end ->
        val left = (-end.elapsedNow()).inWholeNanoseconds.coerceAtLeast(0L)
        shareOf(saturatedAdd(began?.elapsedNanos() ?: 0L, left))
    } ?: Long.MAX_VALUE
    private val maxWork = if (limits.workLimit > 0L) shareOf(limits.workLimit) else Long.MAX_VALUE
    private val maxDecisions = shareOf(limits.maxDecisions)
    private val maxNodeWork = shareOf(
        limits.nodeBudget?.let { (it.limit - it.spent).coerceAtLeast(0L) } ?: Long.MAX_VALUE,
    )

    override val containingStop get() = owner
    override val accounting = if (owner.workScheduled) {
        WorkMeter { units ->
            lowered = saturatedAdd(lowered, units)
            owner.charge(units)
        }
    } else {
        owner.accounting
    }

    override fun isCancelled(): Boolean {
        if (owner()) return true
        if (!open) return false
        if (live.isResumable && isOwed(nanos)) takeTurn()
        return live.isSettled
    }

    private fun takeTurn() {
        val turn = TimeSource.Monotonic.markNow()
        val before = nanos
        val own = { before + turn.elapsedNow().inWholeNanoseconds }
        val spent = ExecutionControl { isSpent(own()) }
        val run = { live.advance(owner, spent) { !isOwed(own()) } }
        (phase.phaseCeiling ?: owner.phaseCeiling)?.outside(run) ?: run()
        nanos = own()
        live.opening = began?.extendedTo(nanos, live.nodeWork)
    }

    private fun isOwed(own: Long): Boolean {
        if (isSpent(own) || live.decisions >= maxDecisions) return false
        return if (owner.workScheduled) {
            live.work < CONTINUED_SEARCH_SHARE * (live.work.toDouble() + lowered)
        } else {
            own < CONTINUED_SEARCH_SHARE * checkNotNull(began).elapsedNanos()
        }
    }

    // A step that goes past the share of the whole run is cut.
    private fun isSpent(own: Long): Boolean = live.work >= maxWork || live.nodeWork >= maxNodeWork ||
        (!owner.workScheduled && own >= maxNanos)

    override fun close() {
        open = false
    }

    private fun shareOf(limit: Long): Long =
        if (limit == Long.MAX_VALUE) limit else (CONTINUED_SEARCH_SHARE * limit).toLong()
}
