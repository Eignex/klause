package com.eignex.klause.lp.cut

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.Cut

// Meters one separator call against its work limit; exhaustion and cancellation both unwind as [SeparationStopped].
@InternalKlauseApi
class SeparationWork(private val ctx: CutContext) {
    private var remaining = ctx.workLimit
    private var pending = 0L

    fun visit(units: Int = 1) = visit(units.toLong())

    fun visit(units: Long) {
        if (units > remaining) throw SeparationStopped()
        remaining -= units
        pending += units
        if (pending >= SEPARATOR_POLL_BATCH) checkpoint()
    }

    fun checkpoint() {
        flush()
        if (ctx.cancellation()) throw SeparationStopped()
    }

    fun flush() {
        if (pending == 0L) return
        val units = pending
        pending = 0L
        ctx.cancellation.charge(units)
        ctx.onWork(units)
    }
}

internal class SeparationStopped : RuntimeException()

// The cuts one separator call finds before its work limit or a cancellation stops it. `find` adds only complete cuts.
internal inline fun separateMetered(
    ctx: CutContext,
    find: (work: SeparationWork, cuts: MutableList<Cut>) -> Unit,
): List<Cut> {
    val work = SeparationWork(ctx)
    val cuts = ArrayList<Cut>()
    try {
        find(work, cuts)
    } catch (_: SeparationStopped) {
        // The unfinished cut is dropped.
    } finally {
        work.flush()
    }
    return cuts
}
