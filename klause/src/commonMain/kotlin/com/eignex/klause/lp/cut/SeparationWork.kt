package com.eignex.klause.lp.cut

// Meters one separator call against its work limit; exhaustion and cancellation both unwind as [SeparationStopped].
internal class SeparationWork(private val ctx: CutContext) {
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
