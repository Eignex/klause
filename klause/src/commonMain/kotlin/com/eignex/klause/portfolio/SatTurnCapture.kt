package com.eignex.klause.portfolio

// A single lane buffers the selection window and emits it after scheduling finishes.
internal class SatTurnCapture(val satArm: Int) {
    class Turn(
        val segment: Long,
        val worker: String,
        val satTurn: Int?,
        val reason: String,
        val ordinaryFamily: String?,
        val ordinaryWorker: String?,
        val sinceInvocationNanos: Long,
        val offeredWork: Long,
    ) {
        var incumbentVersion: Long? = null
        var cutoffVersion: Long? = null
        var cutoffBits: Long? = null
        var offeredMillis: Long? = null
        var retained: Boolean? = null
        var entryWork: Long? = null
        var repaidWork: Long? = null
        var outcome: String? = null
        var work: Long? = null
        var charge: Long? = null
        var clauseCursor: Long? = null
        var clauses = 0L
    }

    val events = ArrayList<PortfolioEvent.SatTurnWindow>()
    var reason = "ordinary-family"
    var recording = false
        private set
    private var ordinaryFamily: String? = null
    private var ordinaryWorker: String? = null
    private var satTurns = 0
    private var activeSatTurn: Turn? = null

    fun prepare(hadIncumbent: Boolean) {
        recording = hadIncumbent && satTurns < 4 && events.size < 128
        if (!recording) return
        reason = "ordinary-family"
        ordinaryFamily = null
        ordinaryWorker = null
    }

    fun ordinaryPick(family: ArmFamily, worker: String) {
        if (!recording) return
        ordinaryFamily = family.name
        ordinaryWorker = worker
    }

    fun begin(segment: Long, arm: Int, worker: String, reason: String, offeredWork: Long, nanos: Long): Turn {
        val ordinal = if (arm == satArm) ++satTurns else null
        return Turn(segment, worker, ordinal, reason, ordinaryFamily, ordinaryWorker, nanos, offeredWork).also {
            if (ordinal != null) activeSatTurn = it
        }
    }

    fun clauseImport(cursor: Long, count: Int) {
        val turn = activeSatTurn ?: return
        turn.clauseCursor = cursor
        turn.clauses += count
    }

    fun settle(turn: Turn, spent: Long, closedProof: Boolean) {
        activeSatTurn = null
        events += PortfolioEvent.SatTurnWindow(
            turn.segment, turn.worker, turn.satTurn, turn.reason, turn.ordinaryFamily, turn.ordinaryWorker,
            turn.sinceInvocationNanos, turn.offeredWork, turn.offeredMillis, turn.retained, turn.entryWork,
            turn.work, turn.charge, turn.repaidWork, spent, turn.incumbentVersion, turn.cutoffVersion, turn.cutoffBits,
            turn.clauseCursor, turn.clauses.takeIf { turn.clauseCursor != null }, turn.outcome, closedProof,
        )
    }
}
