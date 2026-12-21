package com.eignex.klause.backtrack

import com.eignex.klause.propagation.LearnedReferenceScope
import com.eignex.klause.propagation.LearnedSweep
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.pollStop

// Reduces the general learned store at node boundaries, so the cap holds whether or not the search restarts:
// propagation pays for every retained row, and a search that rarely restarts would otherwise keep them all. A window a
// restart started finishes at the next boundary. Otherwise a pass becomes due once the store exceeds the cap and a
// tenth of the cap has been admitted since the previous pass, which spreads one pass's work over a proportional number
// of conflicts. Retirement is logical and its cleanup renumbers nothing, so a pass may run at any decision level. The
// native lane keeps its restart-boundary schedule.
internal class LearnedStoreSchedule {
    private var observedPasses = -1L
    private var passAdmissions = 0L
    private var resumeAt = 0L
    private var sweepPending = false

    fun reset() {
        observedPasses = -1L
        passAdmissions = 0L
        resumeAt = 0L
        sweepPending = false
    }

    fun run(session: PropagationSession, params: BacktrackParams, protectedPublication: Boolean) {
        val cap = params.maxLearnedClauses ?: return
        if (protectedPublication || session.usesNativeSat) return
        observePasses(session)
        val admissions = session.learnedAdmissions
        if (admissions >= resumeAt && (session.generalCapWindowPending ||
                (session.reducibleLearnedClauseCount > cap && admissions - passAdmissions >= interval(cap)))
        ) {
            reduce(session, params, cap)
        }
        if (sweepPending) sweep(session, params)
    }

    private fun observePasses(session: PropagationSession) {
        val passes = session.generalCapPasses
        if (passes == observedPasses) return
        if (observedPasses >= 0L) {
            sweepPending = true
            passAdmissions = session.learnedAdmissions
        }
        observedPasses = passes
    }

    private fun reduce(session: PropagationSession, params: BacktrackParams, cap: Int) {
        val cancelled = { params.cancellation() }
        // A peer exchange offers a row to export at the first restart after its admission; until then it stays. A
        // session that withholds exports never offers one, so its rows need no such protection.
        val admittedBefore = if (params.clauseExchange == null || session.withholdsExports) Long.MAX_VALUE
        else session.exportedLearnedAdmissions
        // No propagation runs between the windows below, so they share one reference snapshot.
        val references = LearnedReferenceScope()
        while (true) {
            val passes = session.generalCapPasses
            val position = session.generalCapPosition
            forgetWindow(session, params, cap, session.work, cancelled, admittedBefore, references)
            if (session.generalCapPasses != passes) break
            if (session.generalCapPosition == position) {
                if (!params.cancellation()) resumeAt = session.learnedAdmissions + interval(cap)
                return
            }
            if (params.cancellation.pollStop()) return
        }
        observePasses(session)
    }

    private fun sweep(session: PropagationSession, params: BacktrackParams) {
        val cancelled = { params.cancellation() }
        while (true) {
            when (session.sweepRetiredLearned(params.learnedMemoryWork, params.learnedMemoryScratchBytes, cancelled,
                params.cancellation.stopPolling)) {
                LearnedSweep.Done -> break
                LearnedSweep.Stalled -> {
                    if (params.cancellation()) return
                    break
                }
                LearnedSweep.Advanced -> if (params.cancellation.pollStop()) return
            }
        }
        sweepPending = false
    }

    private fun interval(cap: Int): Long = (cap / CAP_ADMISSION_DIVISOR).coerceAtLeast(1).toLong()

    private companion object {
        const val CAP_ADMISSION_DIVISOR = 10
    }
}
