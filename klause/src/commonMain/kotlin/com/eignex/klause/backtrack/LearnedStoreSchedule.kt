package com.eignex.klause.backtrack

import com.eignex.klause.propagation.LearnedReferenceScope
import com.eignex.klause.propagation.LearnedSweep
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.pbRowsOverCap
import com.eignex.klause.propagation.reducePbRows
import com.eignex.klause.propagation.sweepRetiredLearned
import com.eignex.klause.util.pollStop
import com.eignex.util.numbers.saturatedAdd

// Reduces either learned store at node boundaries on a conflict schedule. Propagation pays for every retained
// row, so a reduction runs once an interval of recorded conflicts has passed, retires a share of the rows idle since
// the previous one, worst first, and lengthens the interval for the next. The store then grows with about the square
// root of the conflicts instead of filling to the cap (G. Audemard, L. Simon, "Predicting learnt clauses quality in
// modern SAT solvers", IJCAI 2009). The cap stays a hard ceiling: once the store exceeds it and a tenth of the cap has
// been admitted since the previous pass, a pass retires down to it. A window a restart started finishes at the next
// boundary. General retirement is logical, protects every row a current or saved reason names and renumbers nothing,
// so a general pass may run at any decision level. Native retirement protects root reasons only, so a native pass
// runs at decision level 0, and the native cap ceiling stays with the restart passes. No pass runs while a repair
// binding is open: the rows admitted under it retire together at unbind.
internal class LearnedStoreSchedule(
    private val tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
) {
    private var observedPasses = -1L
    private var resumeAt = 0L
    private var sweepPending = false
    private var interval = tuning.learnedReductionInterval
    private var nextReduction = -1L

    // Native cap windows also start at restarts, with their own retention rule, and continue there; the schedule
    // continues only a native window it started.
    private var ownsNativeWindow = false

    fun reset() {
        observedPasses = -1L
        resumeAt = 0L
        sweepPending = false
        interval = tuning.learnedReductionInterval
        nextReduction = -1L
        ownsNativeWindow = false
    }

    fun run(session: PropagationSession, params: BacktrackParams, protectedPublication: Boolean, conflicts: Long) {
        val cap = params.maxLearnedClauses ?: return
        if (protectedPublication || session.bindingInForce) return
        val native = session.usesNativeSat
        // PB retirement is logical and protects every row serving as a trail reason, so it bounds PB watch
        // postings at any decision level on either lane without waiting for a restart.
        if (session.pbRowsOverCap(cap)) {
            session.reducePbRows(cap, params.tieredLearnedDb, params.lbdGlueThreshold, params.midLbdThreshold)
        }
        if (native && session.decisionLevel != 0) return
        observePasses(session)
        if (nextReduction < 0L) nextReduction = saturatedAdd(conflicts, interval)
        val admissions = session.learnedAdmissions
        var started = false
        if (admissions >= resumeAt) {
            val stopped = when {
                session.learnedCapWindowPending -> (!native || ownsNativeWindow) && reduce(session, params, cap, 0)

                conflicts >= nextReduction -> {
                    started = true
                    interval = saturatedAdd(interval, tuning.learnedReductionInterval)
                    nextReduction = saturatedAdd(conflicts, interval)
                    reduce(session, params, cap, tuning.learnedIdleRetiredPerMille)
                }

                !native && session.reducibleLearnedClauseCount > cap &&
                    session.learnedAdmissionsSincePass >= capInterval(cap) -> reduce(session, params, cap, 0)

                else -> false
            }
            if (native) ownsNativeWindow = session.learnedCapWindowPending && (ownsNativeWindow || started)
            if (stopped) return
        }
        if (sweepPending) sweep(session, params)
    }

    private fun observePasses(session: PropagationSession) {
        val passes = session.learnedCapPasses
        if (passes == observedPasses) return
        ownsNativeWindow = false
        if (observedPasses >= 0L) sweepPending = true
        observedPasses = passes
    }

    // A window can advance and observe a stop in the same step. Keep that observation for the entire turn.
    private fun reduce(session: PropagationSession, params: BacktrackParams, cap: Int, retiredPerMille: Int): Boolean {
        val cancelled = session.cleanupCancellation({ params.cancellation() }, params.cancellation.stopPolling)
        // A peer exchange offers a row to export at the first restart after its admission; until then it stays. A
        // session that withholds exports never offers one, so its rows need no such protection.
        val admittedBefore = if (params.clauseExchange == null || session.withholdsExports) Long.MAX_VALUE
        else session.exportedLearnedAdmissions
        // No propagation runs between the windows below, so they share one reference snapshot.
        val references = LearnedReferenceScope()
        while (true) {
            val passes = session.learnedCapPasses
            val position = session.learnedCapPosition
            forgetWindow(session, params, cap, session.work, cancelled, admittedBefore, references, retiredPerMille)
            if (cancelled.requested) return true
            if (session.learnedCapPasses != passes) break
            if (session.learnedCapPosition == position) {
                if (params.cancellation()) return true
                resumeAt = session.learnedAdmissions + capInterval(cap)
                return false
            }
            if (params.cancellation.pollStop()) return true
        }
        observePasses(session)
        return false
    }

    private fun sweep(session: PropagationSession, params: BacktrackParams) {
        val cancelled = session.cleanupCancellation({ params.cancellation() }, params.cancellation.stopPolling)
        while (true) {
            val result = session.sweepRetiredLearned(
                params.learnedMemoryWork, params.learnedMemoryScratchBytes, cancelled,
            )
            if (cancelled.requested) return
            when (result) {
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

    // A pass visits every row, so a store over its cap waits for a share of the cap in new rows before the next.
    fun capInterval(cap: Int): Long = (cap / tuning.learnedCapAdmissionDivisor).coerceAtLeast(1).toLong()
}
