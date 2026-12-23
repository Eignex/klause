package com.eignex.klause.backtrack

import com.eignex.klause.propagation.LearnedReferenceScope
import com.eignex.klause.propagation.LearnedSweep
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.pollStop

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
internal class LearnedStoreSchedule {
    private var observedPasses = -1L
    private var passAdmissions = 0L
    private var resumeAt = 0L
    private var sweepPending = false
    private var interval = FIRST_REDUCTION_CONFLICTS
    private var nextReduction = -1L

    // Native cap windows also start at restarts, with their own retention rule, and continue there; the schedule
    // continues only a native window it started.
    private var ownsNativeWindow = false

    fun reset() {
        observedPasses = -1L
        passAdmissions = 0L
        resumeAt = 0L
        sweepPending = false
        interval = FIRST_REDUCTION_CONFLICTS
        nextReduction = -1L
        ownsNativeWindow = false
    }

    fun run(session: PropagationSession, params: BacktrackParams, protectedPublication: Boolean, conflicts: Long) {
        val cap = params.maxLearnedClauses ?: return
        if (protectedPublication || session.bindingInForce) return
        val native = session.usesNativeSat
        // Native PB retirement is logical and protects every row serving as a trail reason, so it bounds PB watch
        // postings at any decision level without waiting for a restart.
        if (native && session.nativePbOverCap(cap)) {
            session.reduceNativePb(cap, params.tieredLearnedDb, params.lbdGlueThreshold, params.midLbdThreshold)
        }
        if (native && session.decisionLevel != 0) return
        observePasses(session)
        if (nextReduction < 0L) nextReduction = conflicts + interval
        val admissions = session.learnedAdmissions
        var started = false
        if (admissions >= resumeAt) {
            when {
                session.learnedCapWindowPending -> if (!native || ownsNativeWindow) reduce(session, params, cap, 0)

                conflicts >= nextReduction -> {
                    started = true
                    interval += REDUCTION_INTERVAL_INCREMENT
                    nextReduction = conflicts + interval
                    reduce(session, params, cap, IDLE_RETIRED_PER_MILLE)
                }

                !native && session.reducibleLearnedClauseCount > cap &&
                    admissions - passAdmissions >= capInterval(cap) -> reduce(session, params, cap, 0)
            }
            if (native) ownsNativeWindow = session.learnedCapWindowPending && (ownsNativeWindow || started)
        }
        if (sweepPending) sweep(session, params)
    }

    private fun observePasses(session: PropagationSession) {
        val passes = session.learnedCapPasses
        if (passes == observedPasses) return
        ownsNativeWindow = false
        if (observedPasses >= 0L) {
            sweepPending = true
            passAdmissions = session.learnedAdmissions
        }
        observedPasses = passes
    }

    private fun reduce(session: PropagationSession, params: BacktrackParams, cap: Int, retiredPerMille: Int) {
        val cancelled = { params.cancellation() }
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
            if (session.learnedCapPasses != passes) break
            if (session.learnedCapPosition == position) {
                if (!params.cancellation()) resumeAt = session.learnedAdmissions + capInterval(cap)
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

    private fun capInterval(cap: Int): Long = (cap / CAP_ADMISSION_DIVISOR).coerceAtLeast(1).toLong()

    private companion object {
        const val CAP_ADMISSION_DIVISOR = 10
        const val FIRST_REDUCTION_CONFLICTS = 300L
        const val REDUCTION_INTERVAL_INCREMENT = 300L
        const val IDLE_RETIRED_PER_MILLE = 750
    }
}
