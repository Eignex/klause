package com.eignex.klause.backtrack

import com.eignex.klause.propagation.ArithmeticLearningTrace
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef

internal class FirstFeasibilityTrace(private val emit: (String) -> Unit) {
    private var native: PropagationSession? = null
    private val decisions = ArrayList<String>()
    private val milestones = ArrayList<String>()
    private val history = ArrayList<String>()
    private var omittedHistory = 0
    private var attempts = 0
    private var finished = false
    private var summary: String? = null
    private var tieReplayed = false
    private var omittedMilestones = 0
    private val arithmetic = ArithmeticLearningTrace(1024, 65536) { kind, data ->
        if (milestones.size < 1024) milestones.add("mark $attempts $kind ${data.joinToString(",")}")
        else omittedMilestones++
    }

    fun attach(session: PropagationSession) {
        if (finished) return
        check(native == null)
        native = session
        arithmetic.captureFirstInteger = true
        arithmetic.captureFirstIntegerAttachment = true
        session.explanationState.arithmeticLearningTrace = arithmetic
        session.explanationState.firstFeasibilityRowWitness = ::observe
    }

    fun attempt(decision: SearchDecision, context: SearchContext) {
        val state = native?.explanationState ?: return
        val index = attempts++
        if (index >= 8192) return
        var fingerprint = 1L
        for (domain in state.intDomains) {
            fingerprint = (fingerprint xor domain.min) * 1099511628211L
            fingerprint = (fingerprint xor domain.max) * 1099511628211L
            fingerprint = (fingerprint xor domain.holeCount) * 1099511628211L
            domain.forEachHole { fingerprint = (fingerprint xor it) * 1099511628211L }
        }
        decisions.add("branch $index ${context.decisionLevel} ${state.undoTop} $fingerprint $decision")
    }

    private fun observe(details: String) {
        if (native == null) return
        if (history.size < 4096) history.add("history $attempts $details")
        else omittedHistory++
    }

    fun picked(variable: VarRef, guided: Boolean, level: Int) {
        if (native != null) observe("pick $level ${if (guided) "guided" else "selector"} $variable")
    }

    fun conflicted(variable: VarRef?, result: PropagationResult.Unsat?) {
        if (native == null) return
        val type = result?.learnedClause?.let { it::class.simpleName } ?: "none"
        observe("conflict $variable $type bool=${result?.conflictBools?.joinToString(",").orEmpty()} " +
            "int=${result?.conflictInts?.joinToString(",").orEmpty()} " +
            "factors=${result?.conflictFactors?.joinToString(",").orEmpty()}")
    }

    fun atAttempt(index: Int): Boolean = native != null && attempts == index

    fun tie(level: Int, variable: VarRef, selectedActivity: Double?, otherActivity: Double?, otherOpen: Boolean) {
        observe("tie $level $variable $selectedActivity $otherActivity $otherOpen")
    }

    fun replayTieAtFirstDifference(): Boolean {
        if (tieReplayed) return false
        tieReplayed = true
        observe("tie-replayed 28 14")
        return true
    }

    fun restarted(decisions: Long) {
        if (native != null) observe("restart $decisions")
    }

    fun finish(objective: Double) {
        val session = native ?: return
        finished = true
        native = null
        session.explanationState.arithmeticLearningTrace = null
        session.explanationState.firstFeasibilityRowWitness = null
        summary = "end objective=$objective attempts=$attempts retained=${decisions.size} " +
            "truncated=${arithmetic.truncated} omittedPayloads=${arithmetic.omittedPayloads} " +
            "omittedMilestones=$omittedMilestones omittedHistory=$omittedHistory " +
            "focusedInteger=${arithmetic.focusedIntegerId}"
    }

    fun flush() {
        val completed = summary ?: return
        summary = null
        emit(completed)
        decisions.forEach(emit)
        milestones.forEach(emit)
        history.forEach(emit)
        history.clear()
        for (event in arithmetic.events) emit("proof ${event.kind} ${event.data.joinToString(",")}")
        decisions.clear()
        milestones.clear()
    }
}
