package com.eignex.klause.backtrack

import com.eignex.klause.propagation.ArithmeticLearningTrace
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision

internal class FirstFeasibilityTrace(private val emit: (String) -> Unit) {
    private var native: PropagationSession? = null
    private val decisions = ArrayList<String>()
    private val milestones = ArrayList<String>()
    private var attempts = 0
    private var finished = false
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
        session.withholdFirstTracedIntegerAttachment = true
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

    fun finish(objective: Double) {
        val session = native ?: return
        finished = true
        native = null
        session.explanationState.arithmeticLearningTrace = null
        session.withholdFirstTracedIntegerAttachment = false
        emit("end objective=$objective attempts=$attempts retained=${decisions.size} " +
            "truncated=${arithmetic.truncated} omittedPayloads=${arithmetic.omittedPayloads} " +
            "omittedMilestones=$omittedMilestones focusedInteger=${arithmetic.focusedIntegerId}")
        decisions.forEach(emit)
        milestones.forEach(emit)
        for (event in arithmetic.events) emit("proof ${event.kind} ${event.data.joinToString(",")}")
        decisions.clear()
        milestones.clear()
    }
}
