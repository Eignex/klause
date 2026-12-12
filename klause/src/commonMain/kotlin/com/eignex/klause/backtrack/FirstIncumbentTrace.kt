package com.eignex.klause.backtrack

import com.eignex.klause.propagation.ConflictAnalyzer
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedStage

internal class FirstIncumbentTrace(
    private val session: () -> PropagationSession,
    private val work: () -> Long,
    private val emit: (String) -> Unit,
) {
    private val events = ArrayList<String>()
    private var omitted = 0
    private var complete = false
    private var matchedConflict = false
    private var observedAttachment = false

    fun record(kind: String, detail: () -> String) {
        if (complete) return
        if (events.size >= 8192) {
            omitted++
            return
        }
        val native = session()
        val state = native.explanationState
        val lifecycle = state.learned.lifecycle
        var domain = 1L
        for (variable in 0 until state.problem.numBoolVars) {
            val value = when (native.boolValue(variable)) { true -> 1L; false -> 0L; null -> -1L }
            domain = (domain xor value) * 1099511628211L
        }
        for (entry in state.intDomains) {
            domain = (domain xor entry.min) * 1099511628211L
            domain = (domain xor entry.max) * 1099511628211L
            domain = (domain xor entry.holeCount) * 1099511628211L
            entry.forEachHole { domain = (domain xor it) * 1099511628211L }
        }
        val admitted = lifecycle.count(LearnedKind.Integer, LearnedStage.Admitted)
        val consumed = lifecycle.count(LearnedKind.Integer, LearnedStage.Consumed)
        if (kind == "conflict") {
            matchedConflict = events.size == 112 && native.decisionLevel == 55 && state.undoTop == 217 &&
                work() == 83L && native.work == 31469L && domain == 6080127982643558933L &&
                state.integerRowsDerived == 1L && state.integerRowAnalysisWork == 11093L && admitted == 0L
        }
        events.add("${events.size}|$kind|${native.decisionLevel}|${state.undoTop}|${work()}|${native.work}|" +
            "$domain|${state.integerRowsDerived}|${state.integerRowAnalysisWork}|$admitted|$consumed|${detail()}")
    }

    fun withholdMatchedRow(learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow): Boolean {
        if (complete || !matchedConflict || observedAttachment) return false
        observedAttachment = true
        val withhold = false
        val row = learned.row
        record("row-boundary") {
            "withhold=$withhold guard=${row.guard} bound=${row.bound} target=${learned.backjumpLevel} " +
                "fallbackTarget=${learned.fallbackClause.backjumpLevel} " +
                row.variables.indices.joinToString(",") { "${row.variables[it]}:${row.coefficients[it]}" }
        }
        return withhold
    }

    fun publish(objective: Double) {
        if (complete) return
        record("incumbent") { objective.toString() }
        complete = true
        emit("size|${events.size}|$omitted")
        events.chunked(32).forEach { emit("batch|" + it.joinToString("~")) }
        events.clear()
    }
}
