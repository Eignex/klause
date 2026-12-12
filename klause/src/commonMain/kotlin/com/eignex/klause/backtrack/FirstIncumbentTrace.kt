package com.eignex.klause.backtrack

import com.eignex.klause.factor.codec.FactorCodecs
import com.eignex.klause.propagation.ArithmeticLearningTrace
import com.eignex.klause.propagation.ConflictAnalyzer
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.LearnedKind
import com.eignex.klause.solver.search.LearnedStage
import com.eignex.klause.solver.search.SearchDecision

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
    private var proof: ArithmeticLearningTrace? = null

    fun attempt(decision: SearchDecision) {
        finishProof()
        record("attempt") { decision.guidanceText() }
        if (events.size != 112 || work() != 80L || decision !is SearchDecision.IntAtLeast ||
            decision.variable != 43 || decision.lower != 1L
        ) return
        val native = session()
        val state = native.explanationState
        if (native.decisionLevel != 55 || native.work != 19027L || state.undoTop != 217) return
        check(state.arithmeticLearningTrace == null)
        proof = ArithmeticLearningTrace(maxEvents = 1024, maxWords = 65536, integerProofOnly = true).apply {
            captureFirstInteger = true
            captureFirstIntegerAttachment = true
        }
        state.arithmeticLearningTrace = proof
    }

    private fun finishProof() {
        val captured = proof ?: return
        val state = session().explanationState
        state.arithmeticLearningTrace = null
        proof = null
        emit("proof-summary truncated=${captured.truncated} cause=${captured.truncationCause} " +
            "events=${captured.events.size} omittedPayloads=${captured.omittedPayloads} baseFactors=${state.baseFactorCount}")
        for (event in captured.events) {
            emit("proof-event ${event.kind} ${event.data.joinToString(",")}")
        }
        val factorIds = captured.events.mapNotNull { event ->
            when (event.kind) {
                "analysis.seed" -> event.data[0].toInt()
                "integer.eliminate" -> event.data[1].toInt()
                else -> null
            }
        }.distinct()
        for (factor in factorIds) {
            if (factor !in 0 until state.baseFactorCount) continue
            emit("proof-prepared-factor $factor ${FactorCodecs.builtin.encodeToJsonElement(state.problem.factors[factor])}")
        }
        val bounds = (0 until state.problem.numIntVars).joinToString(",") { variable ->
            state.problem.intDomainOrNull(variable)?.let { "$variable:${it.min}:${it.max}" } ?: "$variable:open"
        }
        emit("proof-declared-box $bounds")
    }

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
        finishProof()
        record("incumbent") { objective.toString() }
        complete = true
        emit("size|${events.size}|$omitted")
        events.chunked(32).forEach { emit("batch|" + it.joinToString("~")) }
        events.clear()
    }
}
