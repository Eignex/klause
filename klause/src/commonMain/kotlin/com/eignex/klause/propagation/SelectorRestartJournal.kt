package com.eignex.klause.propagation

import com.eignex.klause.factor.codec.FactorCodecs

private const val WITHHOLD_X88_ROW = false
private const val REPLAY_X88_ORIGINAL_SEED = false

internal class SelectorRestartJournal {
    private val events = ArrayList<String>()
    private var omitted = 0
    private var started = false
    private var matchedAttempt = false
    private var matchedAttachment = false
    private var matchedArithmeticSeed = false
    private var proof: ArithmeticLearningTrace? = null
    var active = false
        private set
    var restart = 0
        private set
    var pendingPick = true

    fun begin(): Boolean {
        if (started) return false
        started = true
        active = true
        return true
    }

    fun arithmeticSeed(state: PropagationState, seed: Int, level: Int): Int {
        val trace = proof ?: return seed
        if (matchedArithmeticSeed || seed != 225 || level != 131) return seed
        matchedArithmeticSeed = true
        val chosen = if (REPLAY_X88_ORIGINAL_SEED) 35 else seed
        trace.record("integer.effective-seed", chosen.toLong())
        event("proof-seed-choice", state, "$seed|$chosen|$level")
        return chosen
    }

    fun attempt(state: PropagationState, level: Int, variable: Int?, upper: Long?) {
        finishProof(state)
        if (matchedAttempt || restart != 5 || level != 130 || variable != 88 || upper != 0L ||
            state.work != 2_456_488L || state.undoTop != 133) return
        matchedAttempt = true
        check(state.arithmeticLearningTrace == null)
        proof = ArithmeticLearningTrace(maxEvents = 1024, maxWords = 65536, integerProofOnly = true).apply {
            captureFirstInteger = true
            captureFirstIntegerAttachment = true
        }
        state.arithmeticLearningTrace = proof
        event("proof-anchor", state, "$level|$variable|$upper")
    }

    fun withhold(state: PropagationState, learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow): Boolean {
        val trace = proof ?: return false
        if (matchedAttachment || trace.events.firstOrNull { it.kind == "analysis.seed" }?.data?.first() != 225L) {
            return false
        }
        matchedAttachment = true
        val row = learned.row
        event("proof-boundary", state, "$WITHHOLD_X88_ROW|${learned.backjumpLevel}|" +
            "${learned.fallbackClause.backjumpLevel}|${row.guard}|${row.bound}|" +
            row.variables.indices.joinToString(",") { "${row.variables[it]}:${row.coefficients[it]}" })
        return WITHHOLD_X88_ROW
    }

    private fun finishProof(state: PropagationState) {
        val captured = proof ?: return
        proof = null
        state.arithmeticLearningTrace = null
        println("c integer-proof-summary ${captured.truncated}|${captured.truncationCause}|" +
            "${captured.events.size}|${captured.omittedPayloads}|${state.baseFactorCount}")
        captured.events.forEach { println("c integer-proof-event ${it.kind} ${it.data.joinToString(",")}") }
        val factors = captured.events.mapNotNull { event ->
            when (event.kind) {
                "analysis.seed" -> event.data[0].toInt()
                "integer.effective-seed" -> event.data[0].toInt()
                "integer.eliminate" -> event.data[1].toInt()
                else -> null
            }
        }.distinct()
        factors.filter { it in 0 until state.baseFactorCount }.forEach { factor ->
            println("c integer-proof-factor $factor ${FactorCodecs.builtin.encodeToJsonElement(state.problem.factors[factor])}")
        }
        val bounds = (0 until state.problem.numIntVars).joinToString(",") { variable ->
            state.problem.intDomainOrNull(variable)?.let { "$variable:${it.min}:${it.max}" } ?: "$variable:open"
        }
        println("c integer-proof-declared-box $bounds")
    }

    fun event(kind: String, state: PropagationState, detail: String) {
        if (!active) return
        if (events.size >= 12000) {
            omitted++
            return
        }
        events.add("$kind|$restart|${state.work}|${state.currentLevel}|${state.undoTop}|" +
            "${state.integerRowsDerived}|${state.integerRowPropagationWork}|$detail")
    }

    fun switched(state: PropagationState, detail: String) {
        if (!active) return
        restart++
        pendingPick = true
        event("switch", state, detail)
    }

    fun rootPick(state: PropagationState, detail: String) {
        pendingPick = false
        val box = state.intDomains.joinToString(",") { "${it.min}:${it.max}:${it.holeCount}" }
        val bools = (0 until state.problem.numBoolVars).joinToString("") {
            when (state.boolValues[it]) {
                true -> "1"
                false -> "0"
                null -> "?"
            }
        }
        val reasons = state.intDomains.indices.joinToString(",") { "${state.intMinReason[it]}:${state.intMaxReason[it]}" }
        event("pick", state, "$detail|$box|$bools|$reasons")
    }

    fun finish(state: PropagationState) {
        finishProof(state)
        active = false
        println("c integer-early-journal ${events.size} $omitted")
        events.forEach { println("c integer-early-event $it") }
        events.clear()
    }
}
