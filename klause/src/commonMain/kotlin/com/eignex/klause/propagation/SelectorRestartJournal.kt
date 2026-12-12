package com.eignex.klause.propagation

import com.eignex.klause.factor.codec.FactorCodecs

private const val WITHHOLD_SECOND_RESTART_TWELVE_ROW = true
private const val WITHHOLD_REMAINING_RESTART_TWELVE_ROWS = true
private const val BYPASS_RESTART_TWELVE_DERIVATION = false

internal class SelectorRestartJournal {
    private val events = ArrayList<String>()
    private var omitted = 0
    private var started = false
    private var matchedAttempts = 0
    private var matchedAttachment = false
    private var recoveryWindow = false
    private var recoveryRows = 0
    private var proof: ArithmeticLearningTrace? = null
    var active = false
        private set
    var restart = 0
        private set
    var pendingPick = true
    var pendingFollowup = false
        private set

    fun begin(): Boolean {
        if (started) return false
        started = true
        active = true
        return true
    }

    fun attempt(state: PropagationState, level: Int, variable: Int?, upper: Long?) {
        finishProof(state)
        if (restart != 12 || upper != 0L) return
        val matched = when (matchedAttempts) {
            0 -> level == 167 && variable == 196 && state.work == 8_565_091L && state.undoTop == 169
            1 -> matchedAttachment && level == 158 && variable == 192 && state.work == 8_586_562L && state.undoTop == 160
            else -> false
        }
        if (!matched) return
        matchedAttempts++
        matchedAttachment = false
        check(state.arithmeticLearningTrace == null)
        proof = ArithmeticLearningTrace(maxEvents = 1024, maxWords = 65536, integerProofOnly = true).apply {
            captureFirstInteger = true
            captureFirstIntegerAttachment = true
        }
        state.arithmeticLearningTrace = proof
        event("proof-anchor", state, "$level|$variable|$upper")
    }

    fun observeCommit(level: Int, variable: Int?, upper: Long?, trail: Int) {
        if (recoveryWindow && level == 146 && variable == 187 && upper == 0L && trail == 161) pendingFollowup = true
    }

    fun deriveInWindow(
        state: PropagationState,
        seed: Int,
        level: Int,
        derive: () -> ConflictAnalyzer.AnalysisResult.LearnedIntegerRow?,
    ): ConflictAnalyzer.AnalysisResult.LearnedIntegerRow? {
        if (!recoveryWindow) return derive()
        val workBefore = state.work
        val result = if (BYPASS_RESTART_TWELVE_DERIVATION) null else derive()
        event("window-derive", state, "$BYPASS_RESTART_TWELVE_DERIVATION|$seed|$level|" +
            "${state.work - workBefore}|${result != null}")
        return result
    }

    fun withhold(state: PropagationState, learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow): Boolean {
        if (recoveryWindow) {
            recoveryRows++
            event("window-row", state, "$WITHHOLD_REMAINING_RESTART_TWELVE_ROWS|${learned.backjumpLevel}|" +
                "${learned.fallbackClause.backjumpLevel}|${learned.row.directionHash}|${learned.row.bound}")
            return WITHHOLD_REMAINING_RESTART_TWELVE_ROWS
        }
        if (proof == null || matchedAttachment) return false
        matchedAttachment = true
        val row = learned.row
        val withhold = matchedAttempts == 1 || WITHHOLD_SECOND_RESTART_TWELVE_ROW
        event("proof-boundary", state, "$withhold|${learned.backjumpLevel}|" +
            "${learned.fallbackClause.backjumpLevel}|${row.guard}|${row.bound}|" +
            row.variables.indices.joinToString(",") { "${row.variables[it]}:${row.coefficients[it]}" })
        if (matchedAttempts == 2) {
            recoveryWindow = true
            event("window-open", state, learned.backjumpLevel.toString())
        }
        return withhold
    }

    private fun closeRecoveryWindow(state: PropagationState, reason: String) {
        if (!recoveryWindow) return
        recoveryWindow = false
        pendingFollowup = false
        event("window-close", state, "$reason|$recoveryRows")
    }

    private fun finishProof(state: PropagationState) {
        val captured = proof ?: return
        proof = null
        state.arithmeticLearningTrace = null
        val label = if (matchedAttempts == 1) "integer-first-proof" else "integer-proof"
        println("c $label-summary ${captured.truncated}|${captured.truncationCause}|" +
            "${captured.events.size}|${captured.omittedPayloads}|${state.baseFactorCount}")
        captured.events.forEach { println("c $label-event ${it.kind} ${it.data.joinToString(",")}") }
        val factors = captured.events.mapNotNull { event ->
            when (event.kind) {
                "analysis.seed" -> event.data[0].toInt()
                "integer.eliminate" -> event.data[1].toInt()
                else -> null
            }
        }.distinct()
        factors.filter { it in 0 until state.baseFactorCount }.forEach { factor ->
            println("c $label-factor $factor ${FactorCodecs.builtin.encodeToJsonElement(state.problem.factors[factor])}")
        }
        val bounds = (0 until state.problem.numIntVars).joinToString(",") { variable ->
            state.problem.intDomainOrNull(variable)?.let { "$variable:${it.min}:${it.max}" } ?: "$variable:open"
        }
        println("c $label-declared-box $bounds")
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
        closeRecoveryWindow(state, "root-restart")
        restart++
        pendingPick = true
        event("switch", state, detail)
    }

    fun rootPick(state: PropagationState, detail: String) {
        pendingPick = false
        pick(state, "pick", detail)
    }

    fun followupPick(state: PropagationState, detail: String) {
        pendingFollowup = false
        pick(state, "followup-pick", detail)
    }

    private fun pick(state: PropagationState, kind: String, detail: String) {
        val box = state.intDomains.joinToString(",") { "${it.min}:${it.max}:${it.holeCount}" }
        val bools = (0 until state.problem.numBoolVars).joinToString("") {
            when (state.boolValues[it]) {
                true -> "1"
                false -> "0"
                null -> "?"
            }
        }
        val reasons = state.intDomains.indices.joinToString(",") { "${state.intMinReason[it]}:${state.intMaxReason[it]}" }
        event(kind, state, "$detail|$box|$bools|$reasons")
    }

    fun finish(state: PropagationState) {
        finishProof(state)
        closeRecoveryWindow(state, "slice-exit")
        active = false
        println("c integer-early-journal ${events.size} $omitted")
        events.forEach { println("c integer-early-event $it") }
        events.clear()
    }
}
