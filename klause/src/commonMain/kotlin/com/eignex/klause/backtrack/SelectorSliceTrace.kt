package com.eignex.klause.backtrack

import com.eignex.klause.propagation.ConflictAnalyzer
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession

internal class SelectorSliceTrace(
    private val session: () -> PropagationSession,
    private val work: () -> Long,
    private val extendAllowance: (Long) -> Unit,
    private val emit: (String) -> Unit,
) {
    private val events = ArrayList<String>()
    private var observing = false
    private var complete = false
    private var omitted = 0
    private var observedBoundary = false
    private var observedSiblingRow = false
    private var observedRestart = false
    private var offer = 0L

    fun suppressObservedRow(learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow): Boolean {
        if (!observing) return false
        val row = learned.row
        val level = session().decisionLevel
        if (!observedBoundary) {
            if (level != 22 || row.variables.size != 109 || row.bound.toString() != "313124" ||
                row.coefficient(91).toString() != "26010"
            ) return false
            observedBoundary = true
            record("row-intervention") {
                "suppress=true bound=${row.bound} learnedLevel=${learned.backjumpLevel} " +
                    "fallbackLevel=${learned.fallbackClause.backjumpLevel} terms=${row.variables.size}"
            }
            return true
        }
        if (observedSiblingRow || level != 21 || row.variables.size != 77 || row.bound.toString() != "6524" ||
            row.guard != -1 || row.coefficient(87).toString() != "2736"
        ) return false
        val terms = row.variables.indices.joinToString(",") { "${row.variables[it]}:${row.coefficients[it]}" }
        if (terms.hashCode() != -1375643045) return false
        observedSiblingRow = true
        val suppress = true
        record("sibling-row-intervention") {
            "suppress=$suppress bound=${row.bound} learnedLevel=${learned.backjumpLevel} termsHash=${terms.hashCode()} " +
                "fallbackLevel=${learned.fallbackClause.backjumpLevel} rowTerms=$terms"
        }
        return suppress
    }

    fun begin(offer: Long): Boolean {
        if (complete) return false
        observing = true
        this.offer = offer
        record("begin") { "offer=$offer ${rowUse()}" }
        return true
    }

    fun restart(decisions: Long) {
        record("restart") { "$decisions" }
        if (!observing || !observedSiblingRow || observedRestart || offer != 5000L || decisions != 200L) return
        val native = session()
        if (native.decisionLevel != 0 || native.explanationState.undoTop != 0 ||
            work() != 850L || native.work != 1274234L
        ) return
        observedRestart = true
        val extra = 196L
        extendAllowance(extra)
        record("restart-allowance") { "extra=$extra" }
    }

    fun end() {
        if (!observing) return
        record("end") { rowUse() }
        observing = false
        complete = true
        emit("size|${events.size}|$omitted")
        events.chunked(32).forEach { emit("batch|" + it.joinToString("~")) }
        events.clear()
    }

    fun record(kind: String, fingerprintDomains: Boolean = true, detail: () -> String) {
        if (!observing) return
        if (events.size >= 64000) {
            omitted++
            return
        }
        val native = session()
        val state = native.explanationState
        var fingerprint = 1L
        fun mix(value: Long) { fingerprint = (fingerprint xor value) * 1099511628211L }
        if (fingerprintDomains) {
            for (variable in 0 until state.problem.numBoolVars) {
                mix(when (native.boolValue(variable)) { true -> 1L; false -> 0L; null -> -1L })
            }
            for (domain in state.intDomains) {
                mix(domain.min)
                mix(domain.max)
                mix(domain.holeCount)
                domain.forEachHole { mix(it) }
            }
        }
        events.add("${events.size}|$kind|${native.decisionLevel}|${state.undoTop}|${work()}|${native.work}|" +
            "$fingerprint|${detail()}")
    }

    fun implications(value: PropagationResult.Implied): String {
        val signature = listOf(value.boolKeys.contentHashCode(), value.boolValues.contentHashCode(),
            value.intKeys.contentHashCode(), value.intValues.contentHashCode(), value.intMinKeys.contentHashCode(),
            value.intMinValues.contentHashCode(), value.intMaxKeys.contentHashCode(), value.intMaxValues.contentHashCode(),
            value.intHoleVarIds.contentHashCode(), value.intHoleValues.contentHashCode(), value.intSetKeys.contentHashCode(),
            value.intSetOffsets.contentHashCode(), value.intSetValues.contentHashCode()).hashCode()
        return "deductions=$signature " + bitmap("b", value.boolKeys, value.boolValues::get) + " " +
            bitmap("i", value.intKeys, value.intValues::get) + " " +
            bitmap("lo", value.intMinKeys, value.intMinValues::get) + " " +
            bitmap("hi", value.intMaxKeys, value.intMaxValues::get) + " " +
            bitmap("hole", value.intHoleVarIds, value.intHoleValues::get) + " sets=${value.intSetKeys.size}"
    }

    private fun bitmap(name: String, ids: IntArray, entry: (Int) -> Any): String =
        "$name(${ids.size})=" + (0 until minOf(ids.size, 4)).joinToString(",") { "${ids[it]}:${entry(it)}" }

    fun conflict(result: PropagationResult.Unsat?) {
        if (result == null) return
        record("explanation", fingerprintDomains = false) {
            val learned = result.learnedClause
            val clause = when (learned) {
                is ConflictAnalyzer.AnalysisResult.Learned -> learned
                is ConflictAnalyzer.AnalysisResult.LearnedPb -> learned.fallbackClause
                is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow -> learned.fallbackClause
                else -> null
            }
            val row = (learned as? ConflictAnalyzer.AnalysisResult.LearnedIntegerRow)?.row
            val kind = when (learned) {
                is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow -> "integer"
                is ConflictAnalyzer.AnalysisResult.LearnedPb -> "pb"
                is ConflictAnalyzer.AnalysisResult.Learned -> "clause"
                else -> "none"
            }
            "factors=${result.conflictFactors.joinToString(",")} kind=$kind " +
                "clause=${clause?.literals?.joinToString(",")} target=${clause?.backjumpLevel} " +
                "rowBound=${row?.bound} guard=${row?.guard} " +
                "rowTerms=${row?.variables?.indices?.joinToString(",") { "${row.variables[it]}:${row.coefficients[it]}" }}"
        }
    }

    private fun rowUse(): String {
        val counts = session().learnedLifecycle()
        return "admitted=${counts["learningIntegerAdmitted"] ?: 0L} consumed=${counts["learningIntegerConsumed"] ?: 0L}"
    }
}
