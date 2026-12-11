package com.eignex.klause.propagation

import com.eignex.klause.ir.Lit

internal class SelectorGrantTrace(private val emit: (String) -> Unit) {
    private val events = ArrayList<String>()
    private var grants = 0
    private var omitted = 0
    private var lastPoolVersion = 0L
    private var lastCutoff: Double? = null
    private val proofRows = linkedMapOf<IntegerConflictRow, Int>()

    fun open(work: Long, offered: Long, state: PropagationState) {
        grants++
        if (grants != 1) return
        state.selectorGrantTrace = this
        record("open $work $offered ${state.currentLevel} ${state.work}")
    }

    fun pooled(version: Long, value: Double) {
        if (grants != 1 || lastPoolVersion == version) return
        lastPoolVersion = version
        record("pool $version $value")
    }

    fun cutoff(value: Double) {
        if (grants != 1 || lastCutoff == value) return
        lastCutoff = value
        record("cutoff $value")
    }

    fun admitted(row: IntegerConflictRow, state: PropagationState) {
        record("admit ${state.work} ${state.currentLevel} ${row.directionHash} ${row.bound} ${row.guard}")
    }

    fun derived(factor: Int, learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow, state: PropagationState) {
        if (proofRows.size >= 8) return
        val row = learned.row
        val ordinal = proofRows.size
        proofRows[row] = ordinal
        val terms = row.variables.indices.joinToString(",") { "${row.variables[it]}:${row.coefficients[it]}" }
        val fallback = learned.fallbackClause.literals.joinToString(",") { literal ->
            val variable = Lit.variable(literal)
            if (variable < state.problem.numBoolVars) literal.toString()
            else {
                val atom = state.atomIdOf(variable)
                "$literal:${state.atoms.intVar[atom]}:${state.atoms.kind[atom]}:${state.atoms.threshold[atom]}"
            }
        }
        record("proof $ordinal $factor ${row.directionHash} ${row.bound} ${row.guard} ${learned.backjumpLevel} " +
            "$terms ${fallback.ifEmpty { "-" }}")
    }

    fun mapped(learned: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow, nativeLevel: Int, usable: Boolean) {
        val ordinal = proofRows[learned.row] ?: return
        record("proof-map $ordinal $nativeLevel ${learned.backjumpLevel} $usable")
    }

    fun assertion(row: IntegerConflictRow, state: PropagationState, before: Int, consistent: Boolean) {
        val ordinal = proofRows[row] ?: return
        record("proof-assertion $ordinal ${state.currentLevel} $consistent ${boundChanges(row, state, before)}")
    }

    fun deferred(row: IntegerConflictRow, state: PropagationState, before: Int, level: Int) {
        val ordinal = proofRows[row] ?: return
        record("proof-fallback $ordinal $level ${boundChanges(row, state, before)}")
    }

    private fun boundChanges(row: IntegerConflictRow, state: PropagationState, before: Int): String =
        buildString {
            for (variable in row.variables) {
                val prior = state.domainAt(variable, before)
                val current = state.intDomains[variable]
                if (prior.min == current.min && prior.max == current.max) continue
                if (isNotEmpty()) append(',')
                append("$variable:${prior.min}:${prior.max}:${current.min}:${current.max}")
            }
        }.ifEmpty { "-" }

    fun used(row: IntegerConflictRow, state: PropagationState, deductions: Long, consistent: Boolean) {
        record("use ${state.work} ${state.currentLevel} ${row.directionHash} ${row.bound} ${row.guard} " +
            "$deductions $consistent")
    }

    fun publication(value: Double, work: Long, state: PropagationState) {
        if (grants == 1) snapshot("publish $value $work", state)
    }

    fun settle(work: Long, state: PropagationState) {
        if (grants != 1) return
        state.selectorGrantTrace = null
        snapshot("settle $work", state)
    }

    private fun snapshot(event: String, state: PropagationState) {
        record("$event ${state.work} ${state.integerRowsDerived} ${state.integerRowAnalysisWork} " +
            "${state.integerRowAttachmentWork} ${state.integerRowPropagationWork} " +
            "${state.integerRowPostInitialUsefulFires} ${state.integerRowRetainedSeedUses} " +
            "${state.integerRowRetainedEndpointUses}")
    }

    private fun record(event: String) {
        if (events.size < 1024) events.add(event) else omitted++
    }

    fun flush() {
        emit("end $grants $omitted")
        events.forEach(emit)
        events.clear()
        proofRows.clear()
    }
}
