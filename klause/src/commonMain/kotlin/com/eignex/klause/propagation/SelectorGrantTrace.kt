package com.eignex.klause.propagation

internal class SelectorGrantTrace(private val emit: (String) -> Unit) {
    private val events = ArrayList<String>()
    private var grants = 0
    private var omitted = 0
    private var lastPoolVersion = 0L
    private var lastCutoff: Double? = null
    private val analysisCharges = linkedMapOf<String, Long>()
    private val analysisAttempts = linkedMapOf<String, Int>()
    private val proofRows = ArrayList<IntegerConflictRow>()
    private val handoffs = ArrayList<String>()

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
        handoff("admitted ${rowId(row)} ${state.currentLevel}")
    }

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

    fun analysis(phase: String, work: Long) {
        analysisCharges[phase] = analysisCharges.getOrElse(phase) { 0L } + work
        analysisAttempts[phase] = analysisAttempts.getOrElse(phase) { 0 } + 1
    }

    fun attempt(factor: Int, level: Int, target: Int, cost: Long, outcome: String, row: IntegerConflictRow?) {
        val ordinal = if (row == null) -1 else proofRows.size.also {
            if (it < 1024) proofRows.add(row)
        }
        handoff("attempt $ordinal $factor $level $target $cost $outcome")
    }

    fun mapped(row: IntegerConflictRow, level: Int, target: Int, outcome: String) {
        handoff("mapped ${rowId(row)} $level $target $outcome")
    }

    fun premise(row: IntegerConflictRow, level: Int, target: Int, variable: Int, upper: Boolean,
        cause: String, allAtTarget: Boolean, signedAtTarget: Boolean) {
        handoff("premise ${rowId(row)} $level $target $variable $upper $cause $allAtTarget $signedAtTarget")
    }

    private fun rowId(row: IntegerConflictRow): Int = proofRows.indexOfFirst { it === row }

    private fun handoff(data: String) {
        if (handoffs.size < 1024) handoffs.add(data) else omitted++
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
        for ((phase, charge) in analysisCharges) {
            emit("analysis $phase ${analysisAttempts.getValue(phase)} $charge")
        }
        handoffs.forEach { emit("handoff $it") }
        events.clear()
        handoffs.clear()
        proofRows.clear()
    }
}
