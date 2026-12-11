package com.eignex.klause.backtrack

import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession

internal class SelectorSliceTrace(
    private val session: () -> PropagationSession,
    private val work: () -> Long,
    private val emit: (String) -> Unit,
) {
    private val events = ArrayList<String>()
    private var observing = false
    private var complete = false
    private var omitted = 0

    fun begin(offer: Long): Boolean {
        if (complete) return false
        observing = true
        record("begin") { "offer=$offer ${rowUse()}" }
        return true
    }

    fun end() {
        if (!observing) return
        record("end") { rowUse() }
        observing = false
        complete = true
        emit("size|${events.size}|$omitted")
        events.forEach(emit)
        events.clear()
    }

    fun record(kind: String, detail: () -> String) {
        if (!observing) return
        if (events.size >= 768) {
            omitted++
            return
        }
        val native = session()
        val state = native.explanationState
        var fingerprint = 1L
        fun mix(value: Long) { fingerprint = (fingerprint xor value) * 1099511628211L }
        for (variable in 0 until state.problem.numBoolVars) {
            mix(when (native.boolValue(variable)) { true -> 1L; false -> 0L; null -> -1L })
        }
        for (domain in state.intDomains) {
            mix(domain.min)
            mix(domain.max)
            mix(domain.holeCount)
            domain.forEachHole { mix(it) }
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

    private fun rowUse(): String {
        val counts = session().learnedLifecycle()
        return "admitted=${counts["learningIntegerAdmitted"] ?: 0L} consumed=${counts["learningIntegerConsumed"] ?: 0L}"
    }
}
