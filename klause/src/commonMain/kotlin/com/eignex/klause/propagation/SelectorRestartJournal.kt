package com.eignex.klause.propagation

internal class SelectorRestartJournal {
    private val events = ArrayList<String>()
    private var omitted = 0
    private var started = false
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

    fun finish() {
        active = false
        println("c integer-early-journal ${events.size} $omitted")
        events.forEach { println("c integer-early-event $it") }
        events.clear()
    }
}
