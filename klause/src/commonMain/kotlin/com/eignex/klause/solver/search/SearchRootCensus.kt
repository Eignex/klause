package com.eignex.klause.solver.search

import kotlin.time.TimeSource

internal class SearchRootCensus(val checkpoint: (String) -> Unit) {
    var rounds = 0
    var pending = 0
    var dispatches = 0
    val times = LinkedHashMap<String, LongArray>()

    fun report(name: String = "SEARCH_ROOT") {
        val phases = times.entries.joinToString(" ") { (phase, value) ->
            "$phase=${value[0]},${value[1]}"
        }
        println("$name rounds=$rounds pending=$pending dispatches=$dispatches $phases")
    }
}

internal inline fun <T> SearchRootCensus?.measure(phase: String, action: () -> T): T {
    if (this == null) return action()
    val started = TimeSource.Monotonic.markNow()
    try {
        return action()
    } finally {
        val elapsed = started.elapsedNow().inWholeNanoseconds
        val stats = times.getOrPut(phase) { LongArray(2) }
        stats[0]++
        stats[1] += elapsed
    }
}
