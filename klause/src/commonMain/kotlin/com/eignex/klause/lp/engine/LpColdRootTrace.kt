package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal const val OBSERVE_ROOT_FACTOR_REFRESH = false

internal enum class LpColdRootStage {
    COMPLETE_QUERY,
    MODEL_PROJECTION,
    NUMERICAL_PREPARATION,
    FLOATING,
    LIFT_BASIS,
    FULL_INPUT,
    EXACT,
    FULL_WARM_PREPARATION,
    FACTOR_REFRESH,
    INITIAL_HINTS,
}

internal class LpColdRootTrace {
    private val nanos = LongArray(LpColdRootStage.entries.size)
    var basis: Basis? = null
    var floatingPoint: DoubleArray? = null
    var factorsRefreshed = false

    fun record(stage: LpColdRootStage, elapsed: Long) {
        nanos[stage.ordinal] += elapsed
    }

    fun emit(point: List<BigFraction>?, hints: IntArray?, used: Boolean) {
        val clocks = LpColdRootStage.entries.joinToString(",") { "${it.name}:${nanos[it.ordinal]}" }
        val seats = basis?.status?.joinToString(",") { it.ordinal.toString() } ?: "-"
        val headings = basis?.basicVars?.joinToString(",") ?: "-"
        val doubles = floatingPoint?.joinToString(",") { it.toRawBits().toString(16) } ?: "-"
        val exact = point?.joinToString(",") { "${it.num}/${it.den}" } ?: "-"
        val suggestions = hints?.joinToString(",") ?: "-"
        println("COLD_ROOT_TRACE ns=$clocks headings=$headings seats=$seats floating=$doubles " +
            "exact=$exact hints=$suggestions used=$used factorsRefreshed=$factorsRefreshed")
    }
}

internal inline fun <T> LpColdRootTrace?.measure(stage: LpColdRootStage, action: () -> T): T {
    if (this == null) return action()
    val started = TimeSource.Monotonic.markNow()
    return try {
        action()
    } finally {
        record(stage, started.elapsedNow().inWholeNanoseconds)
    }
}
