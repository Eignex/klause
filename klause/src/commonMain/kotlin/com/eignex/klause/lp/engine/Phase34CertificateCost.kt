package com.eignex.klause.lp.engine

import kotlin.time.TimeSource

internal enum class CertificateCostSlice {
    ADMISSION, INPUT_VECTOR, SEATING, VIOLATION, SCHEDULE, CONVERGENTS, ENTRY_REPAIR,
    FIXED_POINT, BIG_POINT, FIXED_DUAL, BIG_DUAL, EXACT_POINT_INPUT, EXACT_POINT_CHECK,
    EXACT_POINT_GENERATION, FARKAS_INTEGER, FARKAS_ROUNDED, FARKAS_CHECK,
}

internal class CertificateCost {
    private val started = TimeSource.Monotonic.markNow()
    val nanos = LongArray(CertificateCostSlice.entries.size)
    val calls = IntArray(CertificateCostSlice.entries.size)

    inline fun <T> time(slice: CertificateCostSlice, block: () -> T): T {
        val mark = TimeSource.Monotonic.markNow()
        try {
            return block()
        } finally {
            nanos[slice.ordinal] += mark.elapsedNow().inWholeNanoseconds
            calls[slice.ordinal]++
        }
    }

    fun report(kind: String, columns: Int, rows: Int, outcome: String, work: Long, details: String) {
        val elapsed = started.elapsedNow().inWholeNanoseconds
        val stages = CertificateCostSlice.entries.filter { calls[it.ordinal] > 0 }.joinToString(",") {
            "${it.name}:${calls[it.ordinal]}:${nanos[it.ordinal]}"
        }
        println("LP_CERT_COST kind=$kind columns=$columns rows=$rows outcome=$outcome work=$work total=$elapsed details=$details stages=$stages")
    }
}
