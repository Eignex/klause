package com.eignex.klause.theory.qfnra

internal enum class WitnessSplitPhase { PROBE, DYADIC, AFFINE, LINE }

internal expect fun witnessSplitCounter(): LongArray
internal expect fun witnessSplitAllocatedBytes(): Long
internal expect fun witnessSplitEmit(line: String)

private const val FIELDS = 5
private const val FRACTIONS = 3 * FIELDS

internal fun witnessSplitFraction() {
    witnessSplitCounter()[FRACTIONS]++
}

internal inline fun <T> measureWitnessSplit(
    phase: WitnessSplitPhase,
    work: QfNraWork?,
    block: () -> T?,
): T? {
    val counters = witnessSplitCounter()
    if (phase == WitnessSplitPhase.PROBE) counters.fill(0)
    val startFractions = counters[FRACTIONS]
    val startWork = work?.spentWork
    val startBytes = witnessSplitAllocatedBytes()
    var outcome = 0L
    try {
        val result = block()
        outcome = if (result == null) 1L else 2L
        return result
    } finally {
        val endBytes = witnessSplitAllocatedBytes()
        val bytes = if (startBytes >= 0L && endBytes >= startBytes) endBytes - startBytes else -1L
        val workSpent = if (startWork != null) checkNotNull(work).spentWork - startWork else -1L
        val fractions = counters[FRACTIONS] - startFractions
        if (phase == WitnessSplitPhase.PROBE) {
            val sections = listOf("dyadic", "affine", "line").mapIndexed { index, name ->
                val first = index * FIELDS
                "$name=${counters.sliceArray(first until first + FIELDS).joinToString(",")}"
            }.joinToString(" ")
            witnessSplitEmit("witness-split probe=$outcome,$workSpent,$bytes,$fractions $sections")
        } else {
            val first = (phase.ordinal - 1) * FIELDS
            counters[first]++
            counters[first + 1] += if (outcome == 2L) 1 else 0
            counters[first + 2] += workSpent
            counters[first + 3] += bytes
            counters[first + 4] += fractions
        }
    }
}
