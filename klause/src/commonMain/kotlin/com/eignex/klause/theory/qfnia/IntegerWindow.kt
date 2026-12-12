package com.eignex.klause.theory.qfnia

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus

internal data class IntegerWindow(val lower: BigInt?, val upper: BigInt?) {
    fun empty(): Boolean = lower != null && upper != null && lower > upper
    fun bounded(): Boolean = lower != null && upper != null
    fun fixed(): Boolean = lower != null && lower == upper
    fun contains(value: BigInt): Boolean = (lower == null || value >= lower) && (upper == null || value <= upper)
    fun center(): BigInt = when {
        lower != null && lower > BIG_ZERO -> lower
        upper != null && upper < BIG_ZERO -> upper
        else -> BIG_ZERO
    }
}

// Each widening emits the new Cartesian tuples. Existing points have one owner in the earlier shells.
internal fun integerCandidateTuples(
    windows: List<IntegerWindow>,
    open: List<Int>,
    hints: List<BigInt>,
    arithmetic: PolynomialArithmetic,
): Sequence<List<BigInt>> = sequence {
    val centers = windows.map(IntegerWindow::center)
    if (open.isEmpty()) {
        yield(centers)
        return@sequence
    }
    val values = open.map { arrayListOf(centers[it]) }
    val seen = values.map { it.toMutableSet() }
    var radius = BIG_ZERO
    var round = 0
    while (true) {
        arithmetic.step()
        val before = IntArray(open.size) { if (round == 0) 0 else values[it].size }
        for ((index, id) in open.withIndex()) {
            val center = centers[id]
            val window = windows[id]
            val next = listOfNotNull(center + radius, center - radius, hints.getOrNull(round))
            for (value in next) if (window.contains(value) && seen[index].add(value)) values[index] += value
        }
        for (pivot in open.indices) {
            val lo = IntArray(open.size) { if (it == pivot) before[it] else 0 }
            val hi = IntArray(open.size) { if (it < pivot) before[it] else values[it].size }
            if (lo.indices.any { lo[it] == hi[it] }) continue
            val offsets = lo.copyOf()
            while (true) {
                arithmetic.step()
                val point = centers.toMutableList()
                for ((index, id) in open.withIndex()) point[id] = values[index][offsets[index]]
                yield(point)
                var digit = offsets.lastIndex
                while (digit >= 0 && ++offsets[digit] == hi[digit]) {
                    offsets[digit] = lo[digit]
                    digit--
                }
                if (digit < 0) break
            }
        }
        if (open.all { id ->
                val window = windows[id]
                window.lower?.let { centers[id] - radius <= it } == true &&
                    window.upper?.let { centers[id] + radius >= it } == true
            }
        ) break
        radius += BIG_ONE
        if (round < hints.size) round++
    }
}
