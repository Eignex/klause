package com.eignex.klause.solver.search

import com.eignex.util.arrays.emptyIntArray

// Counts distinct decision levels in a clause without per-clause allocation. Reads the level of each literal once
// and in order, except that a unit clause needs none. Clauses up to four literals stay in registers; wider clauses
// track levels 0..63 and the first out-of-range 64-level band in Long bitmasks before spilling remaining bands into
// a compact reusable IntArray scratchpad.
internal class DistinctLevelCounter {
    private var scratch = emptyIntArray()

    fun release() {
        scratch = emptyIntArray()
    }

    fun count(literals: IntArray, lookup: LiteralLevelLookup): Int = when (literals.size) {
        0 -> 0
        1 -> 1
        2 -> if (lookup.levelOf(literals[0]) == lookup.levelOf(literals[1])) 1 else 2
        3 -> countThree(lookup.levelOf(literals[0]), lookup.levelOf(literals[1]), lookup.levelOf(literals[2]))
        4 -> countFour(
            lookup.levelOf(literals[0]),
            lookup.levelOf(literals[1]),
            lookup.levelOf(literals[2]),
            lookup.levelOf(literals[3]),
        )
        else -> countWide(literals, lookup)
    }

    private fun countThree(l0: Int, l1: Int, l2: Int): Int {
        var distinct = 1
        if (l1 != l0) distinct++
        if (l2 != l0 && l2 != l1) distinct++
        return distinct
    }

    private fun countFour(l0: Int, l1: Int, l2: Int, l3: Int): Int =
        countThree(l0, l1, l2) + if (l3 != l0 && l3 != l1 && l3 != l2) 1 else 0

    private fun countWide(literals: IntArray, lookup: LiteralLevelLookup): Int {
        var lowMask = 0L
        var i = 0
        val n = literals.size
        while (i < n) {
            val level = lookup.levelOf(literals[i])
            if ((level and LEVEL_BAND_MASK) != 0) {
                return countDeep(literals, i, level, lowMask, lookup)
            }
            lowMask = lowMask or (1L shl level)
            i++
        }
        return lowMask.countOneBits()
    }

    private fun countDeep(
        literals: IntArray,
        firstDeepIndex: Int,
        firstDeepLevel: Int,
        initialLowMask: Long,
        lookup: LiteralLevelLookup,
    ): Int {
        var lowMask = initialLowMask
        val hiBase = firstDeepLevel and LEVEL_BAND_MASK
        var hiMask = 1L shl (firstDeepLevel and LEVEL_BIT_MASK)
        var otherCount = 0
        var lastOther = firstDeepLevel
        for (i in firstDeepIndex + 1 until literals.size) {
            val level = lookup.levelOf(literals[i])
            when (level and LEVEL_BAND_MASK) {
                0 -> lowMask = lowMask or (1L shl level)
                hiBase -> hiMask = hiMask or (1L shl (level and LEVEL_BIT_MASK))
                else -> {
                    if (level == lastOther) continue
                    lastOther = level
                    if (otherCount <= LEARNED_LBD_LINEAR_SCAN_LIMIT && containsLevel(otherCount, level)) continue
                    if (otherCount == 0) ensureScratch(LEARNED_LBD_LINEAR_SCAN_LIMIT)
                    if (otherCount == LEARNED_LBD_LINEAR_SCAN_LIMIT) {
                        if (i == literals.lastIndex) {
                            return lowMask.countOneBits() + hiMask.countOneBits() + otherCount + 1
                        }
                        // Beyond the linear scan limit, collect the remaining levels and deduplicate by sorting once.
                        ensureScratch(otherCount + (literals.size - i))
                    }
                    scratch[otherCount++] = level
                }
            }
        }
        val distinct = if (otherCount > LEARNED_LBD_LINEAR_SCAN_LIMIT) sortAndCountDistinct(otherCount) else otherCount
        return lowMask.countOneBits() + hiMask.countOneBits() + distinct
    }

    private fun containsLevel(count: Int, level: Int): Boolean {
        for (k in 0 until count) {
            if (scratch[k] == level) return true
        }
        return false
    }

    private fun sortAndCountDistinct(count: Int): Int {
        scratch.sort(0, count)
        var distinct = 1
        for (k in 1 until count) if (scratch[k] != scratch[k - 1]) distinct++
        return distinct
    }

    private fun ensureScratch(required: Int) {
        if (scratch.size < required) {
            val doubled = if (scratch.size > Int.MAX_VALUE / 2) required else maxOf(required, scratch.size * 2)
            scratch = scratch.copyOf(doubled)
        }
    }

    private companion object {
        const val LEVEL_BAND_MASK = -64
        const val LEVEL_BIT_MASK = 63
    }
}
