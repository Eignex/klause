package com.eignex.klause.propagation

// Decides which derived integer rows are worth storing beside their clause. Upkeep costs about the same for every row,
// but each resolution can weaken the row, and how fast that happens depends on the model. So the search measures it:
// rows are grouped by the bit length of their resolution count, and a group is stored while its fires that change a
// bound, per upkeep step, stay within a factor of the best shallower group.
internal class IntegerRowYield {
    private val upkeep = LongArray(GROUPS)
    private val useful = LongArray(GROUPS)
    private val withheld = LongArray(GROUPS)

    fun noteUpkeep(resolutions: Int) {
        upkeep[group(resolutions)]++
    }

    fun noteUseful(resolutions: Int) {
        useful[group(resolutions)]++
    }

    // A withheld group still stores a sample of its rows, so its yield follows the search.
    fun admits(resolutions: Int): Boolean =
        pays(resolutions) || withheld[group(resolutions)]++ % SAMPLE_INTERVAL == SAMPLE_INTERVAL - 1

    fun pays(resolutions: Int): Boolean {
        val group = group(resolutions)
        if (upkeep[group] < EVIDENCE) return true
        for (shallower in 0 until group) {
            if (upkeep[shallower] < EVIDENCE) continue
            // Compared as doubles, since the products of long counts can pass a word.
            val best = useful[shallower].toDouble() / upkeep[shallower]
            if (useful[group].toDouble() / upkeep[group] * YIELD_FACTOR < best) return false
        }
        return true
    }

    private fun group(resolutions: Int): Int = Int.SIZE_BITS - resolutions.countLeadingZeroBits()

    private companion object {
        const val GROUPS = Int.SIZE_BITS + 1
        const val EVIDENCE = 100_000L
        const val YIELD_FACTOR = 4
        const val SAMPLE_INTERVAL = 16L
    }
}
