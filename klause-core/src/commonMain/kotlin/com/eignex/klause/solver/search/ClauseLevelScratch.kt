package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList

// Reusable scratchpad for clause decision-level operations shared across CDCL conflict analyzers and clause stores:
// distinct sorted levels, LBD counting, abstract level bitmasks, and asserting/backjump level summaries.
@InternalKlauseApi
class ClauseLevelScratch {
    var marks = GenerationMarks(0)
    val scratch = IntArrayList()

    fun release() {
        marks = GenerationMarks(0)
        scratch.clear()
    }

    inline fun distinctSortedLevels(
        count: Int,
        maxLevelHint: Int = -1,
        extraLevel: Int = -1,
        onStep: () -> Boolean = { true },
        levelAt: (Int) -> Int,
    ): IntArray {
        if (count == 0 && extraLevel < 0) return emptyIntArray()
        if (maxLevelHint >= 0) marks.ensureCapacity(maxLevelHint + 1)
        marks.clear()
        scratch.clear()
        if (extraLevel >= 0) {
            marks.ensureCapacity(extraLevel + 1)
            marks.add(extraLevel)
            scratch.add(extraLevel)
        }
        for (i in 0 until count) {
            if (!onStep()) return emptyIntArray()
            val level = levelAt(i)
            if (level >= 0) {
                marks.ensureCapacity(level + 1)
                if (marks.add(level)) scratch.add(level)
            }
        }
        return scratch.toIntArray().apply { sort() }
    }

    inline fun countDistinctLevels(
        count: Int,
        minLevel: Int = 0,
        extraLevel: Int = -1,
        levelAt: (Int) -> Int,
    ): Int {
        marks.clear()
        var distinct = 0
        if (extraLevel >= minLevel) {
            marks.ensureCapacity(extraLevel + 1)
            marks.add(extraLevel)
            distinct = 1
        }
        for (i in 0 until count) {
            val level = levelAt(i)
            if (level >= minLevel) {
                marks.ensureCapacity(level + 1)
                if (marks.add(level)) distinct++
            }
        }
        return distinct
    }

    @InternalKlauseApi
    companion object {
        inline fun abstractLevelMask(
            count: Int,
            bindingTop: Int,
            onStep: () -> Boolean = { true },
            levelAt: (Int) -> Int,
        ): Long {
            var mask = 0L
            for (i in 0 until count) {
                if (!onStep()) return 0L
                val lvl = levelAt(i)
                if (lvl > bindingTop) mask = mask or (1L shl (lvl and 63))
            }
            return mask
        }

        // Summarizes a clause's levels in one pass: highest level, count of literals at that highest level,
        // and the second-highest (backjump) level.
        inline fun summarizeLevels(
            count: Int,
            levelAt: (Int) -> Int,
            onSummary: (topLevel: Int, countAtTop: Int, backjumpLevel: Int) -> Unit,
        ) {
            var top = 0
            var atTop = 0
            var backjump = 0
            for (i in 0 until count) {
                val lvl = levelAt(i)
                if (lvl > top) {
                    backjump = top
                    top = lvl
                    atTop = 1
                } else if (lvl == top) {
                    atTop++
                } else if (lvl > backjump) {
                    backjump = lvl
                }
            }
            onSummary(top, atTop, backjump)
        }
    }
}
