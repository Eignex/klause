package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Move
import com.eignex.klause.util.work.paused

/**
 * Tabu and activity bookkeeping that [LocalSearchState]'s apply path advances: the accepted-move [step] clock, the
 * per-variable [lastTouched] stamps and the cross-epoch [touchCount] histogram.
 */
class TabuBook private constructor(
    problem: Problem,
    /** Step at which each variable last moved, reset with the tabu window. Bool ids come first, then int ids offset
     *  by `numBoolVars`, then real ids offset by `numBoolVars + numIntVars`. */
    val lastTouched: LongArray,
    /** Moves applied to each variable across the whole run, indexed like [lastTouched]; survives [reset]. */
    val touchCount: IntArray,
) {
    constructor(problem: Problem) : this(
        problem, LongArray(problem.numBoolVars + problem.numIntVars + problem.numRealVars),
        IntArray(problem.numBoolVars + problem.numIntVars + problem.numRealVars),
    )

    internal companion object {
        fun preparation(problem: Problem): Sequence<TabuBook?> = sequence {
            val slots = problem.numBoolVars + problem.numIntVars + problem.numRealVars
            val lastTouched = paused(LongArray(slots))
            val touchCount = IntArray(slots)
            yield(TabuBook(problem, lastTouched, touchCount))
        }
    }

    private val numBoolVars: Int = problem.numBoolVars
    private val numDiscreteVars: Int = problem.numBoolVars + problem.numIntVars

    /** Accepted-move counter, the clock [lastTouched] is stamped with. */
    var step: Long = 0L
        internal set

    internal fun reset() {
        for (i in lastTouched.indices) lastTouched[i] = 0L
        step = 0L
    }

    /** True iff [move]'s var moved within the last [tenure] accepted moves; a compound is tabu when any part is. */
    fun isTaboo(move: Move, tenure: Int): Boolean {
        if (tenure <= 0) return false
        if (move is Move.Compound) return anyTaboo(move.parts, tenure)
        return isTabooSlot(slotOf(MoveSink.keyOf(move)), tenure)
    }

    internal fun isTabooAt(sink: MoveSink, index: Int, tenure: Int): Boolean {
        val compound = sink.compoundOrNullAt(index)
        if (compound != null) return anyTaboo(compound.parts, tenure)
        return isTabooSlot(slotOf(sink.keyAt(index)), tenure)
    }

    private fun anyTaboo(parts: List<Move>, tenure: Int): Boolean {
        if (parts !is RandomAccess) return parts.any { isTabooSlot(slotOf(MoveSink.keyOf(it)), tenure) }
        for (i in parts.indices) {
            if (isTabooSlot(slotOf(MoveSink.keyOf(parts[i])), tenure)) return true
        }
        return false
    }

    // The lastTouched index of the variable a packed primitive move sets.
    internal fun slotOf(key: Long): Int = MoveSink.varOf(key) + when {
        MoveSink.isIntSet(key) -> numBoolVars
        MoveSink.isRealSet(key) -> numDiscreteVars
        else -> 0
    }

    private fun isTabooSlot(slot: Int, tenure: Int): Boolean {
        val touched = lastTouched[slot]
        if (touched == 0L) return false
        return step - touched < tenure
    }
}
