package com.eignex.klause.propagation

import com.eignex.klause.ir.Problem
import com.eignex.klause.util.work.paused

internal class PropagationSessionBuffers(
    val boolPinned: IntArray,
    val intPinnedSet: BooleanArray,
    val intPinnedVal: LongArray,
    val impliedIntUndo: IntArray,
) {
    companion object {
        fun preparation(problem: Problem): Sequence<PropagationSessionBuffers?> = sequence {
            val boolPinned = prepareAbsentColumn(problem.numBoolVars)
            val intPinnedSet = paused(BooleanArray(problem.numIntVars))
            val intPinnedVal = paused(LongArray(problem.numIntVars))
            val impliedIntUndo = prepareAbsentColumn(problem.numIntVars)
            yield(PropagationSessionBuffers(boolPinned, intPinnedSet, intPinnedVal, impliedIntUndo))
        }
    }
}
