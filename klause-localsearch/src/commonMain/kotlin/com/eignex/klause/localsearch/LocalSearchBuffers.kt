package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assignment
import com.eignex.klause.util.work.paused
import com.eignex.klause.util.work.prepared
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.collections.IntSwapSet
import com.eignex.util.collections.cooperative.prepareIntSwapSet

internal class LocalSearchBuffers(
    val assignment: Assignment,
    val violated: IntSwapSet,
    val factorDegree: IntArray,
    val intPayload: IntArray,
    val longPayload: LongArray,
    val refPayload: Array<Any?>,
    val doublePayload: DoubleArray,
    val tabu: TabuBook,
    val cachedBoolBreakCount: IntArray,
    val cachedBoolMakeCount: IntArray,
    val probeTouched: BooleanArray,
    val probeWasViolated: BooleanArray,
) {
    companion object {
        fun preparation(problem: Problem): Sequence<LocalSearchBuffers?> = sequence {
            val assignment = prepared(
                Assignment.preparation(problem.numBoolVars, problem.numIntVars, problem.numRealVars),
            )
            val violated = prepared(prepareIntSwapSet(problem.numFactors, INITIALIZATION_BATCH))
            val factorDegree = paused(IntArray(problem.numFactors))
            val intPayload = paused(IntArray(problem.numFactors))
            val longPayload = paused(LongArray(problem.numFactors))
            val refPayload = paused(arrayOfNulls<Any>(problem.numFactors))
            val doublePayload = if (problem.numRealVars == 0) emptyDoubleArray() else DoubleArray(problem.numFactors)
            yield(null)
            val tabu = prepared(TabuBook.preparation(problem))
            val cachedBoolBreakCount = paused(IntArray(problem.numBoolVars))
            val cachedBoolMakeCount = paused(IntArray(problem.numBoolVars))
            val probeTouched = paused(BooleanArray(problem.numFactors))
            val probeWasViolated = paused(BooleanArray(problem.numFactors))
            yield(LocalSearchBuffers(
                assignment,
                violated,
                factorDegree,
                intPayload,
                longPayload,
                refPayload,
                doublePayload,
                tabu,
                cachedBoolBreakCount,
                cachedBoolMakeCount,
                probeTouched,
                probeWasViolated,
            ))
        }
    }
}
