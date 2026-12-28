package com.eignex.klause.localsearch

import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.prepared
import com.eignex.klause.solution.Assignment
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.paused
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
    val boolConfChange: BooleanArray,
    val intConfChange: BooleanArray,
    val confNeighbours: BooleanArray,
    val probeTouched: BooleanArray,
    val probeWasViolated: BooleanArray,
) {
    companion object {
        fun preparation(problem: Problem, work: WorkMeter? = null): Sequence<LocalSearchBuffers?> = sequence {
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
            val boolConfChange = paused(BooleanArray(problem.numBoolVars))
            val intConfChange = paused(BooleanArray(problem.numIntVars))
            val confNeighbours = paused(BooleanArray(problem.numFactors))
            val probeTouched = paused(BooleanArray(problem.numFactors))
            val probeWasViolated = paused(BooleanArray(problem.numFactors))
            for (from in 0 until problem.numBoolVars step INITIALIZATION_BATCH) {
                val end = minOf(from + INITIALIZATION_BATCH, problem.numBoolVars)
                boolConfChange.fill(true, from, end)
                work?.charge((end - from).toLong())
                yield(null)
            }
            for (from in 0 until problem.numIntVars step INITIALIZATION_BATCH) {
                val end = minOf(from + INITIALIZATION_BATCH, problem.numIntVars)
                intConfChange.fill(true, from, end)
                work?.charge((end - from).toLong())
                yield(null)
            }
            for (from in 0 until problem.numFactors step INITIALIZATION_BATCH) {
                val end = minOf(from + INITIALIZATION_BATCH, problem.numFactors)
                for (i in from until end) confNeighbours[i] = problem.factors[i] !is ObjectiveBoundFactor
                work?.charge((end - from).toLong())
                yield(null)
            }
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
                boolConfChange,
                intConfChange,
                confNeighbours,
                probeTouched,
                probeWasViolated,
            ))
        }
    }
}
