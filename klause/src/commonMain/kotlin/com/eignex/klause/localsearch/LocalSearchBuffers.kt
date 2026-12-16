package com.eignex.klause.localsearch

import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.Assignment
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntSwapSet
import com.eignex.util.collections.cooperative.prepareIntSwapSet

internal const val INITIALIZATION_BATCH: Int = 256

internal class LocalSearchBuffers(
    val assignment: Assignment,
    val violations: LocalSearchViolations,
    val degrees: LocalSearchDegreeState,
    val intPayload: LocalSearchIntPayload,
    val doublePayload: DoubleArray,
    val tabu: TabuBook,
    val boolConfChange: BooleanArray,
    val intConfChange: BooleanArray,
    val probeTouched: Bits,
    val probeWasViolated: Bits,
) {
    companion object {
        fun preparation(
            problem: Problem,
            scoring: LocalSearchInvariantIndex,
        ): Sequence<LocalSearchBuffers?> = sequence {
            var assignment: Assignment? = null
            for (part in Assignment.preparation(problem.numBoolVars, problem.numIntVars, problem.numRealVars)) {
                if (part == null) yield(null) else assignment = part
            }
            yield(null)
            var violated: IntSwapSet? = null
            if (!scoring.clauseOnly) {
                for (part in prepareIntSwapSet(problem.numFactors, INITIALIZATION_BATCH)) {
                    if (part == null) yield(null) else violated = part
                }
            }
            val violations = LocalSearchViolations(problem.numFactors, violated)
            yield(null)
            val degrees = LocalSearchDegreeState(problem.numFactors, scoring.clauseOnly)
            yield(null)
            val intPayload = LocalSearchIntPayload(problem.numFactors, scoring.narrowClauseCounts)
            yield(null)
            val doublePayload = if (problem.numRealVars == 0) emptyDoubleArray() else DoubleArray(problem.numFactors)
            yield(null)
            var tabu: TabuBook? = null
            for (part in TabuBook.preparation(problem, sparse = scoring.clauseOnly)) {
                if (part == null) yield(null) else tabu = part
            }
            yield(null)
            val boolConfChange = BooleanArray(problem.numBoolVars)
            yield(null)
            val intConfChange = BooleanArray(problem.numIntVars)
            yield(null)
            val probeTouched = Bits(problem.numFactors)
            yield(null)
            val probeWasViolated = Bits(problem.numFactors)
            yield(null)
            for (from in 0 until problem.numBoolVars step INITIALIZATION_BATCH) {
                boolConfChange.fill(true, from, minOf(from + INITIALIZATION_BATCH, problem.numBoolVars))
                yield(null)
            }
            for (from in 0 until problem.numIntVars step INITIALIZATION_BATCH) {
                intConfChange.fill(true, from, minOf(from + INITIALIZATION_BATCH, problem.numIntVars))
                yield(null)
            }
            yield(LocalSearchBuffers(
                checkNotNull(assignment),
                violations,
                degrees,
                intPayload,
                doublePayload,
                checkNotNull(tabu),
                boolConfChange,
                intConfChange,
                probeTouched,
                probeWasViolated,
            ))
        }
    }
}
