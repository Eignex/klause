package com.eignex.klause.localsearch

import com.eignex.klause.solver.Assignment
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.collections.IntSwapSet
import com.eignex.util.collections.cooperative.prepareIntSwapSet

internal const val INITIALIZATION_BATCH: Int = 256

internal class LocalSearchBuffers(
    val assignment: Assignment,
    val violated: IntSwapSet,
    val factorDegree: IntArray?,
    val intPayload: IntArray?,
    val longPayload: LongArray?,
    val refPayload: Array<Any?>?,
    val doublePayload: DoubleArray,
    val tabu: TabuBook,
    val boolConfChange: BooleanArray?,
    val intConfChange: BooleanArray,
) {
    companion object {
        fun preparation(projection: LocalSearchProblem): Sequence<LocalSearchBuffers?> = sequence {
            val problem = projection.problem
            val clauses = projection.clauseScoring
            var assignment: Assignment? = null
            for (part in Assignment.preparation(problem.numBoolVars, problem.numIntVars, problem.numRealVars)) {
                if (part == null) yield(null) else assignment = part
            }
            yield(null)
            var violated = if (clauses != null) IntSwapSet.compact(problem.numFactors) else null
            if (violated == null) {
                val initial = if (problem.numIntVars == 0 && problem.numRealVars == 0) 0 else problem.numFactors
                val violationSteps = prepareIntSwapSet(
                    problem.numFactors, INITIALIZATION_BATCH, initialElements = initial,
                )
                for (part in violationSteps) {
                    if (part == null) yield(null) else violated = part
                }
            }
            yield(null)
            val factorDegree = if (clauses == null) IntArray(problem.numFactors) else null
            yield(null)
            // A dense count column costs less than a hash table once long clauses are common.
            val intPayload = if (clauses == null || clauses.indexedCount > problem.numFactors / 8) {
                IntArray(problem.numFactors)
            } else null
            yield(null)
            val longPayload = if (clauses == null) LongArray(problem.numFactors) else null
            yield(null)
            val refPayload = if (clauses == null) arrayOfNulls<Any>(problem.numFactors) else null
            yield(null)
            val doublePayload = if (problem.numRealVars == 0) emptyDoubleArray() else DoubleArray(problem.numFactors)
            yield(null)
            var tabu: TabuBook? = null
            for (part in TabuBook.preparation(problem, compact = clauses != null)) {
                if (part == null) yield(null) else tabu = part
            }
            yield(null)
            val boolConfChange = if (clauses == null) BooleanArray(problem.numBoolVars) else null
            yield(null)
            val intConfChange = BooleanArray(problem.numIntVars)
            yield(null)
            if (boolConfChange != null) {
                for (from in boolConfChange.indices step INITIALIZATION_BATCH) {
                    boolConfChange.fill(true, from, minOf(from + INITIALIZATION_BATCH, boolConfChange.size))
                    yield(null)
                }
            }
            for (from in intConfChange.indices step INITIALIZATION_BATCH) {
                intConfChange.fill(true, from, minOf(from + INITIALIZATION_BATCH, intConfChange.size))
                yield(null)
            }
            yield(LocalSearchBuffers(
                checkNotNull(assignment), checkNotNull(violated), factorDegree, intPayload, longPayload, refPayload,
                doublePayload, checkNotNull(tabu), boolConfChange, intConfChange,
            ))
        }
    }
}
