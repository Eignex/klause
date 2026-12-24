package com.eignex.klause.solver

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.TranscendentalAssignment
import com.eignex.klause.solver.pipeline.algebraicRealValue
import com.eignex.klause.solver.pipeline.toSample
import com.eignex.klause.solver.pipeline.withNearestReals
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.toLongExact

/**
 * Solve a native source and retain its typed exact witness in the ordinary [Sample] result surface. An algebraic
 * coordinate's approximate value is its nearest binary64 value when a bounded narrowing of its isolating interval
 * settles it, and that interval's rounded midpoint otherwise.
 */
fun SourceStrategy.solveSample(
    params: BacktrackParams = BacktrackParams(),
): SolveResult = when (val result = solve(params)) {
    is OpenTheoryResult.Sat -> {
        val assignment = result.assignment
        val sample = when (assignment) {
            is OpenTheoryAssignment.Sampled -> assignment.sample

            is OpenTheoryAssignment.Difference -> assignment.sample

            is TranscendentalAssignment -> assignment.sample

            else -> {
                val algebraic = List(source.numRealVars) { assignment.algebraicRealValue(it) }
                if (algebraic.isNotEmpty() && algebraic.all { it != null }) {
                    val integers = List(source.numIntVars) { parseBigInt(assignment.intValue(it)) }
                    val reals = algebraic.filterNotNull()
                    Sample(
                        BooleanArray(source.numBoolVars) { assignment.boolValue(it) },
                        if (integers.all { it.fitsLong() }) {
                            LongArray(integers.size) { integers[it].toLongExact() }
                        } else {
                            longArrayOf()
                        },
                        DoubleArray(reals.size) { reals[it].guideDouble },
                        exactInts = integers,
                        algebraicReals = reals,
                    )
                } else {
                    assignment.toSample(source)
                }
            }
        }
        SolveResult.Sat(sample.withNearestReals(), result.stats, semantics = result.semantics)
    }

    is OpenTheoryResult.Unsat -> SolveResult.Unsat(stats = result.stats, semantics = result.semantics)

    is OpenTheoryResult.Unknown -> SolveResult.Unknown(result.reason, result.stats, semantics = result.semantics)
}
