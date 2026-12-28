package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.withNearestReals
import com.eignex.klause.solver.pipeline.integer.algebraicSample
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.util.numbers.parseBigInt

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
                    algebraicSample(
                        BooleanArray(source.numBoolVars) { assignment.boolValue(it) },
                        List(source.numIntVars) { parseBigInt(assignment.intValue(it)) },
                        algebraic.filterNotNull(),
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
