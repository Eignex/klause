package com.eignex.klause.presolve

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.propagate
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample

internal val symConfig = PresolveConfig.parse("off,+symmetry").withEffort(maxRounds = 1)
internal val objSymConfig = PresolveConfig.parse("off,+objective-symmetry").withEffort(maxRounds = 1)

internal fun isFeasible(problem: Problem, ints: LongArray, bools: BooleanArray? = null): Boolean {
    var pins = Assumptions.None
    for (v in 0 until problem.numIntVars) pins = pins.withInt(v, ints[v])
    if (bools != null) {
        for (v in 0 until problem.numBoolVars) pins = pins.withBool(v, bools[v])
    }
    return problem.propagate(pins) !is PropagationResult.Unsat
}

internal fun isFeasible(problem: Problem, sample: Sample): Boolean = isFeasible(problem, sample.ints, sample.bools)

internal fun countFeasible(problem: Problem): Int {
    var count = 0
    forEachBoxPoint(problem.finiteIntDomains()) { ints ->
        for (mask in 0 until (1 shl problem.numBoolVars)) {
            if (isFeasible(problem, ints, boolPoint(mask, problem.numBoolVars))) count++
        }
    }
    return count
}
