package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import kotlin.test.assertEquals
import kotlin.test.assertTrue

internal val symConfig = PresolveConfig.parse("off,+symmetry").withEffort(maxRounds = 1)
internal val objSymConfig = PresolveConfig.parse("off,+objective-symmetry").withEffort(maxRounds = 1)

// Whether propagation accepts the pinned point. Booleans stay free when `bools` is null.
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

// Runs one clause elimination pass and checks that it keeps every solution and only rebuilds to solutions.
internal fun checkClauseElimination(
    pass: String,
    numBool: Int,
    clauses: List<Clause>,
    objectiveBoolVars: Set<Int>,
): Problem {
    val problem = Problem(numBool, 0, emptyArray(), clauses).bake()
    val presolved = Presolver.run(
        problem,
        PresolveConfig.parse("off,+$pass").withEffort(maxRounds = 1),
        PresolveContext(objectiveBoolCoeffs = objectiveBoolVars.associateWith { 1L }),
    )
    val reduced = presolved.problem
    var origSat = false
    var reducedSat = false
    for (mask in 0 until (1 shl numBool)) {
        val a = boolPoint(mask, numBool)
        val red = clausesHold(reduced.factors, a)
        if (clausesHold(problem.factors, a)) {
            origSat = true
            assertTrue(red, "reduced problem rejected the projection of an original solution (mask $mask)")
        }
        if (red) {
            reducedSat = true
            val recon = presolved.reconstruct(Sample(a.copyOf(), LongArray(0))).bools
            assertTrue(
                clausesHold(problem.factors, recon),
                "reconstruct produced an invalid original solution (mask $mask)",
            )
        }
    }
    assertEquals(origSat, reducedSat, "$pass changed satisfiability")
    return reduced
}

internal fun assertRebuildsSatisfyClauses(problem: Problem, presolved: SourcePresolved) {
    for (mask in 0 until (1 shl problem.numBoolVars)) {
        val lifted = boolPoint(mask, problem.numBoolVars)
        if (!clausesHold(presolved.problem.factors, lifted)) continue
        presolved.rebuild.rebuildInto(lifted)
        assertTrue(clausesHold(problem.factors, lifted), "rebuild produced ${lifted.toList()}, not a solution")
    }
}

// Runs one elimination pass and checks that the verdict survives and a reduced solution lifts to the original.
internal fun checkPassRoundTrip(
    pass: String,
    name: String,
    original: Problem,
    expectFired: Boolean,
    expectSat: Boolean,
) {
    val res = Presolver.run(original.bake(), PresolveConfig.parse("off,+$pass").withEffort(maxRounds = 1))
    assertEquals(expectFired, res.passesFired.isNotEmpty(), "$name: $pass expectation wrong")
    val originalSat = solve(original) is SolveResult.Sat
    val solved = solve(res.problem)
    assertEquals(expectSat, originalSat, "$name: original verdict unexpected")
    assertEquals(originalSat, solved is SolveResult.Sat, "$name: verdict changed by $pass")
    if (solved is SolveResult.Sat) {
        assertTrue(isFeasible(original, res.reconstruct(solved.assignment)), "$name: reconstructed sample infeasible")
    }
}

private fun solve(problem: Problem) = BacktrackSolver(problem.bake()).solve(BacktrackParams(randomSeed = 0L))
