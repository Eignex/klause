package com.eignex.klause.presolve

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.propagation.propagate
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import kotlin.test.assertEquals
import kotlin.test.assertTrue

internal val symConfig = PresolveConfig.parse("off,+symmetry").withEffort(maxRounds = 1)
internal val objSymConfig = PresolveConfig.parse("off,+objective-symmetry").withEffort(maxRounds = 1)

internal fun pos(v: Int) = Lit.make(v, true)

internal fun neg(v: Int) = Lit.make(v, false)

internal fun clause(vararg lits: Int) = Clause(lits)

// A row over (column, coefficient) pairs.
internal fun row(vararg terms: Pair<Int, Long>, op: LinearOp, bound: Long) = Linear(
    LongArray(terms.size) { terms[it].second },
    IntArray(terms.size) { terms[it].first },
    op,
    bound,
)

// A source whose feasibility slack is one part in `absolute`, one part in `relative`, or both; none when both are null.
internal fun tolerantSemantics(format: SourceFormat, absolute: Long? = null, relative: Long? = null) = SourceSemantics(
    format,
    feasibilityTolerance = SourceTolerance(absolute = onePartIn(absolute), relative = onePartIn(relative)),
).resolve()

private fun onePartIn(parts: Long?): SemanticRational =
    if (parts == null) SemanticRational.ZERO else SemanticRational.of(BIG_ONE, bigIntOf(parts))

// Factors over Boolean columns and one integer column that starts at zero and is open above.
internal fun openColumnProblem(numBoolVars: Int, vararg factors: Factor) = intProblem(
    IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), null, Bits(1).also { it.set(0) }),
    *factors,
    numBoolVars = numBoolVars,
)

internal fun boolPoint(mask: Int, size: Int) = BooleanArray(size) { (mask shr it) and 1 == 1 }

internal fun unitLiterals(problem: Problem): List<Int> =
    problem.factors.filterIsInstance<Clause>().filter { it.literals.size == 1 }.map { it.literals[0] }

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

// Visits every integer point between the domain bounds, holes included. The array is reused between visits.
internal fun forEachBoxPoint(domains: Array<IntDomain>, body: (LongArray) -> Unit) {
    val point = LongArray(domains.size) { domains[it].min }
    while (true) {
        body(point)
        var i = 0
        while (i < domains.size) {
            if (point[i] < domains[i].max) {
                point[i]++
                break
            }
            point[i] = domains[i].min
            i++
        }
        if (i == domains.size) return
    }
}

internal fun countFeasible(problem: Problem): Int {
    var count = 0
    forEachBoxPoint(problem.finiteIntDomains()) { ints ->
        for (mask in 0 until (1 shl problem.numBoolVars)) {
            if (isFeasible(problem, ints, boolPoint(mask, problem.numBoolVars))) count++
        }
    }
    return count
}

internal fun clausesHold(factors: Array<Factor>, bools: BooleanArray): Boolean =
    factors.filterIsInstance<Clause>().all { c -> c.literals.any { Lit.evaluate(it, bools[Lit.variable(it)]) } }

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
