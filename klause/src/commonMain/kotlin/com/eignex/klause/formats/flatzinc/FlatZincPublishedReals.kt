package com.eignex.klause.formats.flatzinc

import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.acceptsPublished
import com.eignex.klause.solver.validation.adjacentPublishedReals
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.toLongExact

// Decimal output is consumed both as binary64 and as exact decimal text. A whole point must pass both readings:
// moving one coordinate into a bound can move a coupled row outside its slack.
internal fun FlatZincProgram.publishedReals(
    boolValue: (Int) -> Boolean,
    intValue: (Int) -> String,
    nearest: (Int) -> Double,
    control: ExecutionControl,
): DoubleArray? {
    val policy = semantics.effective.feasibilityTolerance ?: return null
    if (policy.isExact || problem.numRealVars == 0) return null
    val scope = RealToleranceScope.of(problem)
    val bools = BooleanArray(problem.numBoolVars, boolValue)
    val exactInts = List(problem.numIntVars) { parseBigInt(intValue(it)) }
    val ints = if (exactInts.all { it.fitsLong() }) LongArray(exactInts.size) { exactInts[it].toLongExact() }
    else LongArray(0)
    val original = DoubleArray(problem.numRealVars, nearest)
    fun accepted(values: DoubleArray, checking: ExecutionControl = control): Boolean =
        scope.acceptsPublished(problem, Sample(bools, ints, values, exactInts = exactInts), policy, checking)
    // An already representable point needs a complete source traversal regardless of the adjustment allowance.
    if (accepted(original, ExecutionControl.Never)) return original
    return adjacentPublishedReals(original, control) { accepted(it) } ?: publicationUnavailable()
}

private fun publicationUnavailable(): Nothing =
    throw IllegalArgumentException("FlatZinc decimal publication unavailable within the declared feasibility tolerance")
