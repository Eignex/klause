package com.eignex.klause

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.bigIntOf

// A problem with one real column per bound, unbounded on a side left out. Integer columns come from
// `intDomains`, or from `intBounds` when it is given.
@InternalKlauseApi
fun realProblem(
    vararg factors: Factor,
    numBoolVars: Int = 0,
    intDomains: Array<IntDomain> = emptyArray(),
    intBounds: IntBounds? = null,
    realLower: DoubleArray = doubleArrayOf(Double.NEGATIVE_INFINITY),
    realUpper: DoubleArray = doubleArrayOf(Double.POSITIVE_INFINITY),
): Problem = if (intBounds != null) {
    Problem(
        numBoolVars = numBoolVars,
        intBounds = intBounds,
        factors = arrayOf(*factors),
        numRealVars = realLower.size,
        realLower = realLower,
        realUpper = realUpper,
    )
} else {
    Problem(
        numBoolVars = numBoolVars,
        numIntVars = intDomains.size,
        intDomains = intDomains,
        factors = arrayOf(*factors),
        numRealVars = realLower.size,
        realLower = realLower,
        realUpper = realUpper,
    )
}

// The single row `x + r op bound` over one integer column in `domain` and one real column in `[0, realUpper]`.
@InternalKlauseApi
fun intPlusRealProblem(
    op: LinearOp,
    bound: Double,
    domain: IntDomain,
    realUpper: Double,
    strict: Boolean = false,
): Problem = realProblem(
    Linear(intArrayOf(0), doubleArrayOf(1.0), intArrayOf(0), doubleArrayOf(1.0), op, bound, strict),
    intDomains = arrayOf(domain),
    realLower = doubleArrayOf(0.0),
    realUpper = doubleArrayOf(realUpper),
)

// One factor over integer columns alone, one column per domain.
@InternalKlauseApi
fun intProblem(factor: Factor, vararg domains: IntDomain): Problem = Problem(
    numBoolVars = 0,
    numIntVars = domains.size,
    intDomains = arrayOf(*domains),
    factors = arrayOf(factor),
)

// Any number of factors over integer columns, one column per domain, and optional Boolean columns.
@InternalKlauseApi
fun intProblem(domains: Array<IntDomain>, vararg factors: Factor, numBoolVars: Int = 0): Problem = Problem(
    numBoolVars = numBoolVars,
    numIntVars = domains.size,
    intDomains = domains,
    factors = arrayOf(*factors),
)

// Any number of factors over integer columns given by their model bounds, and optional Boolean columns.
@InternalKlauseApi
fun intProblem(intBounds: IntBounds, vararg factors: Factor, numBoolVars: Int = 0): Problem =
    Problem(numBoolVars = numBoolVars, intBounds = intBounds, factors = arrayOf(*factors))

// Integer columns alone, one per domain, without a factor.
@InternalKlauseApi
fun intColumns(vararg domains: IntDomain): Problem = Problem(
    numBoolVars = 0,
    numIntVars = domains.size,
    intDomains = arrayOf(*domains),
    factors = emptyArray(),
)

// Factors over Boolean columns alone.
@InternalKlauseApi
fun boolProblem(numBoolVars: Int, vararg factors: Factor): Problem = Problem(
    numBoolVars = numBoolVars,
    numIntVars = 0,
    intDomains = emptyArray(),
    factors = arrayOf(*factors),
)

// A row over real columns alone.
@InternalKlauseApi
fun realRow(vars: IntArray, coeffs: DoubleArray, op: LinearOp, bound: Double, strict: Boolean = false) =
    Linear(intArrayOf(), doubleArrayOf(), vars, coeffs, op, bound, strict)

@InternalKlauseApi
fun reifiedRealRow(
    activatorLit: Int,
    vars: IntArray,
    coeffs: DoubleArray,
    op: LinearOp,
    bound: Double,
    strict: Boolean = false,
) = Linear.reified(activatorLit, intArrayOf(), doubleArrayOf(), vars, coeffs, op, bound, strict)

// `size` integer columns unbounded on both sides.
@InternalKlauseApi
fun openBounds(size: Int = 1): IntBounds {
    val open = Bits(size).also { bits -> repeat(size, bits::set) }
    return IntBounds.fromModelBounds(LongArray(size), LongArray(size), open, open.copy())
}

// A slack of 1/1024, past the float LP's own feasibility tolerance.
@InternalKlauseApi
val dyadicSlack = SourceTolerance(SemanticRational.of(bigIntOf(1), bigIntOf(1024)))

// `factors` over real coordinates in `[lower(i), upper(i)]`, read within `dyadicSlack`.
@InternalKlauseApi
fun tolerantReals(factors: Array<Factor>, lower: DoubleArray, upper: DoubleArray) = Problem(
    0, 0, emptyArray(), factors, numRealVars = lower.size, realLower = lower, realUpper = upper,
    semantics = SourceSemantics(SourceFormat.IR, floats = FloatSemantics.Continuous,
        feasibilityTolerance = dyadicSlack).resolve(),
)

// Acceptance of `source` within its tolerance, of exact points only when `exactPointsOnly`.
@InternalKlauseApi
fun tolerantAcceptance(source: Problem, exactPointsOnly: Boolean = false): FiniteSourceAcceptance {
    val accepts = checkNotNull(capturedRealAcceptance(source, ExecutionControl.Never))
    return FiniteSourceAcceptance({ (!exactPointsOnly || it.exactReals != null) && accepts(it) }, true)
}

@InternalKlauseApi
fun sixVariableCover(): Problem {
    val n = 6
    val vars = IntArray(n) { it }
    return intProblem(
        Array(n) { IntDomain(0, 3) },
        Linear(LongArray(n) { 1L }, vars, LinearOp.GE, 11L),
        Linear(LongArray(n) { if (it % 2 == 0) 2L else 1L }, vars, LinearOp.LE, 19L),
        Linear(LongArray(n) { if (it % 3 == 0) 3L else 1L }, vars, LinearOp.LE, 20L),
    )
}

@InternalKlauseApi
fun gatedRealProblem(): Problem = realProblem(
    reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 2.0),
    numBoolVars = 1,
    realLower = doubleArrayOf(0.0),
    realUpper = doubleArrayOf(1.0),
)

// Every pair of the three Booleans holds one, and the last variable counts them. The relaxation stops at 1.5.
@InternalKlauseApi
fun triangleCover(): Problem = intProblem(
    arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3)),
    Linear(intArrayOf(1, 1, 1, -1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 0),
    Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
)

@InternalKlauseApi
fun boundedLpEngineProblem(): Problem = intProblem(
    Array(3) { IntDomain(0, 1) },
    Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
)
