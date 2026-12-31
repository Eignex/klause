package com.eignex.klause

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.util.collections.Bits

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
