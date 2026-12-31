package com.eignex.klause.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.realProblem

@InternalKlauseApi
fun manyRealRows(offset: Long, reals: Int): Problem {
    val coefficients = doubleArrayOf(1.0, -1.0)
    val columns = Array(reals - 1) { intArrayOf(it, it + 1) }
    val noIntegers = intArrayOf()
    val noCoefficients = longArrayOf()
    return Problem(
        numBoolVars = 0,
        numIntVars = 0,
        intDomains = emptyArray(),
        factors = Array<Factor>(1001) {
            Linear(noCoefficients, noIntegers, coefficients, columns[it % columns.size],
                LinearOp.LE, offset - it)
        },
        numRealVars = reals,
        realLower = DoubleArray(reals),
        realUpper = DoubleArray(reals) { 1.0 },
    )
}

// A vertex cover of a triangle, one 0/1 integer per vertex, beside one free column over 0.5..1.5.
@InternalKlauseApi
fun mixedCoverProblem(): Problem = realProblem(
    Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
    intDomains = Array(3) { IntDomain(0, 1) },
    realLower = doubleArrayOf(0.5),
    realUpper = doubleArrayOf(1.5),
)
