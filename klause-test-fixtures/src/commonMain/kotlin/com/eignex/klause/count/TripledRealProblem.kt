package com.eignex.klause.count

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem

// Boolean 0 holds and forces `3·r0 = x0` over `r0 in [0, realUpper]`.
@InternalKlauseApi
fun tripledRealProblem(domain: IntDomain, numBoolVars: Int = 1, realUpper: Double = 0.5): Problem {
    fun row(op: LinearOp) = Linear.reified(
        Lit.make(0, true), intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(3.0), op, 0.0,
    )
    return Problem(
        numBoolVars = numBoolVars,
        numIntVars = 1,
        intDomains = arrayOf(domain),
        factors = arrayOf(Clause(intArrayOf(Lit.make(0, true))), row(LinearOp.LE), row(LinearOp.GE)),
        numRealVars = 1,
        realLower = doubleArrayOf(0.0),
        realUpper = doubleArrayOf(realUpper),
    )
}
