package com.eignex.klause.presolve

import com.eignex.klause.InternalKlauseApi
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
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf

@InternalKlauseApi
fun pos(v: Int) = Lit.make(v, true)

@InternalKlauseApi
fun neg(v: Int) = Lit.make(v, false)

@InternalKlauseApi
fun clause(vararg lits: Int) = Clause(lits)

// A row over (column, coefficient) pairs.
@InternalKlauseApi
fun row(vararg terms: Pair<Int, Long>, op: LinearOp, bound: Long) = Linear(
    LongArray(terms.size) { terms[it].second },
    IntArray(terms.size) { terms[it].first },
    op,
    bound,
)

// A source whose feasibility slack is one part in `absolute`, one part in `relative`, or both; none when both are null.
@InternalKlauseApi
fun tolerantSemantics(format: SourceFormat, absolute: Long? = null, relative: Long? = null) = SourceSemantics(
    format,
    feasibilityTolerance = SourceTolerance(absolute = onePartIn(absolute), relative = onePartIn(relative)),
).resolve()

private fun onePartIn(parts: Long?): SemanticRational =
    if (parts == null) SemanticRational.ZERO else SemanticRational.of(BIG_ONE, bigIntOf(parts))

// Factors over Boolean columns and one integer column that starts at zero and is open above.
@InternalKlauseApi
fun openColumnProblem(numBoolVars: Int, vararg factors: Factor) = intProblem(
    IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(0), null, Bits(1).also { it.set(0) }),
    *factors,
    numBoolVars = numBoolVars,
)

@InternalKlauseApi
fun boolPoint(mask: Int, size: Int) = BooleanArray(size) { (mask shr it) and 1 == 1 }

@InternalKlauseApi
fun unitLiterals(problem: Problem): List<Int> =
    problem.factors.filterIsInstance<Clause>().filter { it.literals.size == 1 }.map { it.literals[0] }

// Visits every integer point between the domain bounds, holes included. The array is reused between visits.
@InternalKlauseApi
fun forEachBoxPoint(domains: Array<IntDomain>, body: (LongArray) -> Unit) {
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

@InternalKlauseApi
fun clausesHold(factors: Array<Factor>, bools: BooleanArray): Boolean =
    factors.filterIsInstance<Clause>().all { c -> c.literals.any { Lit.evaluate(it, bools[Lit.variable(it)]) } }
