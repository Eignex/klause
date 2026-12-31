package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo

// Shared by schema compilation and textual front-ends.
@InternalKlauseApi
interface CnfLowering {
    val factors: MutableList<Factor>

    fun newBool(): Int

    // Initialise to -1.
    var trueLitCache: Int
}

@InternalKlauseApi
fun MutableList<Factor>.postContradiction(marker: Int) {
    require(marker in 0..Lit.MAX_VARIABLE) {
        "contradiction marker $marker exceeds supported literal range"
    }
    add(Clause(intArrayOf(Lit.make(marker, true))))
    add(Clause(intArrayOf(Lit.make(marker, false))))
}

@InternalKlauseApi
fun CnfLowering.trueLit(): Int {
    if (trueLitCache < 0) {
        trueLitCache = Lit.make(newBool(), true)
        factors.add(Clause(intArrayOf(trueLitCache)))
    }
    return trueLitCache
}

internal fun CnfLowering.constantLit(value: Boolean): Int = if (value) trueLit() else Lit.negate(trueLit())

// G. S. Tseitin, "On the complexity of derivation in propositional calculus", 1968; reprinted in
// Automation of Reasoning 2, Springer 1983. https://doi.org/10.1007/978-3-642-81955-1_28
@InternalKlauseApi
fun CnfLowering.tseitinAnd(lits: List<Int>): Int = tseitinAnd(lits, Lit.make(newBool(), true))

@InternalKlauseApi
fun CnfLowering.tseitinAnd(lits: List<Int>, target: Int): Int {
    appendConjunction(lits, target) { factors.add(it) }
    return target
}

@InternalKlauseApi
inline fun appendConjunction(lits: List<Int>, target: Int, append: (Clause) -> Unit) {
    for (lit in lits) append(Clause(intArrayOf(Lit.negate(target), lit)))
    append(Clause(IntArray(lits.size + 1) { i -> if (i == lits.size) target else Lit.negate(lits[i]) }))
}

@InternalKlauseApi
fun CnfLowering.tseitinOr(lits: List<Int>): Int = tseitinOr(lits, Lit.make(newBool(), true))

@InternalKlauseApi
fun CnfLowering.tseitinOr(lits: List<Int>, target: Int): Int {
    factors.add(Clause(IntArray(lits.size + 1) { i -> if (i == lits.size) Lit.negate(target) else lits[i] }))
    for (l in lits) factors.add(Clause(intArrayOf(Lit.negate(l), target)))
    return target
}

@InternalKlauseApi
fun CnfLowering.postEquivalence(x: Int, y: Int) {
    factors.add(Clause(intArrayOf(Lit.negate(x), y)))
    factors.add(Clause(intArrayOf(x, Lit.negate(y))))
}

@InternalKlauseApi
fun CnfLowering.tseitinIff(x: Int, y: Int): Int {
    val a = Lit.make(newBool(), true)
    factors.add(Clause(intArrayOf(Lit.negate(a), Lit.negate(x), y)))
    factors.add(Clause(intArrayOf(Lit.negate(a), x, Lit.negate(y))))
    factors.add(Clause(intArrayOf(a, x, y)))
    factors.add(Clause(intArrayOf(a, Lit.negate(x), Lit.negate(y))))
    return a
}

// A relation whose terms all cancel reifies to the constant literal without a factor.
@InternalKlauseApi
fun CnfLowering.reifyLinear(coeffs: IntArray, vars: IntArray, op: LinearOp, bound: Int): Int =
    reifyLinear(vars, { constRelationHolds(op, bound) }) { Linear.reified(it, coeffs, vars, op, bound) }

@InternalKlauseApi
fun CnfLowering.reifyLinear(coeffs: LongArray, vars: IntArray, op: LinearOp, bound: Long): Int =
    reifyLinear(vars, { constRelationHolds(op, bound) }) { Linear.reified(it, coeffs, vars, op, bound) }

@InternalKlauseApi
fun CnfLowering.reifyLinear(row: LinRelation): Int = when (row) {
    is LinRelation.LongRel -> reifyLinear(row.coeffs, row.vars, row.op, row.bound)
    is LinRelation.WideRel -> reifyLinear(row.vars, { constRelationHolds(row.op, row.bound) }) {
        Linear.reified(it, row.vars, row.coeffs, row.op, row.bound)
    }
}

private inline fun CnfLowering.reifyLinear(vars: IntArray, constantHolds: () -> Boolean, row: (Int) -> Factor): Int {
    if (vars.isEmpty()) return constantLit(constantHolds())
    val lit = Lit.make(newBool(), true)
    factors.add(row(lit))
    return lit
}

// The caller allocates `intVar` with domain `{0, 1}`.
@InternalKlauseApi
fun channelBoolTo01(factors: MutableList<Factor>, auxBoolVar: Int, intVar: Int, whenTrue: Boolean = true) {
    factors.add(
        Linear.reified(
            activatorLit = Lit.make(auxBoolVar, true),
            coeffs = intArrayOf(1),
            vars = intArrayOf(intVar),
            op = LinearOp.EQ,
            bound = if (whenTrue) 1 else 0,
        ),
    )
}

// The row over `a - b` that a textual front-end spells `a le b`, `a lt b` and so on.
@InternalKlauseApi
fun namedComparison(name: String): Pair<LinearOp, Int>? = when (name) {
    "le" -> LinearOp.LE to 0
    "lt" -> LinearOp.LE to -1
    "ge" -> LinearOp.GE to 0
    "gt" -> LinearOp.GE to 1
    "eq" -> LinearOp.EQ to 0
    "ne" -> LinearOp.NE to 0
    else -> null
}

@InternalKlauseApi
fun constRelationHolds(op: LinearOp, bound: Int): Boolean = op.holds(0L, bound.toLong())

@InternalKlauseApi
fun constRelationHolds(op: LinearOp, bound: Long): Boolean = op.holds(0L, bound)

@InternalKlauseApi
fun constRelationHolds(op: LinearOp, bound: BigInt): Boolean = op.holds(BIG_ZERO.compareTo(bound))
