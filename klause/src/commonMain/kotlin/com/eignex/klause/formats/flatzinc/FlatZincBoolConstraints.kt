package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.factor.global.Increasing
import com.eignex.klause.factor.global.LexLess
import com.eignex.klause.factor.table.Element
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.channelBoolTo01
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.lowering.tseitinOr

internal fun FlatZincCompiler.emitBoolClause(c: FznConstraint) {
    expectArity(c, 2)
    val pos = evalBoolVarArray(c.args[0])
    val neg = evalBoolVarArrayNegated(c.args[1])
    val lits = pos + neg
    if (lits.isEmpty()) {
        postFalseFactor()
        return
    }
    factors.add(Clause(lits))
}

internal fun FlatZincCompiler.evalBoolVarArrayNegated(e: FznExpr): IntArray {
    val pos = evalBoolVarArray(e)
    return IntArray(pos.size) { Lit.negate(pos[it]) }
}

internal fun FlatZincCompiler.emitBoolEq(c: FznConstraint, negate: Boolean) {
    expectArity(c, 2)
    val a = resolveBoolLit(c.args[0])
    val b = if (negate) Lit.negate(resolveBoolLit(c.args[1])) else resolveBoolLit(c.args[1])
    factors.add(Clause(intArrayOf(Lit.negate(a), b)))
    factors.add(Clause(intArrayOf(a, Lit.negate(b))))
}

internal fun FlatZincCompiler.emitBoolXor(c: FznConstraint) {
    expectArity(c, 3)
    val lits = intArrayOf(resolveBoolLit(c.args[0]), resolveBoolLit(c.args[1]), resolveBoolLit(c.args[2]))
    factors.add(Xor(lits, targetParity = 0))
}

// Shared lowering for `array_bool_or` and `array_bool_and`: reify the reduction onto `r`.
private fun FlatZincCompiler.emitArrayBoolReduction(c: FznConstraint, isOr: Boolean) {
    expectArity(c, 2)
    val lits = evalBoolVarArray(c.args[0]).toList()
    val r = resolveBoolLit(c.args[1])
    if (isOr) tseitinOr(lits, r) else tseitinAnd(lits, r)
}

internal fun FlatZincCompiler.emitArrayBoolOr(c: FznConstraint) = emitArrayBoolReduction(c, isOr = true)

internal fun FlatZincCompiler.emitArrayBoolAnd(c: FznConstraint) = emitArrayBoolReduction(c, isOr = false)

internal fun FlatZincCompiler.emitBoolAndOr(c: FznConstraint, and: Boolean) {
    expectArity(c, 3)
    val a = resolveBoolLit(c.args[0])
    val b = resolveBoolLit(c.args[1])
    val r = resolveBoolLit(c.args[2])
    if (and) tseitinAnd(listOf(a, b), r) else tseitinOr(listOf(a, b), r)
}

internal fun FlatZincCompiler.emitArrayBoolXor(c: FznConstraint) {
    expectArity(c, 1)
    val lits = evalBoolVarArray(c.args[0])
    if (lits.isEmpty()) {
        postFalseFactor()
        return
    }
    factors.add(Xor(lits, targetParity = 1))
}

internal fun FlatZincCompiler.emitBoolCmp(c: FznConstraint, lt: Boolean, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val a = resolveBoolLit(c.args[0])
    val b = resolveBoolLit(c.args[1])
    if (lt) {
        factors.add(Clause(intArrayOf(Lit.negate(a))))
        factors.add(Clause(intArrayOf(b)))
    } else {
        factors.add(Clause(intArrayOf(Lit.negate(a), b)))
    }
}

internal fun FlatZincCompiler.emitBoolCmpReif(c: FznConstraint, op: BoolCmpOp) {
    expectArity(c, 3)
    val a = resolveBoolLit(c.args[0])
    val b = resolveBoolLit(c.args[1])
    val r = resolveBoolLit(c.args[2])
    when (op) {
        BoolCmpOp.EQ -> {
            factors.add(Xor(intArrayOf(a, b, Lit.negate(r)), targetParity = 0))
        }

        BoolCmpOp.LE -> {
            factors.add(Clause(intArrayOf(Lit.negate(r), Lit.negate(a), b)))
            factors.add(Clause(intArrayOf(r, a)))
            factors.add(Clause(intArrayOf(r, Lit.negate(b))))
        }

        BoolCmpOp.LT -> {
            factors.add(Clause(intArrayOf(Lit.negate(r), Lit.negate(a))))
            factors.add(Clause(intArrayOf(Lit.negate(r), b)))
            factors.add(Clause(intArrayOf(a, Lit.negate(b), r)))
        }
    }
}

internal fun FlatZincCompiler.emitBool2Int(c: FznConstraint) {
    expectArity(c, 2)
    val b = resolveBoolLit(c.args[0])
    val x = resolveIntVar(c.args[1])
    factors.add(Linear(intArrayOf(1), intArrayOf(x), LinearOp.GE, 0))
    factors.add(Linear(intArrayOf(1), intArrayOf(x), LinearOp.LE, 1))
    channelBoolTo01(factors, Lit.variable(b), x, whenTrue = Lit.isPositive(b))
}

internal fun FlatZincCompiler.emitArrayBoolElement(c: FznConstraint, varArray: Boolean) {
    expectArity(c, 3)
    val idx = resolveIntVar(c.args[0])
    val resultLit = resolveBoolLit(c.args[2])
    val resultInt = booleanElementView(resultLit)
    if (varArray) {
        val arrLits = evalBoolVarArray(c.args[1])
        val arr = LongArray(arrLits.size) { booleanElementView(arrLits[it]).toLong() }
        factors.add(Element(idx = idx, result = resultInt, arr = arr, arrIsVars = true, indexOffset = 1))
    } else {
        val arrConst = evalBoolConstArray(c.args[1])
        val arr = LongArray(arrConst.size) { if (arrConst[it]) 1L else 0L }
        factors.add(Element(idx = idx, result = resultInt, arr = arr, arrIsVars = false, indexOffset = 1))
    }
}

internal fun FlatZincCompiler.channelBoolsToInts(lits: IntArray): IntArray = IntArray(lits.size) { i ->
    val ch = newInt(0L, 1L)
    channelBoolTo01(factors, Lit.variable(lits[i]), ch, whenTrue = Lit.isPositive(lits[i]))
    ch
}

internal fun FlatZincCompiler.emitMonotoneBool(c: FznConstraint, op: MonotoneOp) {
    expectArity(c, 1)
    val lits = evalBoolVarArray(c.args[0])
    if (lits.size < 2) return
    val ints = channelBoolsToInts(lits)
    emitMonotoneChain(ints, op)
}

private fun FlatZincCompiler.emitMonotoneChain(xs: IntArray, op: MonotoneOp) {
    // One native ascending factor; a descending chain `a ≥ b ≥ c` is the reverse `c ≤ b ≤ a`.
    val chain = if (op.ascending) xs else xs.reversedArray()
    factors.add(Increasing(chain, strict = op.strict))
}

internal fun FlatZincCompiler.emitLexLessBool(c: FznConstraint, strict: Boolean) {
    expectArity(c, 2)
    val xLits = evalBoolVarArray(c.args[0])
    val yLits = evalBoolVarArray(c.args[1])
    val xs = channelBoolsToInts(xLits)
    val ys = channelBoolsToInts(yLits)
    factors.add(LexLess(xs, ys, strict))
}

internal fun FlatZincCompiler.emitTableBool(c: FznConstraint) {
    expectArity(c, 2)
    val xLits = evalBoolVarArray(c.args[0])
    val tuplesBool = evalBoolConstArray(c.args[1])
    if (xLits.isEmpty()) {
        if (tuplesBool.isNotEmpty()) failHere("table_bool: tuple table must be empty when variable array is empty")
        unsupportedHere("table_bool: empty variable array cannot distinguish empty from nonempty row sets")
    }
    if (tuplesBool.isEmpty()) {
        postFalseFactor()
        return
    }
    if (tuplesBool.size % xLits.size != 0) {
        failHere("table_bool: tuples length ${tuplesBool.size} is not a multiple of arity ${xLits.size}")
    }
    val xs = channelBoolsToInts(xLits)
    val tuples = LongArray(tuplesBool.size) { if (tuplesBool[it]) 1L else 0L }
    factors.add(Table(xs, tuples))
}

internal fun FlatZincCompiler.emitMonotone(c: FznConstraint, op: MonotoneOp) {
    expectArity(c, 1)
    val xs = evalIntVarArray(c.args[0])
    if (xs.size < 2) return
    emitMonotoneChain(xs, op)
}
