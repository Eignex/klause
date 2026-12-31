package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lowering.addClause
import com.eignex.klause.lowering.channelBoolTo01
import com.eignex.klause.lowering.postEquivalence
import com.eignex.klause.lowering.tseitinAnd
import com.eignex.klause.lowering.tseitinOr

internal fun FlatZincCompiler.postKnownResult(holds: Boolean, reifier: Int?) {
    if (reifier != null) {
        addClause(if (holds) reifier else Lit.negate(reifier))
    } else if (!holds) {
        postFalseFactor()
    }
}

internal fun FlatZincCompiler.postLiteralResult(literal: Int, reifier: Int?) {
    if (reifier == null) addClause(literal) else postEquivalence(reifier, literal)
}

internal fun FlatZincCompiler.emitBoolClause(c: FznConstraint) {
    expectArity(c, 2)
    val pos = evalBoolVarArray(c.args[0])
    val neg = evalBoolVarArray(c.args[1])
    val lits = pos + IntArray(neg.size) { Lit.negate(neg[it]) }
    if (lits.isEmpty()) postFalseFactor() else factors.add(Clause(lits))
}

internal fun FlatZincCompiler.emitBoolXor(c: FznConstraint) {
    val array = c.name == "array_bool_xor"
    expectArity(c, if (array) 1 else 3)
    val lits = if (array) evalBoolVarArray(c.args[0]) else IntArray(3) { resolveBoolLit(c.args[it]) }
    if (lits.isEmpty()) postFalseFactor() else factors.add(Xor(lits, targetParity = if (array) 1 else 0))
}

internal fun FlatZincCompiler.emitBoolReduction(c: FznConstraint, and: Boolean) {
    val array = c.name.startsWith("array_")
    expectArity(c, if (array) 2 else 3)
    val lits = if (array) {
        evalBoolVarArray(c.args[0]).toList()
    } else {
        listOf(resolveBoolLit(c.args[0]), resolveBoolLit(c.args[1]))
    }
    val r = resolveBoolLit(c.args.last())
    if (and) tseitinAnd(lits, r) else tseitinOr(lits, r)
}

internal fun FlatZincCompiler.emitBoolCmp(c: FznConstraint, op: BoolCmpOp) {
    val target = reificationTarget(c, 2)
    val a = resolveBoolLit(c.args[0])
    val b = resolveBoolLit(c.args[1])
    val r = target?.let(::resolveBoolLit)
    when (op) {
        BoolCmpOp.EQ -> if (r == null) postEquivalence(a, b) else factors.add(Xor(intArrayOf(a, b, Lit.negate(r)), 0))
        BoolCmpOp.NE -> postEquivalence(a, Lit.negate(b))

        BoolCmpOp.LE -> if (r == null) {
            addClause(Lit.negate(a), b)
        } else {
            addClause(Lit.negate(r), Lit.negate(a), b)
            addClause(r, a)
            addClause(r, Lit.negate(b))
        }

        BoolCmpOp.LT -> if (r == null) {
            addClause(Lit.negate(a))
            addClause(b)
        } else {
            addClause(Lit.negate(r), Lit.negate(a))
            addClause(Lit.negate(r), b)
            addClause(a, Lit.negate(b), r)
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

internal fun FlatZincCompiler.channelBoolsToInts(lits: IntArray): IntArray =
    IntArray(lits.size) { booleanElementView(lits[it]) }
