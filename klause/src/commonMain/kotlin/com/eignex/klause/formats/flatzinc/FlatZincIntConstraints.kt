package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.holds
import com.eignex.klause.ir.mirrored
import com.eignex.klause.lowering.namedComparison
import com.eignex.klause.model.PbOp
import com.eignex.util.numbers.addExactOrNull

// The comparison in an `int_` or `int_lin_` constraint name, reified or not.
internal fun intComparison(name: String): Pair<LinearOp, Int>? =
    namedComparison(name.removePrefix("int_").removePrefix("lin_").removeSuffix("_reif").removeSuffix("_imp"))

private fun FlatZincCompiler.comparisonOf(c: FznConstraint): Pair<LinearOp, Int> =
    intComparison(c.name) ?: failHere("unhandled int comparison `${c.name}`")

internal fun FlatZincCompiler.emitIntCmp(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 3 else 2)
    val a = resolveIntVar(c.args[0])
    val b = resolveIntVar(c.args[1])
    val reifyLit = if (reified) resolveBoolLit(c.args[2]) else null
    val (op, bound) = comparisonOf(c)
    postLinear(longArrayOf(1L, -1L), intArrayOf(a, b), op, bound.toLong(), reifyLit)
}

// A non-null reifyLit's variable channels the relation's truth.
internal fun FlatZincCompiler.postLinear(coeffs: LongArray, vars: IntArray, op: LinearOp, bound: Long, reifyLit: Int?) {
    if (vars.isEmpty()) {
        val holds = op.holds(0L.compareTo(bound))
        if (reifyLit != null) {
            factors.add(Clause(intArrayOf(if (holds) reifyLit else Lit.negate(reifyLit))))
        } else if (!holds) {
            postFalseFactor()
        }
        return
    }
    factors.add(
        if (reifyLit != null) {
            Linear.reified(Lit.make(Lit.variable(reifyLit), true), coeffs, vars, op, bound)
        } else {
            Linear(coeffs, vars, op, bound)
        },
    )
}

internal fun FlatZincCompiler.emitIntLinear(c: FznConstraint, reified: Boolean) {
    expectArity(c, if (reified) 4 else 3)
    val coeffs = evalIntConstArrayLong(c.args[0])
    val vars = evalIntVarArray(c.args[1])
    if (coeffs.size != vars.size) {
        failHere("${c.name}: coefficient length ${coeffs.size} != variable length ${vars.size}")
    }
    val bound = evalIntConst(c.args[2])
    val (op, _) = comparisonOf(c)
    val reifyLit = if (reified) resolveBoolLit(c.args[3]) else null
    postLinear(coeffs, vars, op, bound, reifyLit)
}

internal fun FlatZincCompiler.emitBoolLinear(c: FznConstraint) {
    expectArity(c, 3)
    val coefs = evalIntConstArrayLong(c.args[0])
    val bools = evalBoolVarArray(c.args[1])
    if (coefs.size != bools.size) {
        failHere("${c.name}: coefficient length ${coefs.size} != boolean length ${bools.size}")
    }
    val op = when (c.name) {
        "bool_lin_le" -> PbOp.LE
        "bool_lin_eq" -> PbOp.EQ
        else -> failHere("unhandled bool linear ${c.name}")
    }
    val constantBound = evalIntConstOrNull(c.args[2])
    if (constantBound != null || op != PbOp.EQ) {
        val bound = constantBound ?: evalIntConst(c.args[2])
        if (bools.isEmpty()) {
            val holds = if (op == PbOp.LE) 0L <= bound else 0L == bound
            if (!holds) postFalseFactor()
            return
        }
        factors.add(PseudoBoolean(coefs, bools, op, bound))
        return
    }
    val rhsVar = resolveIntVar(c.args[2])
    val vars = IntArray(bools.size + 1) { if (it < bools.size) booleanElementView(bools[it]) else rhsVar }
    val linearCoeffs = LongArray(coefs.size + 1) { if (it < coefs.size) coefs[it] else -1L }
    factors.add(Linear(linearCoeffs, vars, LinearOp.EQ, 0L))
}

internal fun FlatZincCompiler.emitIntTimes(c: FznConstraint) {
    expectArity(c, 3)
    factors.add(
        Product(
            a = resolveIntVar(c.args[0]),
            b = resolveIntVar(c.args[1]),
            result = resolveIntVar(c.args[2]),
        ),
    )
}

private fun FlatZincCompiler.emitIntAddSub(c: FznConstraint, bCoeff: Int) {
    expectArity(c, 3)
    val a = resolveIntVar(c.args[0])
    val b = resolveIntVar(c.args[1])
    val r = resolveIntVar(c.args[2])
    factors.add(Linear(intArrayOf(1, bCoeff, -1), intArrayOf(a, b, r), LinearOp.EQ, 0))
}

internal fun FlatZincCompiler.emitIntPlus(c: FznConstraint) = emitIntAddSub(c, bCoeff = 1)

internal fun FlatZincCompiler.emitIntMinus(c: FznConstraint) = emitIntAddSub(c, bCoeff = -1)

internal fun FlatZincCompiler.emitIntAbs(c: FznConstraint) {
    expectArity(c, 2)
    val a = resolveIntVar(c.args[0])
    val r = resolveIntVar(c.args[1])
    factors.add(Abs(a, r))
}

internal fun FlatZincCompiler.emitIntMaxMin(c: FznConstraint, max: Boolean) {
    expectArity(c, 3)
    val a = resolveIntVar(c.args[0])
    val b = resolveIntVar(c.args[1])
    val r = resolveIntVar(c.args[2])
    factors.add(ArrayMinMax(r, intArrayOf(a, b), max))
}

// FlatZinc int_div truncates toward zero.
internal fun FlatZincCompiler.emitIntDiv(c: FznConstraint) {
    expectArity(c, 3)
    val a = resolveIntVar(c.args[0])
    val b = resolveIntVar(c.args[1])
    val q = resolveIntVar(c.args[2])
    emitTruncDivMod(a, b, qVar = q, remVar = null)
}

internal fun FlatZincCompiler.emitIntMod(c: FznConstraint) {
    expectArity(c, 3)
    val a = resolveIntVar(c.args[0])
    val b = resolveIntVar(c.args[1])
    val rem = resolveIntVar(c.args[2])
    emitTruncDivMod(a, b, qVar = null, remVar = rem)
}

private fun FlatZincCompiler.emitTruncDivMod(a: Int, b: Int, qVar: Int?, remVar: Int?) {
    val res = divModRelations.retain(
        a,
        b,
        intDomains[a],
        intDomains[b],
        quotient = qVar,
        remainder = remVar,
        freshInt = { d -> newInt(d.min, d.max) },
        freshBool = { newBool() },
    )
    postDivision(a, b, res)
}

internal fun FlatZincCompiler.emitArrayIntElement(c: FznConstraint, varArray: Boolean) {
    expectArity(c, 3)
    val idx = resolveIntVar(c.args[0])
    val result = resolveIntVar(c.args[2])
    val arr = if (varArray) {
        evalIntVarArray(c.args[1]).let { a -> LongArray(a.size) { a[it].toLong() } }
    } else {
        evalIntConstArrayLong(c.args[1])
    }
    if (arr.isEmpty()) {
        postFalseFactor()
        return
    }
    factors.add(Element(idx = idx, result = result, arr = arr, arrIsVars = varArray, indexOffset = 1))
}

internal fun FlatZincCompiler.emitIntCmpImp(c: FznConstraint) {
    expectArity(c, 3)
    val guard = resolveBoolLit(c.args[2])
    val aConst = evalIntConstOrNull(c.args[0])
    val bConst = evalIntConstOrNull(c.args[1])
    val (op, shift) = comparisonOf(c)
    val bound = shift.toLong()
    if (aConst != null && bConst != null) {
        val holds = op.holds(aConst.compareTo(bConst), strict = bound != 0L)
        if (!holds) factors.add(Clause(intArrayOf(Lit.negate(guard))))
        return
    }
    val constant = bConst ?: aConst
    if (constant == null) {
        val a = resolveIntVar(c.args[0])
        val b = resolveIntVar(c.args[1])
        factors.add(Linear.implied(guard, longArrayOf(1L, -1L), intArrayOf(a, b), op, bound))
        return
    }
    val constantFirst = aConst != null
    val variable = resolveIntVar(c.args[if (constantFirst) 1 else 0])
    val limit = addExactOrNull(constant, if (constantFirst) -bound else bound)
    // No Long value lies strictly past the end of the range.
    if (limit == null) {
        factors.add(Clause(intArrayOf(Lit.negate(guard))))
        return
    }
    val relation = if (constantFirst) op.mirrored() else op
    factors.add(Linear.implied(guard, longArrayOf(1L), intArrayOf(variable), relation, limit))
}

internal fun FlatZincCompiler.emitIntLinearImp(c: FznConstraint) {
    expectArity(c, 4)
    val coeffs = evalIntConstArrayLong(c.args[0])
    val vars = evalIntVarArray(c.args[1])
    if (coeffs.size != vars.size) {
        failHere("${c.name}: coefficient length ${coeffs.size} != variable length ${vars.size}")
    }
    val bound = evalIntConst(c.args[2])
    val (op, _) = comparisonOf(c)
    val guard = resolveBoolLit(c.args[3])
    if (vars.isEmpty()) {
        if (!op.holds(0L.compareTo(bound))) factors.add(Clause(intArrayOf(Lit.negate(guard))))
        return
    }
    factors.add(Linear.implied(guard, coeffs, vars, op, bound))
}

internal fun FlatZincCompiler.emitArrayMinMax(c: FznConstraint, max: Boolean) {
    expectArity(c, 2)
    val result = resolveIntVar(c.args[0])
    val xs = evalIntVarArray(c.args[1])
    factors.add(ArrayMinMax(result = result, xs = xs, max = max))
}
