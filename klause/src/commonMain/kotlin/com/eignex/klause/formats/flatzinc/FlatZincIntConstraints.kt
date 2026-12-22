package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.IntFunctionLowering
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.model.PbOp

internal fun FlatZincCompiler.emitIntCmp(c: FznConstraint) {
    expectArity(c, 2)
    val a = resolveIntVar(c.args[0])
    val b = resolveIntVar(c.args[1])
    val op = when (c.name) {
        "int_le", "int_lt" -> LinearOp.LE
        "int_eq" -> LinearOp.EQ
        "int_ne" -> LinearOp.NE
        "int_ge", "int_gt" -> LinearOp.GE
        else -> failHere("unhandled int cmp ${c.name}")
    }
    val strictAdjust = when (c.name) {
        "int_lt" -> -1
        "int_gt" -> 1
        else -> 0
    }
    factors.add(Linear(intArrayOf(1, -1), intArrayOf(a, b), op, strictAdjust))
}

// A non-null reifyLit's variable channels the relation's truth.
internal fun FlatZincCompiler.postLinear(coeffs: LongArray, vars: IntArray, op: LinearOp, bound: Long, reifyLit: Int?) {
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
    val bound = evalIntConst(c.args[2])
    val op = when (c.name.removeSuffix("_reif")) {
        "int_lin_le" -> LinearOp.LE
        "int_lin_eq" -> LinearOp.EQ
        "int_lin_ne" -> LinearOp.NE
        else -> failHere("unhandled int linear ${c.name}")
    }
    val reifyLit = if (reified) resolveBoolLit(c.args[3]) else null
    postLinear(coeffs, vars, op, bound, reifyLit)
}

internal fun FlatZincCompiler.emitBoolLinear(c: FznConstraint) {
    expectArity(c, 3)
    val coefs = evalIntConstArrayLong(c.args[0])
    val bools = evalBoolVarArray(c.args[1])
    val bound = evalIntConst(c.args[2])
    val op = when (c.name) {
        "bool_lin_le" -> PbOp.LE
        "bool_lin_eq" -> PbOp.EQ
        else -> failHere("unhandled bool linear ${c.name}")
    }
    factors.add(PseudoBoolean(coefs, bools, op, bound))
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
    var i = 0
    factors.addAll(IntFunctionLowering.absFactors(a, r) { allocBool("__abs_${a}_${r}_${i++}") })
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
    val res = IntFunctionLowering.truncatedDivMod(
        a,
        b,
        intDomains[a],
        intDomains[b],
        quotient = qVar,
        remainder = remVar,
        freshInt = { d -> allocInt("__divmod_${a}_${b}_i${intDomains.size}", d.min, d.max) },
        freshBool = { allocBool("__divmod_${a}_${b}_b${builder.numBoolVars}") },
        relations = divModRelations,
    )
    factors.addAll(res.factors)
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
    factors.add(Element(idx = idx, result = result, arr = arr, arrIsVars = varArray, indexOffset = 1))
}

internal fun FlatZincCompiler.emitIntCmpReif(c: FznConstraint) {
    expectArity(c, 3)
    val a = resolveIntVar(c.args[0])
    val b = resolveIntVar(c.args[1])
    val r = Lit.variable(resolveBoolLit(c.args[2]))
    val coeffs = intArrayOf(1, -1)
    val vars = intArrayOf(a, b)
    val (op, bound) = when (c.name) {
        "int_eq_reif" -> LinearOp.EQ to 0
        "int_ne_reif" -> LinearOp.NE to 0
        "int_le_reif" -> LinearOp.LE to 0
        "int_lt_reif" -> LinearOp.LE to -1
        "int_ge_reif" -> LinearOp.GE to 0
        "int_gt_reif" -> LinearOp.GE to 1
        else -> failHere("unhandled reified int cmp `${c.name}`")
    }
    factors.add(Linear.reified(Lit.make(r, true), coeffs, vars, op, bound))
}

internal fun FlatZincCompiler.emitIntCmpImp(c: FznConstraint) {
    expectArity(c, 3)
    val guard = resolveBoolLit(c.args[2])
    val aConst = evalIntConstOrNull(c.args[0])
    val bConst = evalIntConstOrNull(c.args[1])
    if (aConst != null && bConst != null) {
        val holds = when (c.name) {
            "int_eq_imp" -> aConst == bConst
            "int_ne_imp" -> aConst != bConst
            "int_le_imp" -> aConst <= bConst
            "int_lt_imp" -> aConst < bConst
            "int_ge_imp" -> aConst >= bConst
            "int_gt_imp" -> aConst > bConst
            else -> failHere("unhandled half-reified int cmp `${c.name}`")
        }
        if (!holds) factors.add(Clause(intArrayOf(Lit.negate(guard))))
        return
    }
    if (bConst != null) {
        val a = resolveIntVar(c.args[0])
        val (op, bound) = when (c.name) {
            "int_eq_imp" -> LinearOp.EQ to bConst
            "int_ne_imp" -> LinearOp.NE to bConst
            "int_le_imp" -> LinearOp.LE to bConst
            "int_lt_imp" -> if (bConst == Long.MIN_VALUE) {
                factors.add(Clause(intArrayOf(Lit.negate(guard))))
                return
            } else LinearOp.LE to (bConst - 1L)
            "int_ge_imp" -> LinearOp.GE to bConst
            "int_gt_imp" -> if (bConst == Long.MAX_VALUE) {
                factors.add(Clause(intArrayOf(Lit.negate(guard))))
                return
            } else LinearOp.GE to (bConst + 1L)
            else -> failHere("unhandled half-reified int cmp `${c.name}`")
        }
        factors.add(Linear.implied(guard, longArrayOf(1L), intArrayOf(a), op, bound))
        return
    }
    if (aConst != null) {
        val b = resolveIntVar(c.args[1])
        val (op, bound) = when (c.name) {
            "int_eq_imp" -> LinearOp.EQ to aConst
            "int_ne_imp" -> LinearOp.NE to aConst
            "int_le_imp" -> LinearOp.GE to aConst
            "int_lt_imp" -> if (aConst == Long.MAX_VALUE) {
                factors.add(Clause(intArrayOf(Lit.negate(guard))))
                return
            } else LinearOp.GE to (aConst + 1L)
            "int_ge_imp" -> LinearOp.LE to aConst
            "int_gt_imp" -> if (aConst == Long.MIN_VALUE) {
                factors.add(Clause(intArrayOf(Lit.negate(guard))))
                return
            } else LinearOp.LE to (aConst - 1L)
            else -> failHere("unhandled half-reified int cmp `${c.name}`")
        }
        factors.add(Linear.implied(guard, longArrayOf(1L), intArrayOf(b), op, bound))
        return
    }
    val a = resolveIntVar(c.args[0])
    val b = resolveIntVar(c.args[1])
    val (op, bound) = when (c.name) {
        "int_eq_imp" -> LinearOp.EQ to 0L
        "int_ne_imp" -> LinearOp.NE to 0L
        "int_le_imp" -> LinearOp.LE to 0L
        "int_lt_imp" -> LinearOp.LE to -1L
        "int_ge_imp" -> LinearOp.GE to 0L
        "int_gt_imp" -> LinearOp.GE to 1L
        else -> failHere("unhandled half-reified int cmp `${c.name}`")
    }
    factors.add(Linear.implied(guard, longArrayOf(1L, -1L), intArrayOf(a, b), op, bound))
}

internal fun FlatZincCompiler.emitIntLinearImp(c: FznConstraint) {
    expectArity(c, 4)
    val coeffs = evalIntConstArrayLong(c.args[0])
    val vars = evalIntVarArray(c.args[1])
    val bound = evalIntConst(c.args[2])
    val op = when (c.name) {
        "int_lin_le_imp" -> LinearOp.LE
        "int_lin_eq_imp" -> LinearOp.EQ
        "int_lin_ne_imp" -> LinearOp.NE
        else -> failHere("unhandled half-reified int linear `${c.name}`")
    }
    factors.add(Linear.implied(resolveBoolLit(c.args[3]), coeffs, vars, op, bound))
}

internal fun FlatZincCompiler.emitArrayMinMax(c: FznConstraint, max: Boolean) {
    expectArity(c, 2)
    val result = resolveIntVar(c.args[0])
    val xs = evalIntVarArray(c.args[1])
    factors.add(ArrayMinMax(result = result, xs = xs, max = max))
}
