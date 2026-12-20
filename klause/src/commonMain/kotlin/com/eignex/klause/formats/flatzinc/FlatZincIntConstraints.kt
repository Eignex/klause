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
import com.eignex.klause.lowering.tseitinAnd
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

private fun FlatZincCompiler.postBooleanZeroSum(
    coeffs: LongArray,
    vars: IntArray,
    op: LinearOp,
    bound: Long,
    reifyLit: Int?,
): Boolean {
    val zeroLiterals = booleanZeroSumLiterals(coeffs, vars, op, bound) ?: return false
    if (bound < 0L) {
        if (reifyLit != null) factors.add(Clause(intArrayOf(Lit.negate(reifyLit)))) else postFalseFactor()
    } else if (reifyLit != null) {
        tseitinAnd(zeroLiterals, reifyLit)
    } else {
        for (literal in zeroLiterals) factors.add(Clause(intArrayOf(literal)))
    }
    return true
}

private fun FlatZincCompiler.booleanZeroSumLiterals(
    coeffs: LongArray,
    vars: IntArray,
    op: LinearOp,
    bound: Long,
): List<Int>? {
    if (coeffs.size != vars.size || bound > 0L || (op != LinearOp.LE && op != LinearOp.EQ) ||
        coeffs.any { it < 0L }
    ) return null
    val literals = LinkedHashSet<Int>()
    for (i in vars.indices) {
        if (coeffs[i] == 0L) continue
        val channel = booleanIntegerChannels[vars[i]] ?: return null
        literals.add(Lit.negate(channel))
    }
    return literals.toList()
}

private fun FlatZincCompiler.existingZeroSumColumns(expr: FznExpr, coeffs: LongArray): IntArray? {
    return when (expr) {
        is FznExpr.Ident -> (arrays[expr.name] as? FlatZincArray.Vars)?.varIds
            ?: if (coeffs.all { it == 0L }) IntArray(coeffs.size) else null

        is FznExpr.ArrayLit -> {
            if (expr.elements.size != coeffs.size) null else {
                val columns = IntArray(coeffs.size)
                for (i in columns.indices) {
                    if (coeffs[i] == 0L) continue
                    columns[i] = when (val element = expr.elements[i]) {
                        is FznExpr.Ident -> intVars[element.name]
                        is FznExpr.ArrayAccess -> (arrays[element.name] as? FlatZincArray.Vars)
                            ?.varIds?.getOrNull(element.index - 1)

                        else -> null
                    } ?: return null
                }
                columns
            }
        }

        else -> null
    }
}

// Decide the expansion for the whole compile, since a per-row running limit would
// make the selected encodings depend on constraint order.
internal fun FlatZincCompiler.selectBooleanZeroSumLowering() {
    var clauses = 0L
    for (constraint in model.constraints) {
        val op = when (constraint.name) {
            "int_lin_le", "int_lin_le_reif" -> LinearOp.LE
            "int_lin_eq", "int_lin_eq_reif" -> LinearOp.EQ
            else -> continue
        }
        locateConstraint(constraint)
        val reified = constraint.name.endsWith("_reif")
        expectArity(constraint, if (reified) 4 else 3)
        val bound = evalIntConst(constraint.args[2])
        if (bound > 0L) continue
        val coeffs = evalIntConstArrayLong(constraint.args[0])
        if (coeffs.any { it < 0L }) continue
        val vars = existingZeroSumColumns(constraint.args[1], coeffs) ?: continue
        val literals = booleanZeroSumLiterals(coeffs, vars, op, bound) ?: continue
        clauses += if (bound < 0L) {
            if (reified) 1L else 2L
        } else {
            literals.size + if (reified) 1L else 0L
        }
        if (clauses > booleanZeroSumClauseLimit) {
            // Select once for the whole model so row order cannot choose which integers remain channelled.
            lowerBooleanZeroSums = false
            return
        }
    }
}

internal fun FlatZincCompiler.collectBooleanIntegerChannels() {
    // FlatZinc emits channels after the rows that use them; declaration order cannot select the lowering.
    for (constraint in model.constraints) {
        if (constraint.name != "bool2int") continue
        locateConstraint(constraint)
        expectArity(constraint, 2)
        booleanIntegerChannels[resolveIntVar(constraint.args[1])] = resolveBoolLit(constraint.args[0])
    }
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
    if (lowerBooleanZeroSums && postBooleanZeroSum(coeffs, vars, op, bound, reifyLit)) return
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
    var n = 0
    val res = IntFunctionLowering.truncatedDivMod(
        a,
        b,
        intDomains[a],
        intDomains[b],
        quotient = qVar,
        remainder = remVar,
        freshInt = { d -> allocInt("__divmod_${a}_${b}_i${n++}", d.min, d.max) },
        freshBool = { allocBool("__divmod_${a}_${b}_b${n++}") },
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
