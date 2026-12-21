package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.LinearOp

internal fun FlatZincCompiler.emitFloatSelection(c: FznConstraint) {
    expectArity(c, 3)
    val idx = resolveIntVar(c.args[0])
    val arr = evalFloatConstArray(c.args[1])
    val xRef = resolveFloatVarOrConst(c.args[2])
    val x = when (xRef) {
        is FloatRef.Var -> xRef.bk
        is FloatRef.Const -> resolveFloatElement(c.args[2], "__float_element_${floatVars.size}")
    }

    factors.add(Element.real(idx, x.varId, arr))
    val domain = intDomains[idx]
    if (x.varId in finiteFloatChoices && domain.min == domain.max &&
        domain.min in 1L..arr.size.toLong()
    ) {
        factors.add(Clause(intArrayOf(exactFloatValueLiteral(x.varId, arr[(domain.min - 1).toInt()]))))
    }
}

internal fun FlatZincCompiler.emitRealMinMax(c: FznConstraint, max: Boolean) =
    postRealExtremum(c.args.take(2).map(::resolveFloatVarOrConst), c.args[2], max)

internal fun FlatZincCompiler.emitRealArrayMinMax(c: FznConstraint, max: Boolean) {
    expectArity(c, 2)
    val operands = when (val array = c.args[1]) {
        is FznExpr.ArrayLit -> array.elements.map(::resolveFloatVarOrConst)
        else -> evalFloatVarArray(array).map(FloatRef::Var)
    }
    if (operands.isEmpty()) failHere("float array extremum over an empty array")
    postRealExtremum(operands, c.args[0], max)
}

private fun FlatZincCompiler.postRealExtremum(operands: List<FloatRef>, result: FznExpr, max: Boolean) {
    val constants = operands.filterIsInstance<FloatRef.Const>().map { it.value }
    val constant = if (max) constants.maxOrNull() else constants.minOrNull()
    val columns = operands.filterIsInstance<FloatRef.Var>().map { it.bk.varId }.toIntArray()
    val resultId = resolveFloatElement(result, "__real_extremum_${floatVars.size}").varId
    if (columns.isEmpty()) {
        postExactFloatLinear(doubleArrayOf(1.0), intArrayOf(resultId), LinearOp.EQ, checkNotNull(constant))
    } else {
        factors.add(ArrayMinMax.real(resultId, columns, max, constant))
    }
}
