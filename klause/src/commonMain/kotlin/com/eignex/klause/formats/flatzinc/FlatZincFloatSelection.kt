package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.RealArrayMinMax
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.table.RealElement
import com.eignex.klause.lowering.lowerRealExtremum
import com.eignex.util.numbers.BigFraction

internal fun FlatZincCompiler.emitFloatSelection(c: FznConstraint) {
    expectArity(c, 3)
    val idx = resolveIntVar(c.args[0])
    val arr = evalFloatConstArray(c.args[1])
    val xRef = resolveFloatVarOrConst(c.args[2])
    val x = when (xRef) {
        is FloatRef.Var -> xRef.bk
        is FloatRef.Const -> resolveFloatElement(c.args[2], "__float_element_${floatVars.size}")
    }

    factors.add(RealElement(idx, x.varId, arr))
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
    // Under a tolerance the extremum takes its selector form, which search and the float LP decide together; the
    // factor form leaves the attaining operand to the exact routes, which run only at zero tolerance.
    if (sourceSemantics.effective.feasibilityTolerance?.isExact == false) {
        val constants = operands.filterIsInstance<FloatRef.Const>().map { it.value }
        val constant = (if (max) constants.maxOrNull() else constants.minOrNull())
            ?.let { requireNotNull(BigFraction.ofDouble(it)) }
        val columns = operands.filterIsInstance<FloatRef.Var>().map { it.bk.varId }.toIntArray()
        val resultId = resolveFloatElement(result, "__real_extremum_${floatVars.size}").varId
        lowerRealExtremum(resultId, columns, constant, max, factors, ::newSelectorColumn)
        return
    }
    val columns = operands.map { operand ->
        when (operand) {
            is FloatRef.Var -> operand.bk.varId
            is FloatRef.Const -> {
                val name = "__real_extremum_${floatVars.size}"
                allocFloat(name, operand.value, operand.value)
                floatVars.getValue(name).varId
            }
        }
    }
    val resultId = resolveFloatElement(result, "__real_extremum_${floatVars.size}").varId
    factors.add(RealArrayMinMax(resultId, columns.toIntArray(), max))
}
