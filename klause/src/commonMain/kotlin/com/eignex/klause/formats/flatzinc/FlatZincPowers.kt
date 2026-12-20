package com.eignex.klause.formats.flatzinc

import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.RealFunction

internal fun FlatZincCompiler.emitIntPower(c: FznConstraint) {
    expectArity(c, 3)
    val exponent = evalIntConstOrNull(c.args[1])
        ?: unsupportedHere("int_pow requires a fixed nonnegative Int exponent")
    if (exponent < 0 || exponent > Int.MAX_VALUE) unsupportedHere("int_pow requires a fixed nonnegative Int exponent")
    factors.add(Power(resolveIntVar(c.args[0]), exponent.toInt(), resolveIntVar(c.args[2])))
}

internal fun FlatZincCompiler.emitFloatPower(c: FznConstraint) {
    expectArity(c, 3)
    val expRef = resolveFloatVarOrConst(c.args[1])
    if (expRef is FloatRef.Const &&
        expRef.value >= 0.0 &&
        expRef.value <= Int.MAX_VALUE.toDouble() &&
        expRef.value == expRef.value.toInt().toDouble()
    ) {
        fun coordinate(expression: FznExpr): Power.Coordinate.Real {
            val ref = resolveFloatVarOrConst(expression)
            val id = when (ref) {
                is FloatRef.Const -> allocFloat("__power_const_${realLo.size}", ref.value, ref.value)
                is FloatRef.Var -> ref.bk.varId
            }
            return Power.Coordinate.Real(com.eignex.klause.ir.SourceRealId(id))
        }
        factors.add(Power(coordinate(c.args[0]), expRef.value.toInt(), coordinate(c.args[2])))
        return
    }
    if (exactFloats) {
        unsupportedHere("float_pow under exact floats requires a fixed nonnegative integer exponent")
    }
    val base = resolveFloatElement(c.args[0], "__float_pow_base_${floatVars.size}")
    val exp = resolveFloatElement(c.args[1], "__float_pow_exp_${floatVars.size}")
    val res = resolveFloatElement(c.args[2], "__float_pow_res_${floatVars.size}")
    factors.add(RealFunction(RealFunction.Kind.POW, base.varId, exp.varId, res.varId))
}
