package com.eignex.klause.factor.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.acos
import kotlin.math.acosh
import kotlin.math.asin
import kotlin.math.asinh
import kotlin.math.atan
import kotlin.math.atanh
import kotlin.math.cos
import kotlin.math.cosh
import kotlin.math.exp
import kotlin.math.floor
import kotlin.math.ln
import kotlin.math.log10
import kotlin.math.log2
import kotlin.math.pow
import kotlin.math.sin
import kotlin.math.sinh
import kotlin.math.sqrt
import kotlin.math.tan
import kotlin.math.tanh

/**
 * Elementary real function relation `result = kind(arguments...)` over source real variables.
 *
 * Covers the unary elementary functions (square root, exponential, logarithms, circular,
 * inverse circular, hyperbolic, inverse hyperbolic, and logistic) and binary variable power
 * `arguments(0) ^ arguments(1)`.
 */
class RealFunction(
    /** Elementary function kind. */
    val kind: Kind,
    arguments: IntArray,
    /** Source real variable holding the function result. */
    val result: Int,
) : Factor {
    /** Supported real elementary function kinds. */
    enum class Kind(
        /** Number of real input arguments. */
        val arity: Int,
    ) {
        /** Principal square root `sqrt(x)`. */
        SQRT(1),

        /** Natural exponential `exp(x)`. */
        EXP(1),

        /** Natural logarithm `ln(x)`. */
        LN(1),

        /** Base-2 logarithm `log2(x)`. */
        LOG2(1),

        /** Base-10 logarithm `log10(x)`. */
        LOG10(1),

        /** Sine `sin(x)`. */
        SIN(1),

        /** Cosine `cos(x)`. */
        COS(1),

        /** Tangent `tan(x)`. */
        TAN(1),

        /** Arcsine `asin(x)`. */
        ASIN(1),

        /** Arccosine `acos(x)`. */
        ACOS(1),

        /** Arctangent `atan(x)`. */
        ATAN(1),

        /** Hyperbolic sine `sinh(x)`. */
        SINH(1),

        /** Hyperbolic cosine `cosh(x)`. */
        COSH(1),

        /** Hyperbolic tangent `tanh(x)`. */
        TANH(1),

        /** Inverse hyperbolic sine `asinh(x)`. */
        ASINH(1),

        /** Inverse hyperbolic cosine `acosh(x)`. */
        ACOSH(1),

        /** Inverse hyperbolic tangent `atanh(x)`. */
        ATANH(1),

        /** Standard logistic function `1 / (1 + exp(-x))`. */
        LOGISTIC(1),

        /** Binary real power `pow(x, y)`. */
        POW(2),
    }

    /** Source real argument variable indices in operator order. */
    val arguments: IntArray = arguments.copyOf()

    /** Unary real function `result = kind(argument)`. */
    constructor(kind: Kind, argument: Int, result: Int) : this(kind, intArrayOf(argument), result)

    /** Binary real function `result = kind(first, second)`. */
    constructor(kind: Kind, first: Int, second: Int, result: Int) : this(kind, intArrayOf(first, second), result)

    init {
        require(this.arguments.size == kind.arity) {
            "RealFunction.$kind requires ${kind.arity} arguments, got ${this.arguments.size}"
        }
        require(result >= 0) { "RealFunction result index must be nonnegative" }
        for (arg in this.arguments) {
            require(arg >= 0) { "RealFunction argument index must be nonnegative" }
        }
    }

    override val variables: VarList = RealVars(
        IntArray(this.arguments.size + 1) { if (it < this.arguments.size) this.arguments[it] else result }
            .distinct()
            .toIntArray(),
    )

    override fun remap(mapping: VarRemap): Factor = RealFunction(
        kind = kind,
        arguments = IntArray(arguments.size) { mapping.real(arguments[it]) },
        result = mapping.real(result),
    )

    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.REAL_FUNCTION) {
        int(kind.ordinal)
        int(arguments.size)
        for (arg in arguments) int(arg)
        int(result)
    }

    @InternalKlauseApi
    fun toNonlinearOperator(): NonlinearOperator = when (kind) {
        Kind.SQRT -> NonlinearOperator.Sqrt
        Kind.EXP -> NonlinearOperator.Exp
        Kind.LN -> NonlinearOperator.Log
        Kind.LOG2 -> NonlinearOperator.LogBase(LOG2_BASE)
        Kind.LOG10 -> NonlinearOperator.LogBase(LOG10_BASE)
        Kind.SIN -> NonlinearOperator.Sin
        Kind.COS -> NonlinearOperator.Cos
        Kind.TAN -> NonlinearOperator.Tan
        Kind.ASIN -> NonlinearOperator.Asin
        Kind.ACOS -> NonlinearOperator.Acos
        Kind.ATAN -> NonlinearOperator.Atan
        Kind.SINH -> NonlinearOperator.Sinh
        Kind.COSH -> NonlinearOperator.Cosh
        Kind.TANH -> NonlinearOperator.Tanh
        Kind.ASINH -> NonlinearOperator.Asinh
        Kind.ACOSH -> NonlinearOperator.Acosh
        Kind.ATANH -> NonlinearOperator.Atanh
        Kind.LOGISTIC -> NonlinearOperator.Logistic
        Kind.POW -> NonlinearOperator.VariablePower
    }

    private companion object {
        val LOG2_BASE = BigFraction.ofLong(2L)
        val LOG10_BASE = BigFraction.ofLong(10L)
    }
}

@InternalKlauseApi
@Suppress("CyclomaticComplexMethod")
fun evaluateRealFunction(kind: RealFunction.Kind, arg0: Double, arg1: Double = 0.0): Double {
    if (!arg0.isFinite()) return Double.NaN
    return when (kind) {
        RealFunction.Kind.SQRT -> if (arg0 >= 0.0) sqrt(arg0) else Double.NaN
        RealFunction.Kind.EXP -> exp(arg0)
        RealFunction.Kind.LN -> if (arg0 > 0.0) ln(arg0) else Double.NaN
        RealFunction.Kind.LOG2 -> if (arg0 > 0.0) log2(arg0) else Double.NaN
        RealFunction.Kind.LOG10 -> if (arg0 > 0.0) log10(arg0) else Double.NaN
        RealFunction.Kind.SIN -> sin(arg0)
        RealFunction.Kind.COS -> cos(arg0)
        RealFunction.Kind.TAN -> tan(arg0)
        RealFunction.Kind.ASIN -> if (arg0 in -1.0..1.0) asin(arg0) else Double.NaN
        RealFunction.Kind.ACOS -> if (arg0 in -1.0..1.0) acos(arg0) else Double.NaN
        RealFunction.Kind.ATAN -> atan(arg0)
        RealFunction.Kind.SINH -> sinh(arg0)
        RealFunction.Kind.COSH -> cosh(arg0)
        RealFunction.Kind.TANH -> tanh(arg0)
        RealFunction.Kind.ASINH -> asinh(arg0)
        RealFunction.Kind.ACOSH -> if (arg0 >= 1.0) acosh(arg0) else Double.NaN
        RealFunction.Kind.ATANH -> if (arg0 > -1.0 && arg0 < 1.0) atanh(arg0) else Double.NaN
        RealFunction.Kind.LOGISTIC -> {
            val decay = exp(-abs(arg0))
            (if (arg0 < 0.0) decay else 1.0) / (1.0 + decay)
        }
        RealFunction.Kind.POW -> when {
            !arg1.isFinite() || (arg0 == 0.0 && arg1 < 0.0) || (arg0 < 0.0 && arg1 != floor(arg1)) -> Double.NaN
            else -> arg0.pow(arg1)
        }
    }
}
