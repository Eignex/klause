package com.eignex.klause.arithmetic.nonlinear

import com.eignex.util.numbers.BigFraction

/**
 * Elementary nonlinear operator `y = f(x_0, ..., x_{arity - 1})` in the shared spatial function table.
 *
 * Every operator supplies three uniform table entries in [NonlinearFunctionTable]: forward interval
 * evaluation, backward bound propagation, and linear under-/over-estimators in both numerical
 * (outward binary64) and exact (certified [BigFraction] enclosure) modes.
 */
internal sealed interface NonlinearOperator {
    val arity: Int

    sealed interface Unary : NonlinearOperator {
        override val arity: Int get() = 1
    }

    sealed interface Binary : NonlinearOperator {
        override val arity: Int get() = 2
    }

    data object Square : Unary
    data object Product : Binary
    data object Reciprocal : Unary
    data object Quotient : Binary
    data class IntPower(val exponent: Int) : Unary
    data object Sqrt : Unary
    data class RationalPower(val exponent: BigFraction) : Unary

    data class SignedPower(val exponent: BigFraction) : Unary {
        init {
            require(exponent.signum() > 0) { "SignedPower requires a positive exponent, got $exponent" }
        }
    }

    data object VariablePower : Binary
    data object Exp : Unary

    data class ExpBase(val base: BigFraction) : Unary {
        init {
            require(base.signum() > 0) { "ExpBase requires a positive base, got $base" }
        }
    }

    data object Log : Unary

    data class LogBase(val base: BigFraction) : Unary {
        init {
            require(base.signum() > 0 && base != BigFraction.ONE) {
                "LogBase requires a positive base different from 1, got $base"
            }
        }
    }

    data object Logistic : Unary
    data object Sin : Unary
    data object Cos : Unary
    data object Tan : Unary
    data object Asin : Unary
    data object Acos : Unary
    data object Atan : Unary

    data class Atan2(
        val negativeZeroOrdinate: Boolean? = null,
        val negativeZeroAbscissa: Boolean? = null,
        val ordinateIncludesZero: Boolean = true,
        val abscissaIncludesZero: Boolean = true,
    ) : Binary

    data object Sinh : Unary
    data object Cosh : Unary
    data object Tanh : Unary
    data object Asinh : Unary
    data object Acosh : Unary
    data object Atanh : Unary

    data class EuclideanNorm(override val arity: Int) : NonlinearOperator {
        init {
            require(arity >= 1)
        }
    }

    data object Abs : Unary

    data class Minimum(override val arity: Int) : NonlinearOperator {
        init {
            require(arity >= 1)
        }
    }

    data class Maximum(override val arity: Int) : NonlinearOperator {
        init {
            require(arity >= 1)
        }
    }
}

internal fun com.eignex.klause.ir.SourceElementaryFunction.toNonlinearOperator(): NonlinearOperator = when (this) {
    com.eignex.klause.ir.SourceElementaryFunction.LOGISTIC -> NonlinearOperator.Logistic
    com.eignex.klause.ir.SourceElementaryFunction.SINH -> NonlinearOperator.Sinh
    com.eignex.klause.ir.SourceElementaryFunction.COSH -> NonlinearOperator.Cosh
    com.eignex.klause.ir.SourceElementaryFunction.TANH -> NonlinearOperator.Tanh
    com.eignex.klause.ir.SourceElementaryFunction.ASINH -> NonlinearOperator.Asinh
    com.eignex.klause.ir.SourceElementaryFunction.ACOSH -> NonlinearOperator.Acosh
    com.eignex.klause.ir.SourceElementaryFunction.ATANH -> NonlinearOperator.Atanh
}

internal fun com.eignex.klause.ir.TranscendentalFunction.toNonlinearOperator(): NonlinearOperator = when (this) {
    com.eignex.klause.ir.TranscendentalFunction.EXP -> NonlinearOperator.Exp
    com.eignex.klause.ir.TranscendentalFunction.LOG -> NonlinearOperator.Log
    com.eignex.klause.ir.TranscendentalFunction.SIN -> NonlinearOperator.Sin
    com.eignex.klause.ir.TranscendentalFunction.COS -> NonlinearOperator.Cos
    com.eignex.klause.ir.TranscendentalFunction.ATAN -> NonlinearOperator.Atan
    com.eignex.klause.ir.TranscendentalFunction.ASIN -> NonlinearOperator.Asin
    com.eignex.klause.ir.TranscendentalFunction.ACOS -> NonlinearOperator.Acos
    com.eignex.klause.ir.TranscendentalFunction.LOGISTIC -> NonlinearOperator.Logistic
}

internal fun com.eignex.klause.util.CircularFunction.toNonlinearOperator(): NonlinearOperator =
    when (this) {
        com.eignex.klause.util.CircularFunction.SIN -> NonlinearOperator.Sin
        com.eignex.klause.util.CircularFunction.COS -> NonlinearOperator.Cos
        com.eignex.klause.util.CircularFunction.TAN -> NonlinearOperator.Tan
        com.eignex.klause.util.CircularFunction.ASIN -> NonlinearOperator.Asin
        com.eignex.klause.util.CircularFunction.ACOS -> NonlinearOperator.Acos
        com.eignex.klause.util.CircularFunction.ATAN -> NonlinearOperator.Atan
    }

internal fun NonlinearOperator.isTranscendental(): Boolean = when (this) {
    NonlinearOperator.Exp,
    is NonlinearOperator.ExpBase,
    NonlinearOperator.Log,
    is NonlinearOperator.LogBase,
    NonlinearOperator.Logistic,
    NonlinearOperator.Sin,
    NonlinearOperator.Cos,
    NonlinearOperator.Tan,
    NonlinearOperator.Asin,
    NonlinearOperator.Acos,
    NonlinearOperator.Atan,
    is NonlinearOperator.Atan2,
    NonlinearOperator.Sinh,
    NonlinearOperator.Cosh,
    NonlinearOperator.Tanh,
    NonlinearOperator.Asinh,
    NonlinearOperator.Acosh,
    NonlinearOperator.Atanh,
    NonlinearOperator.VariablePower,
    -> true
    else -> false
}
