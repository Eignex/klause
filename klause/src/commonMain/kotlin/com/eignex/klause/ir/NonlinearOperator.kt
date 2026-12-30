package com.eignex.klause.ir

import com.eignex.klause.util.CircularFunction
import com.eignex.util.numbers.BigFraction

// Elementary nonlinear operator `y = f(x_0, ..., x_{arity - 1})` shared by factors, lowering, validation, and
// spatial branch-and-bound. Interval evaluation and linear estimators live in `arithmetic.nonlinear`.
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

internal fun SourceElementaryFunction.toNonlinearOperator(): NonlinearOperator = when (this) {
    SourceElementaryFunction.LOGISTIC -> NonlinearOperator.Logistic
    SourceElementaryFunction.SINH -> NonlinearOperator.Sinh
    SourceElementaryFunction.COSH -> NonlinearOperator.Cosh
    SourceElementaryFunction.TANH -> NonlinearOperator.Tanh
    SourceElementaryFunction.ASINH -> NonlinearOperator.Asinh
    SourceElementaryFunction.ACOSH -> NonlinearOperator.Acosh
    SourceElementaryFunction.ATANH -> NonlinearOperator.Atanh
}

internal fun TranscendentalFunction.toNonlinearOperator(): NonlinearOperator = when (this) {
    TranscendentalFunction.EXP -> NonlinearOperator.Exp
    TranscendentalFunction.LOG -> NonlinearOperator.Log
    TranscendentalFunction.SIN -> NonlinearOperator.Sin
    TranscendentalFunction.COS -> NonlinearOperator.Cos
    TranscendentalFunction.ATAN -> NonlinearOperator.Atan
    TranscendentalFunction.ASIN -> NonlinearOperator.Asin
    TranscendentalFunction.ACOS -> NonlinearOperator.Acos
    TranscendentalFunction.LOGISTIC -> NonlinearOperator.Logistic
}

internal fun CircularFunction.toNonlinearOperator(): NonlinearOperator = when (this) {
    CircularFunction.SIN -> NonlinearOperator.Sin
    CircularFunction.COS -> NonlinearOperator.Cos
    CircularFunction.TAN -> NonlinearOperator.Tan
    CircularFunction.ASIN -> NonlinearOperator.Asin
    CircularFunction.ACOS -> NonlinearOperator.Acos
    CircularFunction.ATAN -> NonlinearOperator.Atan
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
