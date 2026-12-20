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

    data object Square : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Product : NonlinearOperator {
        override val arity: Int get() = 2
    }

    data object Reciprocal : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Quotient : NonlinearOperator {
        override val arity: Int get() = 2
    }

    data class IntPower(val exponent: Int) : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Sqrt : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data class RationalPower(val exponent: BigFraction) : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data class SignedPower(val exponent: BigFraction) : NonlinearOperator {
        init {
            require(exponent.signum() > 0) { "SignedPower requires a positive exponent, got $exponent" }
        }
        override val arity: Int get() = 1
    }

    data object VariablePower : NonlinearOperator {
        override val arity: Int get() = 2
    }

    data object Exp : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data class ExpBase(val base: BigFraction) : NonlinearOperator {
        init {
            require(base.signum() > 0) { "ExpBase requires a positive base, got $base" }
        }
        override val arity: Int get() = 1
    }

    data object Log : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data class LogBase(val base: BigFraction) : NonlinearOperator {
        init {
            require(base.signum() > 0 && base != BigFraction.ONE) {
                "LogBase requires a positive base different from 1, got $base"
            }
        }
        override val arity: Int get() = 1
    }

    data object Logistic : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Sin : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Cos : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Tan : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Asin : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Acos : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Atan : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data class Atan2(
        val negativeZeroOrdinate: Boolean? = null,
        val negativeZeroAbscissa: Boolean? = null,
        val ordinateIncludesZero: Boolean = true,
        val abscissaIncludesZero: Boolean = true,
    ) : NonlinearOperator {
        override val arity: Int get() = 2
    }

    data object Sinh : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Cosh : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Tanh : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Asinh : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Acosh : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data object Atanh : NonlinearOperator {
        override val arity: Int get() = 1
    }

    data class EuclideanNorm(override val arity: Int) : NonlinearOperator {
        init {
            require(arity >= 1)
        }
    }

    data object Abs : NonlinearOperator {
        override val arity: Int get() = 1
    }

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

internal fun com.eignex.klause.arithmetic.transcendental.CircularFunction.toNonlinearOperator(): NonlinearOperator =
    when (this) {
        com.eignex.klause.arithmetic.transcendental.CircularFunction.SIN -> NonlinearOperator.Sin
        com.eignex.klause.arithmetic.transcendental.CircularFunction.COS -> NonlinearOperator.Cos
        com.eignex.klause.arithmetic.transcendental.CircularFunction.TAN -> NonlinearOperator.Tan
        com.eignex.klause.arithmetic.transcendental.CircularFunction.ASIN -> NonlinearOperator.Asin
        com.eignex.klause.arithmetic.transcendental.CircularFunction.ACOS -> NonlinearOperator.Acos
        com.eignex.klause.arithmetic.transcendental.CircularFunction.ATAN -> NonlinearOperator.Atan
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
