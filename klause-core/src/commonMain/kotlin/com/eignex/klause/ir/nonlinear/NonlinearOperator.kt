package com.eignex.klause.ir.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.real.CircularFunction
import com.eignex.util.numbers.BigFraction

// Elementary nonlinear operator `y = f(x_0, ..., x_{arity - 1})` shared by factors, lowering, validation, and
// spatial branch-and-bound. Interval evaluation and linear estimators live in `arithmetic.nonlinear`.
@InternalKlauseApi
sealed interface NonlinearOperator {
    val arity: Int

    @InternalKlauseApi
    sealed interface Unary : NonlinearOperator {
        override val arity: Int get() = 1
    }

    @InternalKlauseApi
    sealed interface Binary : NonlinearOperator {
        override val arity: Int get() = 2
    }

    @InternalKlauseApi
    data object Square : Unary

    @InternalKlauseApi
    data object Product : Binary

    @InternalKlauseApi
    data object Reciprocal : Unary

    @InternalKlauseApi
    data object Quotient : Binary

    @InternalKlauseApi
    data class IntPower(val exponent: Int) : Unary

    @InternalKlauseApi
    data object Sqrt : Unary

    @InternalKlauseApi
    data class RationalPower(val exponent: BigFraction) : Unary

    @InternalKlauseApi
    data class SignedPower(val exponent: BigFraction) : Unary {
        init {
            require(exponent.signum() > 0) { "SignedPower requires a positive exponent, got $exponent" }
        }
    }

    @InternalKlauseApi
    data object VariablePower : Binary

    @InternalKlauseApi
    data object Exp : Unary

    @InternalKlauseApi
    data class ExpBase(val base: BigFraction) : Unary {
        init {
            require(base.signum() > 0) { "ExpBase requires a positive base, got $base" }
        }
    }

    @InternalKlauseApi
    data object Log : Unary

    @InternalKlauseApi
    data class LogBase(val base: BigFraction) : Unary {
        init {
            require(base.signum() > 0 && base != BigFraction.ONE) {
                "LogBase requires a positive base different from 1, got $base"
            }
        }
    }

    @InternalKlauseApi
    data object Logistic : Unary

    @InternalKlauseApi
    data object Sin : Unary

    @InternalKlauseApi
    data object Cos : Unary

    @InternalKlauseApi
    data object Tan : Unary

    @InternalKlauseApi
    data object Asin : Unary

    @InternalKlauseApi
    data object Acos : Unary

    @InternalKlauseApi
    data object Atan : Unary

    @InternalKlauseApi
    data class Atan2(
        val negativeZeroOrdinate: Boolean? = null,
        val negativeZeroAbscissa: Boolean? = null,
        val ordinateIncludesZero: Boolean = true,
        val abscissaIncludesZero: Boolean = true,
    ) : Binary

    @InternalKlauseApi
    data object Sinh : Unary

    @InternalKlauseApi
    data object Cosh : Unary

    @InternalKlauseApi
    data object Tanh : Unary

    @InternalKlauseApi
    data object Asinh : Unary

    @InternalKlauseApi
    data object Acosh : Unary

    @InternalKlauseApi
    data object Atanh : Unary

    @InternalKlauseApi
    data class EuclideanNorm(override val arity: Int) : NonlinearOperator {
        init {
            require(arity >= 1)
        }
    }

    @InternalKlauseApi
    data object Abs : Unary

    @InternalKlauseApi
    data class Minimum(override val arity: Int) : NonlinearOperator {
        init {
            require(arity >= 1)
        }
    }

    @InternalKlauseApi
    data class Maximum(override val arity: Int) : NonlinearOperator {
        init {
            require(arity >= 1)
        }
    }
}

@InternalKlauseApi
fun SourceElementaryFunction.toNonlinearOperator(): NonlinearOperator = when (this) {
    SourceElementaryFunction.LOGISTIC -> NonlinearOperator.Logistic
    SourceElementaryFunction.SINH -> NonlinearOperator.Sinh
    SourceElementaryFunction.COSH -> NonlinearOperator.Cosh
    SourceElementaryFunction.TANH -> NonlinearOperator.Tanh
    SourceElementaryFunction.ASINH -> NonlinearOperator.Asinh
    SourceElementaryFunction.ACOSH -> NonlinearOperator.Acosh
    SourceElementaryFunction.ATANH -> NonlinearOperator.Atanh
}

@InternalKlauseApi
fun ExactRealFunction.toNonlinearOperator(): NonlinearOperator = when (this) {
    ExactRealFunction.EXP -> NonlinearOperator.Exp
    ExactRealFunction.LOG -> NonlinearOperator.Log
    ExactRealFunction.SIN -> NonlinearOperator.Sin
    ExactRealFunction.COS -> NonlinearOperator.Cos
    ExactRealFunction.ATAN -> NonlinearOperator.Atan
    ExactRealFunction.ASIN -> NonlinearOperator.Asin
    ExactRealFunction.ACOS -> NonlinearOperator.Acos
    ExactRealFunction.LOGISTIC -> NonlinearOperator.Logistic
}

@InternalKlauseApi
fun CircularFunction.toNonlinearOperator(): NonlinearOperator = when (this) {
    CircularFunction.SIN -> NonlinearOperator.Sin
    CircularFunction.COS -> NonlinearOperator.Cos
    CircularFunction.TAN -> NonlinearOperator.Tan
    CircularFunction.ASIN -> NonlinearOperator.Asin
    CircularFunction.ACOS -> NonlinearOperator.Acos
    CircularFunction.ATAN -> NonlinearOperator.Atan
}

@InternalKlauseApi
fun NonlinearOperator.isTranscendental(): Boolean = when (this) {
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
