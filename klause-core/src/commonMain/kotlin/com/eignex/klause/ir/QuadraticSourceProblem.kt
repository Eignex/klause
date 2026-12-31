package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.real.CircularFunction
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

/** A source with a quadratic lifting, original rows and objective, and declaration-order coordinates. */
class QuadraticSourceProblem @InternalKlauseApi constructor(
    @InternalKlauseApi
    val affine: LinearSourceProblem,
    @InternalKlauseApi
    val linearized: LinearSourceProblem,
    definitions: List<QuadraticSourceDefinition>,
    @InternalKlauseApi
    val working: LinearSourceProblem = linearized,
    functions: List<SourceNumericalFunction> = emptyList(),
    hardRows: List<LinearSourceRow> = emptyList(),
    functionResults: List<SourceFunctionResult> = emptyList(),
) : SourceSemanticsOwner {
    @InternalKlauseApi
    val definitions: List<QuadraticSourceDefinition> = definitions.toList()

    @InternalKlauseApi
    val functions: List<SourceNumericalFunction> = functions.toList()

    @InternalKlauseApi
    val hardRows: List<LinearSourceRow> = hardRows.toList()

    @InternalKlauseApi
    val functionResults: List<SourceFunctionResult> = functionResults.toList()

    @InternalKlauseApi
    val originalColumnCount: Int get() = affine.variableValues.size

    @InternalKlauseApi
    val hasAffineForm: Boolean
        get() = linearized === working && linearized.variableValues.size == originalColumnCount &&
            definitions.isEmpty() && hardRows.isEmpty() && functions.isEmpty() && functionResults.isEmpty() &&
            linearized.extensions.none { it is LinearSourceExtension.Logical }

    @InternalKlauseApi
    val hasSourceRoot = this.definitions.any {
        it is QuadraticSourceDefinition.PrincipalRoot && it.result < linearized.variableValues.size
    }

    @InternalKlauseApi
    val hasSourceAnalyticFunction = this.definitions.any {
        (it is QuadraticSourceDefinition.Exponential || it is QuadraticSourceDefinition.Logarithm ||
            it is QuadraticSourceDefinition.Circular || it is QuadraticSourceDefinition.Atan2 ||
            it is QuadraticSourceDefinition.Elementary) &&
            it.result < linearized.variableValues.size
    }

    override val semantics: EffectiveSourceSemantics get() = affine.semantics

    /** Original declarations in source order. */
    val variables: List<LinearSourceVariable> get() = affine.variables
}

@InternalKlauseApi
data class SourceFunctionResult(val result: Int, val expected: Int)

@InternalKlauseApi
sealed interface SourceNumericalFunction {
    val result: Int
    val expected: Int
}

@InternalKlauseApi
class SourcePolynomialFunction(
    val input: Int?,
    override val result: Int,
    override val expected: Int,
    coefficients: Map<BigInt, BigFraction>,
) : SourceNumericalFunction {
    val coefficients: Map<BigInt, BigFraction> = coefficients.toMap()
}

@InternalKlauseApi
class SourceEuclideanNorm(
    override val result: Int,
    override val expected: Int,
    inputs: List<Int>,
) : SourceNumericalFunction {
    val inputs: List<Int> = inputs.toList()
}

@InternalKlauseApi
class SourceRationalPower(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
    val exponent: BigFraction,
    val logarithmic: Boolean = false,
) : SourceAnalyticFunction {
    override val base: BigFraction? get() = null
}

@InternalKlauseApi
sealed interface SourceAnalyticFunction : SourceNumericalFunction {
    val input: Int
    val base: BigFraction?
}

@InternalKlauseApi
class SourceExponentialFunction(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
    override val base: BigFraction? = null,
) : SourceAnalyticFunction

@InternalKlauseApi
class SourceLogarithmFunction(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
    override val base: BigFraction? = null,
) : SourceAnalyticFunction

@InternalKlauseApi
class SourceLogisticFunction(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
) : SourceAnalyticFunction {
    override val base: BigFraction? get() = null
}

@InternalKlauseApi
class SourceCircularFunction(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
    val function: CircularFunction,
) : SourceAnalyticFunction {
    override val base: BigFraction? get() = null
}

@InternalKlauseApi
enum class SourceElementaryFunction {
    LOGISTIC,
    SINH,
    COSH,
    TANH,
    ASINH,
    ACOSH,
    ATANH,
}

@InternalKlauseApi
sealed interface QuadraticSourceDefinition {
    val result: Int

    // A definition whose value can leave the rationals.
    @InternalKlauseApi
    sealed interface Irrational : QuadraticSourceDefinition

    @InternalKlauseApi
    data class Product(val left: Int, val right: Int, override val result: Int) : QuadraticSourceDefinition

    @InternalKlauseApi
    data class PrincipalRoot(val radicand: Int, override val result: Int) : Irrational

    @InternalKlauseApi
    data class Reciprocal(val argument: Int, override val result: Int) : QuadraticSourceDefinition

    @InternalKlauseApi
    data class Exponential(val argument: Int, override val result: Int) : Irrational

    @InternalKlauseApi
    data class Logarithm(val argument: Int, override val result: Int) : Irrational

    @InternalKlauseApi
    data class Circular(val function: CircularFunction, val argument: Int, override val result: Int) : Irrational

    @InternalKlauseApi
    data class Elementary(
        val function: SourceElementaryFunction,
        val argument: Int,
        override val result: Int,
    ) : Irrational

    @InternalKlauseApi
    data class Atan2(
        val ordinate: Int,
        val abscissa: Int,
        val negativeZeroOrdinate: Int?,
        val negativeZeroAbscissa: Int?,
        override val result: Int,
    ) : Irrational

    @InternalKlauseApi
    data class Selection(
        val condition: LinearSourceExtension.Logical,
        val whenTrue: Int,
        val whenFalse: Int,
        override val result: Int,
    ) : QuadraticSourceDefinition

    @InternalKlauseApi
    class Extremum(override val result: Int, operands: List<Int>, val maximum: Boolean) : QuadraticSourceDefinition {
        val operands: List<Int> = operands.toList()

        init {
            require(operands.isNotEmpty())
        }
    }

    @InternalKlauseApi
    class Affine(override val result: Int, terms: List<LinearSourceTerm>, val constant: SemanticRational) :
        QuadraticSourceDefinition {
        val terms: List<LinearSourceTerm> = terms.toList()
    }
}
