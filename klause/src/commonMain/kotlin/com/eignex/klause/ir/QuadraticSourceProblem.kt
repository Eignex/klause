package com.eignex.klause.ir

import com.eignex.klause.arithmetic.transcendental.CircularFunction
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

/** A source with a quadratic lifting, original rows and objective, and declaration-order coordinates. */
class QuadraticSourceProblem internal constructor(
    internal val affine: LinearSourceProblem,
    internal val linearized: LinearSourceProblem,
    definitions: List<QuadraticSourceDefinition>,
    internal val working: LinearSourceProblem = linearized,
    functions: List<SourceNumericalFunction> = emptyList(),
    hardRows: List<LinearSourceRow> = emptyList(),
    functionResults: List<SourceFunctionResult> = emptyList(),
) : SourceSemanticsOwner {
    internal val definitions: List<QuadraticSourceDefinition> = definitions.toList()
    internal val functions: List<SourceNumericalFunction> = functions.toList()
    internal val hardRows: List<LinearSourceRow> = hardRows.toList()
    internal val functionResults: List<SourceFunctionResult> = functionResults.toList()
    internal val originalColumnCount: Int get() = affine.variableValues.size
    internal val hasAffineForm: Boolean
        get() = linearized === working && linearized.variableValues.size == originalColumnCount &&
            definitions.isEmpty() && hardRows.isEmpty() && functions.isEmpty() && functionResults.isEmpty() &&
            linearized.extensions.none { it is LinearSourceExtension.Logical }
    internal val hasSourceRoot = this.definitions.any {
        it is QuadraticSourceDefinition.PrincipalRoot && it.result < linearized.variableValues.size
    }
    internal val hasSourceAnalyticFunction = this.definitions.any {
        (it is QuadraticSourceDefinition.Exponential || it is QuadraticSourceDefinition.Logarithm ||
            it is QuadraticSourceDefinition.Circular || it is QuadraticSourceDefinition.Atan2 ||
            it is QuadraticSourceDefinition.Elementary) &&
            it.result < linearized.variableValues.size
    }

    override val semantics: EffectiveSourceSemantics get() = affine.semantics

    /** Original declarations in source order. */
    val variables: List<LinearSourceVariable> get() = affine.variables
}

internal data class SourceFunctionResult(val result: Int, val expected: Int)

internal sealed interface SourceNumericalFunction {
    val result: Int
    val expected: Int
}

internal class SourcePolynomialFunction(
    val input: Int?,
    override val result: Int,
    override val expected: Int,
    coefficients: Map<BigInt, BigFraction>,
) : SourceNumericalFunction {
    val coefficients: Map<BigInt, BigFraction> = coefficients.toMap()
}

internal class SourceEuclideanNorm(
    override val result: Int,
    override val expected: Int,
    inputs: List<Int>,
) : SourceNumericalFunction {
    val inputs: List<Int> = inputs.toList()
}

internal class SourceRationalPower(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
    val exponent: BigFraction,
    val logarithmic: Boolean = false,
) : SourceAnalyticFunction {
    override val base: BigFraction? get() = null
}

internal sealed interface SourceAnalyticFunction : SourceNumericalFunction {
    val input: Int
    val base: BigFraction?
}

internal class SourceExponentialFunction(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
    override val base: BigFraction? = null,
) : SourceAnalyticFunction

internal class SourceLogarithmFunction(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
    override val base: BigFraction? = null,
) : SourceAnalyticFunction

internal class SourceLogisticFunction(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
) : SourceAnalyticFunction {
    override val base: BigFraction? get() = null
}

internal class SourceCircularFunction(
    override val input: Int,
    override val result: Int,
    override val expected: Int,
    val function: CircularFunction,
) : SourceAnalyticFunction {
    override val base: BigFraction? get() = null
}

internal enum class SourceElementaryFunction {
    LOGISTIC,
    SINH,
    COSH,
    TANH,
    ASINH,
    ACOSH,
    ATANH,
}

internal sealed interface QuadraticSourceDefinition {
    val result: Int

    data class Product(val left: Int, val right: Int, override val result: Int) : QuadraticSourceDefinition

    data class PrincipalRoot(val radicand: Int, override val result: Int) : QuadraticSourceDefinition

    data class Reciprocal(val argument: Int, override val result: Int) : QuadraticSourceDefinition

    data class Exponential(val argument: Int, override val result: Int) : QuadraticSourceDefinition

    data class Logarithm(val argument: Int, override val result: Int) : QuadraticSourceDefinition

    data class Circular(val function: CircularFunction, val argument: Int, override val result: Int) :
        QuadraticSourceDefinition

    data class Elementary(
        val function: SourceElementaryFunction,
        val argument: Int,
        override val result: Int,
    ) : QuadraticSourceDefinition

    data class Atan2(
        val ordinate: Int,
        val abscissa: Int,
        val negativeZeroOrdinate: Int?,
        val negativeZeroAbscissa: Int?,
        override val result: Int,
    ) : QuadraticSourceDefinition

    data class Selection(
        val condition: LinearSourceExtension.Logical,
        val whenTrue: Int,
        val whenFalse: Int,
        override val result: Int,
    ) : QuadraticSourceDefinition

    class Extremum(override val result: Int, operands: List<Int>, val maximum: Boolean) : QuadraticSourceDefinition {
        val operands: List<Int> = operands.toList()

        init {
            require(operands.isNotEmpty())
        }
    }

    class Affine(override val result: Int, terms: List<LinearSourceTerm>, val constant: SemanticRational) :
        QuadraticSourceDefinition {
        val terms: List<LinearSourceTerm> = terms.toList()
    }
}
