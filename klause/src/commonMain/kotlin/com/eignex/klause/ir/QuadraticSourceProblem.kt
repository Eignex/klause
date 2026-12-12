package com.eignex.klause.ir

import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt

/** A source with a quadratic lifting, original rows and objective, and declaration-order coordinates. */
class QuadraticSourceProblem internal constructor(
    internal val affine: LinearSourceProblem,
    internal val linearized: LinearSourceProblem,
    definitions: List<QuadraticSourceDefinition>,
    internal val working: LinearSourceProblem = linearized,
    functions: List<SourcePolynomialFunction> = emptyList(),
) : SourceSemanticsOwner {
    internal val definitions: List<QuadraticSourceDefinition> = definitions.toList()
    internal val functions: List<SourcePolynomialFunction> = functions.toList()
    internal val originalColumnCount: Int get() = affine.variableValues.size

    override val semantics: EffectiveSourceSemantics get() = affine.semantics

    /** Original declarations in source order. */
    val variables: List<LinearSourceVariable> get() = affine.variables
}

internal class SourcePolynomialFunction(val input: Int?, val result: Int, coefficients: Map<BigInt, BigFraction>) {
    val coefficients: Map<BigInt, BigFraction> = coefficients.toMap()
}

internal sealed interface QuadraticSourceDefinition {
    val result: Int

    data class Product(val left: Int, val right: Int, override val result: Int) : QuadraticSourceDefinition

    class Affine(override val result: Int, terms: List<LinearSourceTerm>, val constant: SemanticRational) :
        QuadraticSourceDefinition {
        val terms: List<LinearSourceTerm> = terms.toList()
    }
}
