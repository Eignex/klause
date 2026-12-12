package com.eignex.klause.ir

/** A quadratic source with original rows, objective and declaration-order coordinates. */
class QuadraticSourceProblem internal constructor(
    internal val affine: LinearSourceProblem,
    internal val linearized: LinearSourceProblem,
    products: List<QuadraticSourceProduct>,
) : SourceSemanticsOwner {
    internal val products: List<QuadraticSourceProduct> = products.toList()
    internal val originalColumnCount: Int get() = affine.variableValues.size

    override val semantics: EffectiveSourceSemantics get() = affine.semantics

    /** Original declarations in source order. */
    val variables: List<LinearSourceVariable> get() = affine.variables
}

internal data class QuadraticSourceProduct(val left: Int, val right: Int, val result: Int)
