package com.eignex.klause.solver.open

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.evaluate

/** An original-source checked assignment with exact transcendental expression coordinates. */
class TranscendentalAssignment @InternalKlauseApi constructor(
    /** Owned sample, carrying the symbolic real coordinates. */
    val sample: Sample,
) : OpenTheoryAssignment {
    override fun boolValue(id: Int): Boolean = sample.boolValue(id)
    override fun intValue(id: Int): String = sample.exactIntValue(id).toString()
    override fun realValue(id: Int): String = exactRealValue(id).toExactString()

    /** Immutable exact coordinate, including its algebraic leaves and function applications. */
    fun exactRealValue(id: Int): ExactRealValue = requireNotNull(sample.symbolicReals)[id]
}

/** Typed exact real expression metadata for a transcendental witness, including reconstructed values. */
fun OpenTheoryAssignment.symbolicRealValue(id: Int): ExactRealValue? = when (this) {
    is OpenTheoryAssignment.Sampled -> sample.symbolicReals?.get(id)
    is TranscendentalAssignment -> exactRealValue(id)
    is SourceCoordinateWitness -> (real(id) as? SourceRealCoordinate.Expression)?.value
    is OpenTheoryAssignment.Rebuilt -> base.symbolicRealValue(id)
    is NativeSessionAssignment -> base.symbolicRealValue(id)
    else -> null
}

/** Render the exact expression using its algebraic leaves and named functions. */
fun ExactRealValue.toExactString(): String = expression.exactRealText()

@InternalKlauseApi
fun ExactRealExpression.exactRealText(): String = evaluate({}) { node, operands ->
    when (node) {
        is ExactRealExpression.Algebraic -> node.value.toExactString()
        is ExactRealExpression.Root -> node.toExactString()
        ExactRealExpression.Pi -> "pi"
        is ExactRealExpression.Function ->
            "${node.function.name.lowercase()}(${operands.single()})"
        is ExactRealExpression.Sum ->
            "sum(${operands.joinToString(",")})"
        is ExactRealExpression.Product ->
            "product(${operands.joinToString(",")})"
        is ExactRealExpression.Power ->
            "power(${operands.single()},${node.exponent})"
    }
}
