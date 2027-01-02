package com.eignex.klause.formats.smtlib

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.exactRational
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.symbolicRealValue
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.evaluate
import com.eignex.klause.util.real.forEachStored
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.div
import com.eignex.util.numbers.lcm
import com.eignex.util.numbers.times
import kotlin.coroutines.cancellation.CancellationException

private fun ExecutionControl.smtValueCheckpoint() {
    charge(1)
    if (this()) throw CancellationException("SMT exact value rendering interrupted")
}

private fun smtSignedInteger(value: String): String = if (value.startsWith('-')) "(- ${value.drop(1)})" else value

/** Render an exact decimal or rational real coordinate as an SMT term. */
fun smtRealTerm(value: String): String {
    val negative = value.startsWith('-')
    val magnitude = if (negative) value.drop(1) else value
    val parts = magnitude.split('/')
    require(parts.size in 1..2 && parts.all { it.isNotEmpty() && it.all { c -> c.isDigit() || c == '.' } }) {
        "invalid exact real value: $value"
    }
    val realParts = parts.map { if ('.' in it) it else "$it.0" }
    val term = if (realParts.size == 1) realParts[0] else "(/ ${realParts[0]} ${realParts[1]})"
    return if (negative) "(- $term)" else term
}

/** Render the value of an objective as an exact integer or fraction, or as an SMT root term when it is irrational. */
fun smtObjectiveText(value: AlgebraicReal): String =
    (value.rational ?: recognizedRational(value, ExecutionControl.Never))?.toString()
        ?: smtRootTerm(value.definingCoefficients, value.rootIndex)

// A certified algebraic real in exact SMT syntax, as a rational term when the root is recognized as one.
internal fun smtAlgebraicTerm(value: AlgebraicReal, cancellation: ExecutionControl = ExecutionControl.Never): String =
    (value.rational ?: recognizedRational(value, cancellation))?.let { smtRealTerm(it.toString()) }
        ?: smtRootTerm(value.definingCoefficients, value.rootIndex, cancellation)

private fun recognizedRational(value: AlgebraicReal, cancellation: ExecutionControl): BigFraction? = try {
    AlgebraicArithmetic(PolynomialArithmetic(cancellation)).exactRational(value)
} catch (_: PolynomialResourceLimit) {
    null
} catch (_: PolynomialInterrupted) {
    null
}

/** Render a real root of a polynomial whose coefficients are in ascending exponent order. */
fun smtRootTerm(
    coefficients: List<BigFraction>,
    rootIndex: Int,
    cancellation: ExecutionControl = ExecutionControl.Never,
): String {
    require(rootIndex > 0)
    var denominator = BIG_ONE
    coefficients.forEachStored { _, coefficient ->
        cancellation.smtValueCheckpoint()
        denominator = denominator.lcm(coefficient.den)
    }
    val terms = buildList {
        coefficients.forEachStored { exponent, coefficient ->
            cancellation.smtValueCheckpoint()
            if (!coefficient.isZero) {
                val integer = coefficient.num * (denominator / coefficient.den)
                val number = smtSignedInteger(integer.toString())
                add(when (exponent) {
                    0 -> number
                    1 -> "(* $number x)"
                    else -> "(* $number (^ x $exponent))"
                })
            }
        }
    }
    require(terms.isNotEmpty())
    val polynomial = if (terms.size == 1) terms.single() else "(+ ${terms.joinToString(" ")})"
    return "(root-obj $polynomial $rootIndex)"
}

/** Render an exact expression without replacing symbolic authority with a decimal approximation. */
fun smtSymbolicTerm(value: ExactRealValue, cancellation: ExecutionControl = ExecutionControl.Never): String =
    value.expression.evaluate({ cancellation.smtValueCheckpoint() }) { node, operands ->
        when (node) {
            is ExactRealExpression.Algebraic -> smtAlgebraicTerm(node.value, cancellation)
            is ExactRealExpression.Root -> smtRootTerm(node.definingCoefficients, node.rootIndex, cancellation)
            ExactRealExpression.Pi -> "((_ klause-real pi))"
            is ExactRealExpression.Function -> {
                val arg = operands.single()
                "((_ klause-real ${node.function.name.lowercase()}) $arg)"
            }
            is ExactRealExpression.Sum ->
                "(+ ${operands.joinToString(" ")})"
            is ExactRealExpression.Product ->
                "(* ${operands.joinToString(" ")})"
            is ExactRealExpression.Power ->
                "(^ ${operands.single()} ${node.exponent})"
        }
    }

/** Render one certified source real from any supported sample representation. */
fun Sample.smtRealValue(id: Int, cancellation: ExecutionControl = ExecutionControl.Never): String {
    cancellation.smtValueCheckpoint()
    return symbolicReals?.get(id)?.let { smtSymbolicTerm(it, cancellation) }
        ?: algebraicReals?.get(id)?.let { smtAlgebraicTerm(it, cancellation) }
        ?: smtRealTerm(requireNotNull(exactReals) { "SMT model has no certified real values" }[id].toString())
}

/** Render one source real through its rational, algebraic or symbolic authority. */
fun OpenTheoryAssignment.smtRealValue(id: Int, cancellation: ExecutionControl = ExecutionControl.Never): String {
    cancellation.smtValueCheckpoint()
    return when (this) {
        is OpenTheoryAssignment.Sampled -> sample.smtRealValue(id, cancellation)
        is OpenTheoryAssignment.Rebuilt -> base.smtRealValue(id, cancellation)
        else -> symbolicRealValue(id)?.let { smtSymbolicTerm(it, cancellation) }
            ?: algebraicRealValue(id)?.let { smtAlgebraicTerm(it, cancellation) } ?: smtRealTerm(realValue(id))
    }
}

internal fun Sample.smtExactRealValue(id: Int, cancellation: ExecutionControl): ExactRealValue? {
    cancellation.smtValueCheckpoint()
    symbolicReals?.get(id)?.let { return it }
    algebraicReals?.get(id)?.let { return ExactRealValue(ExactRealExpression.Algebraic(it)) }
    return exactReals?.get(id)?.let { smtExactArithmetic(cancellation).rational(it) }
}

internal fun OpenTheoryAssignment.smtExactRealValue(id: Int, cancellation: ExecutionControl): ExactRealValue? {
    cancellation.smtValueCheckpoint()
    return when (this) {
        is OpenTheoryAssignment.Sampled -> sample.smtExactRealValue(id, cancellation)
        is OpenTheoryAssignment.Rebuilt -> base.smtExactRealValue(id, cancellation)
        else -> symbolicRealValue(id)
            ?: algebraicRealValue(id)?.let { ExactRealValue(ExactRealExpression.Algebraic(it)) }
            ?: smtRationalValue(realValue(id), cancellation)
    }
}
