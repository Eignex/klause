package com.eignex.klause.formats

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.integerPower
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.lowering.positiveRationalPower
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.unaryMinus

internal class MipNumericalExpressionCapture(
    private val graph: QuadraticSourceBuilder,
    private val stop: ExecutionControl,
) {
    private sealed interface Value {
        data class Constant(val value: BigFraction) : Value
        data class Column(val index: Int) : Value
    }

    private val constantColumns = HashMap<BigFraction, Int>()
    private val powerColumns = HashMap<Int, Value>()
    private val declarations by lazy(LazyThreadSafetyMode.NONE) { graph.singletonDeclarations(stop) }
    val domains = ArrayList<LinearSourceExtension.Logical>()

    fun capture(tree: MipExpressionTree): Int = coordinate(value(tree))

    fun objective(tree: MipExpressionTree, base: LinearSourceObjective): LinearSourceObjective =
        when (val expression = value(tree)) {
            is Value.Constant -> {
                val constant = BigFraction.of(base.constant.numerator, base.constant.denominator) + expression.value
                LinearSourceObjective(base.termValues, SemanticRational.fromFraction(constant), base.sense)
            }
            is Value.Column -> {
                val term = LinearSourceTerm(expression.index, SemanticRational.ONE)
                LinearSourceObjective(base.termValues + term, base.constant, base.sense)
            }
        }

    private fun value(tree: MipExpressionTree): Value = tree.fold(
        { value ->
            stop.polynomialSourceCheckpoint(1L)
            Value.Constant(value.toFraction { stop.polynomialSourceCheckpoint(it) })
        },
        { name, insidePower ->
            stop.polynomialSourceCheckpoint(1L)
            val column = requireNotNull(graph.column(name))
            if (!insidePower) Value.Column(column) else powerColumns.getOrPut(column) {
                declarations.value(column)?.let { Value.Constant(it) } ?: Value.Column(column)
            }
        },
        ::apply,
    )

    private fun apply(opcode: MipExpressionOpcode, operands: List<Value>): Value {
        stop.polynomialSourceCheckpoint(1L + operands.size)
        fun first() = operands.first()
        fun second() = operands[1]
        fun circular(function: CircularFunction) = Value.Column(graph.circular(function, coordinate(first())))
        return when (opcode) {
            MipExpressionOpcode.PLUS -> sum(operands)
            MipExpressionOpcode.MINUS -> sum(listOf(first(), scale(second(), BigFraction.MINUS_ONE)))
            MipExpressionOpcode.MULTIPLY -> operands.fold(Value.Constant(BigFraction.ONE), ::multiply)
            MipExpressionOpcode.DIVIDE -> {
                excludeNearZero(second())
                divide(first(), second())
            }
            MipExpressionOpcode.UMINUS -> scale(first(), BigFraction.MINUS_ONE)
            MipExpressionOpcode.SQUARE -> multiply(first(), first())
            MipExpressionOpcode.SQRT -> Value.Column(graph.principalRoot(coordinate(first())))
            MipExpressionOpcode.SIN -> circular(CircularFunction.SIN)
            MipExpressionOpcode.COS -> circular(CircularFunction.COS)
            MipExpressionOpcode.TAN -> circular(CircularFunction.TAN)
            MipExpressionOpcode.POW -> power(first(), second())
            MipExpressionOpcode.EXP -> Value.Column(graph.exponential(coordinate(first())))
            MipExpressionOpcode.LOG, MipExpressionOpcode.LOG2, MipExpressionOpcode.LOG10 -> logarithm(first(), opcode)
            MipExpressionOpcode.LOGISTIC -> Value.Column(graph.logistic(coordinate(first())))
            MipExpressionOpcode.TANH ->
                Value.Column(graph.elementary(SourceElementaryFunction.TANH, coordinate(first())))
            MipExpressionOpcode.SIGNPOW -> signedPower(first(), second())
            MipExpressionOpcode.CONSTANT, MipExpressionOpcode.VARIABLE ->
                error("nonlinear expression leaf has children")
        }
    }

    private fun sum(values: List<Value>): Value {
        var constant = BigFraction.ZERO
        val terms = ArrayList<LinearSourceTerm>()
        for (value in values) {
            when (value) {
                is Value.Constant -> constant += value.value
                is Value.Column -> terms += LinearSourceTerm(value.index, SemanticRational.ONE)
            }
        }
        return if (terms.isEmpty()) Value.Constant(constant)
        else Value.Column(graph.affine(terms, SemanticRational.fromFraction(constant)))
    }

    private fun multiply(left: Value, right: Value): Value = when {
        left is Value.Constant -> scale(right, left.value)
        right is Value.Constant -> scale(left, right.value)
        else -> Value.Column(graph.product(coordinate(left), coordinate(right)))
    }

    private fun scale(value: Value, coefficient: BigFraction): Value = when {
        coefficient.isZero -> Value.Constant(BigFraction.ZERO)
        coefficient == BigFraction.ONE -> value
        value is Value.Constant -> Value.Constant(value.value * coefficient)
        else -> Value.Column(graph.affine(listOf(LinearSourceTerm(coordinate(value),
            SemanticRational.fromFraction(coefficient))), SemanticRational.ZERO))
    }

    private fun divide(numerator: Value, divisor: Value): Value = if (divisor is Value.Constant) {
        if (divisor.value.isZero) Value.Constant(BigFraction.ZERO) else scale(numerator, divisor.value.reciprocal())
    } else {
        multiply(numerator, Value.Column(graph.reciprocal(coordinate(divisor))))
    }

    @Suppress("ReturnCount")
    private fun power(base: Value, exponent: Value): Value {
        if (exponent is Value.Constant) return rationalPower(base, exponent.value)
        if (base is Value.Constant) {
            if (base.value.signum() > 0) {
                if (base.value == BigFraction.ONE) return base
                return exponentialPower(base, exponent)
            }
            if (base.value.isZero) {
                requireComparison(exponent, PolynomialRelation.GE, BigFraction.ZERO)
                return select(
                    exponent,
                    PolynomialRelation.EQ,
                    Value.Constant(BigFraction.ONE),
                    Value.Constant(BigFraction.ZERO),
                )
            }
            require(false) { "nonlinear POW requires a nonnegative constant base" }
        }
        require(base is Value.Column && graph.columnLower(base.index)?.let { it >= SemanticRational.ZERO } == true) {
            "nonlinear POW with variable exponent requires a nonnegative base"
        }
        val posBase = comparison(base, PolynomialRelation.GT, BigFraction.ZERO)
        val zeroBase = comparison(base, PolynomialRelation.EQ, BigFraction.ZERO)
        val nonnegExp = comparison(exponent, PolynomialRelation.GE, BigFraction.ZERO)
        val zeroBranch = LinearSourcePredicate.Junction(listOf(1, 2), conjunction = true)
        val valid = LinearSourcePredicate.Junction(listOf(0, 3), conjunction = false)
        domains += LinearSourceExtension.Logical(listOf(posBase, zeroBase, nonnegExp, zeroBranch, valid), 4)
        val safeBase = select(base, PolynomialRelation.GT, base, Value.Constant(BigFraction.ONE))
        val raised = exponentialPower(safeBase, exponent)
        val zeroVal = select(
            exponent,
            PolynomialRelation.EQ,
            Value.Constant(BigFraction.ONE),
            Value.Constant(BigFraction.ZERO),
        )
        return select(base, PolynomialRelation.GT, raised, zeroVal)
    }

    private fun rationalPower(base: Value, exponent: BigFraction): Value {
        if (exponent.isZero) return Value.Constant(BigFraction.ONE)
        val negative = exponent.signum() < 0
        val integer = exponent.isInteger
        if (negative && integer) excludeNearZero(base)
        if (!integer) requireComparison(base, PolynomialRelation.GE,
            if (negative) mipExpressionDomainMargin else BigFraction.ZERO)
        val numerator = if (negative) -exponent.num else exponent.num
        val result = when {
            integer -> graph.integerPower(coordinate(base), numerator, stop)
            exponent.den == (BIG_ONE shl (exponent.denominatorBitLength() - 1)) ->
                graph.positiveRationalPower(coordinate(base), numerator, exponent.den, stop)
            else -> return nonnegativePower(base, Value.Constant(exponent))
        } ?: throw PolynomialSourceInterrupted()
        return Value.Column(if (negative) graph.reciprocal(result) else result)
    }

    private fun logarithm(value: Value, opcode: MipExpressionOpcode): Value {
        requireComparison(value, PolynomialRelation.GE, mipExpressionDomainMargin)
        val natural = Value.Column(graph.logarithm(coordinate(value)))
        val base = when (opcode) {
            MipExpressionOpcode.LOG2 -> TWO
            MipExpressionOpcode.LOG10 -> BigFraction.ofLong(10L)
            else -> return natural
        }
        return divide(natural, Value.Column(graph.logarithm(coordinate(Value.Constant(base)))))
    }

    private fun signedPower(base: Value, exponent: Value): Value {
        requireComparison(exponent, PolynomialRelation.GE, BigFraction.ONE)
        val sides = listOf(coordinate(base), coordinate(scale(base, BigFraction.MINUS_ONE)))
        val magnitude = Value.Column(graph.extremum(sides, maximum = true))
        val value = nonnegativePower(magnitude, exponent)
        return select(base, PolynomialRelation.GE, value, scale(value, BigFraction.MINUS_ONE))
    }

    private fun nonnegativePower(base: Value, exponent: Value): Value {
        val safe = select(base, PolynomialRelation.EQ, Value.Constant(BigFraction.ONE), base)
        val positive = exponentialPower(safe, exponent)
        return select(base, PolynomialRelation.EQ, Value.Constant(BigFraction.ZERO), positive)
    }

    private fun exponentialPower(base: Value, exponent: Value): Value {
        val logarithm = Value.Column(graph.logarithm(coordinate(base)))
        return Value.Column(graph.exponential(coordinate(multiply(exponent, logarithm))))
    }

    private fun select(value: Value, relation: PolynomialRelation, positive: Value, negative: Value): Value {
        val predicate = LinearSourceExtension.Logical(listOf(comparison(value, relation, BigFraction.ZERO)), 0)
        return Value.Column(graph.selection(predicate, coordinate(positive), coordinate(negative)))
    }

    private fun excludeNearZero(divisor: Value) {
        val left = comparison(divisor, PolynomialRelation.LT, mipExpressionDomainMargin.negated())
        val right = comparison(divisor, PolynomialRelation.GT, mipExpressionDomainMargin)
        val either = LinearSourcePredicate.Junction(listOf(0, 1), conjunction = false)
        domains += LinearSourceExtension.Logical(listOf(left, right, either), 2)
    }

    private fun requireComparison(value: Value, relation: PolynomialRelation, bound: BigFraction) {
        domains += LinearSourceExtension.Logical(listOf(comparison(value, relation, bound)), 0)
    }

    private fun comparison(value: Value, relation: PolynomialRelation, bound: BigFraction): LinearSourcePredicate {
        val difference = when (value) {
            is Value.Constant -> LinearSourcePredicate.Affine(emptyList(), value.value - bound)
            is Value.Column -> LinearSourcePredicate.Affine(
                listOf(LinearSourceTerm(value.index, SemanticRational.ONE)), bound.negated(),
            )
        }
        return LinearSourcePredicate.Comparison(difference, relation)
    }

    private fun coordinate(value: Value): Int = when (value) {
        is Value.Column -> value.index
        is Value.Constant -> constantColumns.getOrPut(value.value) {
            graph.affine(emptyList(), SemanticRational.fromFraction(value.value))
        }
    }
}

private val TWO = BigFraction.ofLong(2L)

// Numerical capture keeps a small positive separation from logarithm and reciprocal poles; exact capture uses strict
// zero inequalities instead.
private val mipExpressionDomainMargin = BigFraction.ofLong(10_000_000_000L).reciprocal()
