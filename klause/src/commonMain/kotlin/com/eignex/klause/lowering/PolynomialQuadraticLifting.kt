package com.eignex.klause.lowering

import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class PolynomialQuadraticLifting(
    private val graph: QuadraticSourceBuilder,
    private val stop: ExecutionControl,
) {
    private val coordinates = HashMap<Affine, Int>()

    fun capture(expression: PolynomialExpression, column: (Int) -> Int): Affine {
        val retained = HashMap<PolynomialExpression, Affine>()
        val work = ArrayDeque<Frame>()
        work.addLast(Frame(expression, operands(expression)))
        while (work.isNotEmpty()) {
            stop.polynomialSourceCheckpoint(1L)
            val frame = work.removeLast()
            val node = frame.expression
            if (node in retained) continue
            if (!frame.ready && frame.operands.isNotEmpty()) {
                work.addLast(frame.copy(ready = true))
                for ((operand) in frame.operands.asReversed()) {
                    if (operand !in retained) work.addLast(Frame(operand, operands(operand)))
                }
                continue
            }
            retained[node] = when (node) {
                is PolynomialExpression.Constant -> Affine(BigFraction.of(node.numerator, node.denominator))
                is PolynomialExpression.Variable -> variable(column(node.id.index))
                is PolynomialExpression.Power -> power(retained.getValue(node.base), node.exponent)
                is PolynomialExpression.Product -> frame.operands.fold(Affine(BigFraction.ONE)) { left, (right) ->
                    multiply(left, retained.getValue(right))
                }
                is PolynomialExpression.Sum -> sum(frame.operands, retained)
            }
        }
        return retained.getValue(expression)
    }

    fun coordinate(affine: Affine): Int {
        val term = affine.coefficients.entries.singleOrNull()
        if (affine.constant.isZero && term?.value == BigFraction.ONE) return term.key
        return coordinates.getOrPut(affine) {
            graph.affine(affine.terms(stop), affine.constant.semantic())
        }
    }

    private fun sum(operands: List<Operand>, retained: Map<PolynomialExpression, Affine>): Affine {
        val terms = LinkedHashMap<Int, BigFraction>()
        var constant = BigFraction.ZERO
        for ((operand, scale) in operands) {
            stop.polynomialSourceCheckpoint(1L)
            val affine = retained.getValue(operand)
            constant += affine.constant * scale
            for ((column, coefficient) in affine.coefficients) {
                stop.polynomialSourceCheckpoint(1L)
                val combined = (terms[column] ?: BigFraction.ZERO) + coefficient * scale
                if (combined.isZero) terms.remove(column) else terms[column] = combined
            }
        }
        return Affine(constant, terms)
    }

    fun multiply(left: Affine, right: Affine): Affine = when {
        left.coefficients.isEmpty() -> right.scale(left.constant, stop)
        right.coefficients.isEmpty() -> left.scale(right.constant, stop)
        else -> variable(graph.product(coordinate(left), coordinate(right)))
    }

    private fun power(base: Affine, degree: Int): Affine {
        if (degree == 0) return Affine(BigFraction.ONE)
        if (degree == 1) return base
        if (base.coefficients.isEmpty()) return Affine(constantRationalPower(base.constant, degree, stop))
        var remaining = degree
        var factor = coordinate(base)
        var result: Int? = null
        while (remaining > 0) {
            stop.polynomialSourceCheckpoint(1L)
            if (remaining and 1 != 0) result = result?.let { graph.product(it, factor) } ?: factor
            remaining = remaining ushr 1
            if (remaining > 0) factor = graph.product(factor, factor)
        }
        return variable(checkNotNull(result))
    }

    fun variable(column: Int) = Affine(BigFraction.ZERO, mapOf(column to BigFraction.ONE))

    internal class Affine(val constant: BigFraction, val coefficients: Map<Int, BigFraction> = emptyMap()) {
        fun terms(stop: ExecutionControl): List<LinearSourceTerm> = coefficients.map { (id, value) ->
            stop.polynomialSourceCheckpoint(1L)
            LinearSourceTerm(id, value.semantic())
        }

        fun scale(multiplier: BigFraction, stop: ExecutionControl): Affine = when {
            multiplier.isZero -> Affine(BigFraction.ZERO)
            multiplier == BigFraction.ONE -> this
            else -> Affine(constant * multiplier, coefficients.mapValues { (_, value) ->
                stop.polynomialSourceCheckpoint(1L)
                value * multiplier
            })
        }
    }

    private fun operands(node: PolynomialExpression): List<Operand> = when (node) {
        is PolynomialExpression.Constant, is PolynomialExpression.Variable -> emptyList()
        is PolynomialExpression.Power -> listOf(Operand(node.base))
        is PolynomialExpression.Product -> node.operands.map { Operand(it) }
        is PolynomialExpression.Sum -> flattenSum(node)
    }

    private fun flattenSum(node: PolynomialExpression.Sum): List<Operand> {
        val work = ArrayDeque<Operand>()
        val result = ArrayList<Operand>()
        work.addLast(Operand(node))
        while (work.isNotEmpty()) {
            stop.polynomialSourceCheckpoint(1L)
            val operand = work.removeLast()
            val (expression, scale) = operand
            when (expression) {
                is PolynomialExpression.Sum -> for (term in expression.operands.asReversed()) {
                    work.addLast(Operand(term, scale))
                }

                is PolynomialExpression.Product -> {
                    val scaled = scalarOperand(expression, scale)
                    if (scaled == null) result.add(operand) else if (!scaled.scale.isZero) work.addLast(scaled)
                }

                else -> result.add(operand)
            }
        }
        return result
    }

    private fun scalarOperand(node: PolynomialExpression.Product, initial: BigFraction): Operand? {
        var term: PolynomialExpression? = null
        var scale = initial
        for (operand in node.operands) {
            stop.polynomialSourceCheckpoint(1L)
            if (operand is PolynomialExpression.Constant) {
                scale *= BigFraction.of(operand.numerator, operand.denominator)
            } else {
                if (term != null) return null
                term = operand
            }
        }
        return term?.let { Operand(it, scale) }
    }

    private data class Operand(val expression: PolynomialExpression, val scale: BigFraction = BigFraction.ONE)

    private data class Frame(
        val expression: PolynomialExpression,
        val operands: List<Operand>,
        val ready: Boolean = false,
    )
}

private fun BigFraction.semantic(): SemanticRational = SemanticRational.of(num, den)
