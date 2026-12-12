package com.eignex.klause.formats.nl

import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.equivalent
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.negate
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.not
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.or
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.power
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.product
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.rational
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.relation
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.sum
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal class NlExpressions(
    private val lines: NlRecords,
    private val exact: Boolean,
    private val coordinateLimit: Int,
    private val lowering: PolynomialRealLowering,
    private val available: (Int) -> Boolean,
) {
    fun number(): PolynomialExpression = read().number()
    fun condition(): PolynomialRealFormula = read().condition()

    private fun read(): LocatedValue {
        val stack = ArrayDeque<Frame>()
        while (true) {
            val line = lines.read("NL expression", NlRecordKind.EXPRESSION)
            line.size(1)
            if (line.tag == 'o') {
                val opcode = line.fields.first().substring(1).toIntOrNull()
                    ?: line.error("expected an NL operation number")
                val count = arity(opcode, line)
                if (count > 0) {
                    stack.addLast(Frame(line, opcode, count))
                    continue
                }
                val done = feed(stack, LocatedValue(line, evaluate(Frame(line, opcode, 0))))
                if (done != null) return done
            } else {
                val done = feed(stack, leaf(line))
                if (done != null) return done
            }
        }
    }

    private fun feed(stack: ArrayDeque<Frame>, argument: LocatedValue): LocatedValue? {
        var value = argument
        while (stack.isNotEmpty()) {
            val frame = stack.last()
            frame.values += value
            if (frame.values.size < frame.arity) return null
            stack.removeLast()
            value = LocatedValue(frame.line, evaluate(frame))
        }
        return value
    }

    private fun leaf(line: NlLine): LocatedValue {
        val value = when (line.tag) {
            'n', 's', 'l' -> {
                if (line.tag != 'n' && line.fields.first().substring(1).toLongOrNull() == null) {
                    line.error("invalid integral NL constant")
                }
                ExpressionValue.Number(constant(line.taggedFraction(exact)))
            }

            'v' -> {
                val id = line.recordIndex(coordinateLimit)
                if (!available(id)) line.error("undefined NL common expression $id")
                ExpressionValue.Number(PolynomialExpression.Variable(SourceRealId(id)))
            }

            else -> line.error("unsupported NL expression '${line.tag}'")
        }
        return LocatedValue(line, value)
    }

    private fun arity(opcode: Int, line: NlLine): Int = when (opcode) {
        15, 16, 34 -> 1
        0, 1, 2, 3, 5, 6, 20, 21, 22, 23, 24, 28, 29, 30, 73 -> 2
        35, 72 -> 3
        11, 12, 54, 59, 60, 70, 71, 74 -> {
            val arity = lines.read("NL operation arity", NlRecordKind.WORD)
            arity.size(1)
            val count = arity.count(0)
            if (count == 0 && opcode in setOf(11, 12, 60)) arity.error("NL operation has no operands")
            count
        }

        else -> line.error("unsupported NL operation $opcode")
    }

    private fun evaluate(frame: Frame): ExpressionValue = when (frame.opcode) {
        20, 21, 22, 23, 24, 28, 29, 30, 34, 70, 71, 72, 73, 74 -> ExpressionValue.Condition(logical(frame))
        else -> ExpressionValue.Number(numeric(frame))
    }

    private fun numeric(frame: Frame): PolynomialExpression {
        fun number(index: Int) = frame.values[index].number()
        return when (frame.opcode) {
            0, 54 -> sum(frame.values.map(LocatedValue::number))
            1 -> sum(listOf(number(0), negate(number(1))))
            2 -> product(listOf(number(0), number(1)))
            3 -> {
                val denominator = rational(number(1)) ?: frame.line.error("NL division requires a constant divisor")
                if (denominator.isZero) frame.line.error("NL division by zero")
                product(listOf(number(0), constant(denominator.reciprocal())))
            }

            5 -> {
                val exponent = rational(number(1))?.takeIf { it.den == BIG_ONE }?.num?.toString()?.toIntOrNull()
                if (exponent == null || exponent < 0) {
                    frame.line.error("NL powers require a nonnegative integer exponent")
                }
                power(number(0), exponent)
            }

            6 -> extremum(sum(listOf(number(0), negate(number(1)))), ZERO, max = true)
            11, 12 -> frame.values.map(LocatedValue::number).reduce { left, right ->
                extremum(left, right, max = frame.opcode == 12)
            }

            15 -> extremum(number(0), negate(number(0)), max = true)
            16 -> negate(number(0))
            35 -> lowering.conditional(frame.values[0].condition(), number(1), number(2))
            59 -> sum(frame.values.map { lowering.conditional(it.condition(), ONE, ZERO) })
            60 -> {
                val target = number(0)
                sum(frame.values.drop(1).map {
                    lowering.conditional(relation(it.number(), PolynomialRelation.EQ, target), ONE, ZERO)
                })
            }

            else -> frame.line.error("unsupported numeric NL operation ${frame.opcode}")
        }
    }

    private fun extremum(left: PolynomialExpression, right: PolynomialExpression, max: Boolean): PolynomialExpression =
        lowering.conditional(relation(left, if (max) PolynomialRelation.GE else PolynomialRelation.LE, right),
            left, right)

    private fun logical(frame: Frame): PolynomialRealFormula {
        fun condition(index: Int) = frame.values[index].condition()
        val comparison = when (frame.opcode) {
            22 -> PolynomialRelation.LT
            23 -> PolynomialRelation.LE
            24, 30 -> PolynomialRelation.EQ
            28 -> PolynomialRelation.GE
            29 -> PolynomialRelation.GT
            else -> null
        }
        if (comparison != null) {
            val relation = relation(frame.values[0].number(), comparison, frame.values[1].number())
            return if (frame.opcode == 30) not(relation) else relation
        }
        return when (frame.opcode) {
            20, 71 -> or(frame.values.map(LocatedValue::condition))
            21, 70 -> and(frame.values.map(LocatedValue::condition))
            34 -> not(condition(0))
            72 -> PolynomialRealLowering.conditional(condition(0), condition(1), condition(2))
            73 -> equivalent(condition(0), condition(1))
            74 -> if (frame.values.size < 2) PolynomialRealFormula.Constant(true)
            else PolynomialDistinct(frame.values.map(LocatedValue::number))

            else -> frame.line.error("unsupported logical NL operation ${frame.opcode}")
        }
    }

    private class Frame(val line: NlLine, val opcode: Int, val arity: Int) {
        val values = ArrayList<LocatedValue>()
    }
}

private sealed interface ExpressionValue {
    data class Number(val expression: PolynomialExpression) : ExpressionValue
    data class Condition(val formula: PolynomialRealFormula) : ExpressionValue
}

private class LocatedValue(private val line: NlLine, private val value: ExpressionValue) {
    fun number(): PolynomialExpression = when (value) {
        is ExpressionValue.Number -> value.expression
        is ExpressionValue.Condition -> line.error("expected a numeric NL expression")
    }

    fun condition(): PolynomialRealFormula = when (value) {
        is ExpressionValue.Condition -> value.formula
        is ExpressionValue.Number -> not(relation(value.expression, PolynomialRelation.EQ, ZERO))
    }
}

private val ZERO = constant(BigFraction.ZERO)
private val ONE = constant(BigFraction.ONE)
