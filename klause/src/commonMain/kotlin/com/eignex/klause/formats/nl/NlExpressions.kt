package com.eignex.klause.formats.nl

import com.eignex.klause.arithmetic.transcendental.CircularFunction
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.lowering.FunctionSourceLowering
import com.eignex.klause.lowering.PolynomialRealLowering
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.and
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.conditional
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.equivalent
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.negate
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.not
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.or
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.product
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.rational
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.relation
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.sum
import com.eignex.klause.lowering.PolynomialSourceRepresentationDeclined
import com.eignex.klause.lowering.constantRationalPower
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.unaryMinus

private typealias Frame = NlExpressionFrame<LocatedValue>

internal class NlExpressions(
    private val exact: Boolean,
    private val declarations: Int,
    private val lowering: PolynomialRealLowering,
    private val functions: FunctionSourceLowering,
    private val commonValue: (Int) -> NlExpressionValue.Number?,
    private val cancellation: ExecutionControl,
) {
    private var hasNativeFunctions = false
    private val pi by lazy(LazyThreadSafetyMode.NONE) {
        hasNativeFunctions = true
        functions.pi()
    }
    private val numericalDefinitions = HashMap<PolynomialRealFormula, NlNumericalDefinition>()
    private val numericalDomainBranches = HashMap<PolynomialRealFormula, NlDomainBranches>()
    private val totalDomains = HashMap<PolynomialRealFormula, Boolean>()
    private val variablePowerBases = ArrayList<Pair<NlLine, PolynomialExpression>>()
    private var objectiveOrderArguments: MutableMap<PolynomialExpression, PolynomialExpression>? = null

    fun validateVariablePowerBases(variables: List<LinearSourceVariable>) {
        for ((line, base) in variablePowerBases) {
            if (!isProvablyNonnegative(base, variables)) {
                line.error("NL variable powers with possibly negative bases are unsupported")
            }
        }
    }

    private fun isProvablyNonnegative(
        expression: PolynomialExpression,
        variables: List<LinearSourceVariable>,
    ): Boolean = when (expression) {
        is PolynomialExpression.Constant -> expression.numerator.signum() >= 0
        is PolynomialExpression.Variable -> expression.id.index in variables.indices &&
            variables[expression.id.index].lower?.let { it >= SemanticRational.ZERO } == true
        is PolynomialExpression.Power -> (expression.exponent and 1) == 0 ||
            isProvablyNonnegative(expression.base, variables)
        is PolynomialExpression.Sum -> expression.operands.all { isProvablyNonnegative(it, variables) }
        is PolynomialExpression.Product -> expression.operands.all { isProvablyNonnegative(it, variables) }
    }

    fun numericalDefinition(domain: PolynomialRealFormula): NlNumericalDefinition? = numericalDefinitions[domain]

    fun numericalBranches(domain: PolynomialRealFormula): NlDomainBranches? = numericalDomainBranches[domain]

    fun objectiveOrder(expression: PolynomialExpression): PolynomialExpression? =
        objectiveOrderArguments?.get(expression)

    private fun recordObjectiveOrder(expression: PolynomialExpression, argument: PolynomialExpression) {
        val orders = objectiveOrderArguments ?: HashMap<PolynomialExpression, PolynomialExpression>().also {
            objectiveOrderArguments = it
        }
        orders[expression] = argument
    }

    fun number(root: NlSyntaxExpr): NlExpressionValue.Number = lower(root).numberValue()

    fun condition(root: NlSyntaxExpr): NlExpressionValue.Condition {
        val value = lower(root)
        return NlExpressionValue.Condition(value.condition(), value.domain)
    }

    fun affineConstant(value: NlExpressionValue.Number): BigFraction? =
        if (value.domain == TRUE) constantRational(value.expression) else null

    private fun lower(root: NlSyntaxExpr): LocatedValue {
        val stack = ArrayDeque<Pair<NlSyntaxExpr, Boolean>>()
        val values = ArrayDeque<LocatedValue>()
        stack.addLast(root to false)
        while (stack.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1L)
            val (node, combine) = stack.removeLast()
            when (node) {
                is NlSyntaxExpr.Const -> {
                    val value = NlExpressionValue.Number(
                        constant(node.value),
                        negativeZero = PolynomialRealFormula.Constant(node.negativeZero),
                    )
                    values.addLast(LocatedValue(node.line, value))
                }

                is NlSyntaxExpr.Var -> {
                    val coordinate = PolynomialExpression.Variable(SourceRealId(node.id))
                    val value = if (node.id < declarations) NlExpressionValue.Number(coordinate) else {
                        val common = commonValue(node.id)
                            ?: node.line.error("undefined NL common expression ${node.id}")
                        if (exact) common else NlExpressionValue.Number(coordinate, negativeZero = common.negativeZero)
                    }
                    values.addLast(LocatedValue(node.line, value))
                }

                is NlSyntaxExpr.Op -> {
                    if (!combine && node.operands.isNotEmpty()) {
                        stack.addLast(node to true)
                        for (operand in node.operands.asReversed()) stack.addLast(operand to false)
                    } else {
                        val frame = NlExpressionFrame<LocatedValue>(node.line, node.opcode, node.operands.size)
                        val operands = arrayOfNulls<LocatedValue>(node.operands.size)
                        for (index in node.operands.lastIndex downTo 0) operands[index] = values.removeLast()
                        for (operand in operands) frame.values.add(checkNotNull(operand))
                        values.addLast(LocatedValue(node.line, evaluate(frame)))
                    }
                }
            }
        }
        return values.removeLast()
    }

    // Evaluates constant-only expressions lazily for constant-sensitive positions (exponents, divisors,
    // piecewise slopes/breakpoints) under the caller's execution control.
    private fun constantRational(expression: PolynomialExpression): BigFraction? {
        if (expression is PolynomialExpression.Constant) {
            return BigFraction.of(expression.numerator, expression.denominator)
        }
        val pending = ArrayDeque<Pair<PolynomialExpression, Boolean>>()
        val evaluated = HashMap<PolynomialExpression, BigFraction>()
        pending.addLast(expression to false)
        while (pending.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1L)
            val (node, combine) = pending.removeLast()
            if (node in evaluated) continue
            when (node) {
                is PolynomialExpression.Variable -> return null
                is PolynomialExpression.Constant ->
                    evaluated[node] = BigFraction.of(node.numerator, node.denominator)

                is PolynomialExpression.Power -> {
                    if (!combine) {
                        pending.addLast(node to true)
                        pending.addLast(node.base to false)
                    } else {
                        evaluated[node] = constantRationalPower(
                            evaluated.getValue(node.base), node.exponent, cancellation,
                        )
                    }
                }

                is PolynomialExpression.Sum -> {
                    if (!combine) {
                        pending.addLast(node to true)
                        for (operand in node.operands.asReversed()) pending.addLast(operand to false)
                    } else {
                        var total = BigFraction.ZERO
                        for (operand in node.operands) {
                            val next = evaluated.getValue(operand)
                            val bits = maxOf(total.maxBitLength(), next.maxBitLength()).toLong()
                            cancellation.polynomialSourceCheckpoint(maxOf(1L, bits / Long.SIZE_BITS))
                            total += next
                        }
                        evaluated[node] = total
                    }
                }

                is PolynomialExpression.Product -> {
                    if (!combine) {
                        pending.addLast(node to true)
                        for (operand in node.operands.asReversed()) pending.addLast(operand to false)
                    } else {
                        var total = BigFraction.ONE
                        for (operand in node.operands) {
                            val next = evaluated.getValue(operand)
                            val bits = total.maxBitLength().toLong() + next.maxBitLength().toLong()
                            if (bits > Int.MAX_VALUE) {
                                throw PolynomialSourceRepresentationDeclined(
                                    "constant NL product exceeds representable bit width",
                                )
                            }
                            cancellation.polynomialSourceCheckpoint(maxOf(1L, bits / Long.SIZE_BITS))
                            total *= next
                        }
                        evaluated[node] = total
                    }
                }
            }
        }
        return evaluated[expression]
    }

    // Determines the sign of constant expressions without expanding large powers unless a sum cancels.
    private fun constantSignum(expression: PolynomialExpression): Int? {
        if (expression is PolynomialExpression.Constant) return expression.numerator.signum()
        val pending = ArrayDeque<Pair<PolynomialExpression, Boolean>>()
        val signs = HashMap<PolynomialExpression, Int>()
        pending.addLast(expression to false)
        while (pending.isNotEmpty()) {
            cancellation.polynomialSourceCheckpoint(1L)
            val (node, combine) = pending.removeLast()
            if (node in signs) continue
            when (node) {
                is PolynomialExpression.Variable -> return null
                is PolynomialExpression.Constant -> signs[node] = node.numerator.signum()

                is PolynomialExpression.Power -> {
                    if (!combine) {
                        pending.addLast(node to true)
                        pending.addLast(node.base to false)
                    } else {
                        val baseSign = signs.getValue(node.base)
                        signs[node] = when {
                            node.exponent == 0 -> 1
                            baseSign == 0 -> 0
                            baseSign > 0 || (node.exponent and 1) == 0 -> 1
                            else -> -1
                        }
                    }
                }

                is PolynomialExpression.Product -> {
                    if (!combine) {
                        pending.addLast(node to true)
                        for (operand in node.operands.asReversed()) pending.addLast(operand to false)
                    } else {
                        var sign = 1
                        for (operand in node.operands) {
                            sign *= signs.getValue(operand)
                            if (sign == 0) break
                        }
                        signs[node] = sign
                    }
                }

                is PolynomialExpression.Sum -> {
                    if (!combine) {
                        pending.addLast(node to true)
                        for (operand in node.operands.asReversed()) pending.addLast(operand to false)
                    } else {
                        var combined = 0
                        var mixed = false
                        for (operand in node.operands) {
                            val next = signs.getValue(operand)
                            if (next == 0) continue
                            if (combined == 0) combined = next
                            else if (combined != next) {
                                mixed = true
                                break
                            }
                        }
                        signs[node] = if (!mixed) combined else (constantRational(node)?.signum() ?: return null)
                    }
                }
            }
        }
        return signs[expression]
    }

    private fun evaluate(frame: Frame): NlExpressionValue {
        val value = evaluateExpression(frame)
        if (value !is NlExpressionValue.Number || frame.opcode == 48) return value
        return value.copy(negativeZero = negativeZero(frame, value.expression))
    }

    private fun evaluateExpression(frame: Frame): NlExpressionValue = when (frame.opcode) {
        3 -> divide(frame.values[0].number(), frame.values[1].number(), frame.eagerDomain())
        5 -> fixedPower(frame)
        6, 11, 12, 15 -> extremum(frame)
        35 -> selectNumber(frame.values[0].condition(), frame.values[1].number(), frame.values[2].number(),
            frame.conditionalDomain())
        59, 60 -> count(frame)
        37 -> hyperbolicTangent(frame.values.single())
        38, 41, 46, 49, 51, 53 -> circular(frame)
        39 -> squareRoot(frame.values.single().numberValue())
        40, 45 -> hyperbolic(frame)
        42, 43 -> logarithm(frame.values.single().numberValue(), baseTen = frame.opcode == 42)
        44 -> exponential(frame.values.single().numberValue())
        47, 50, 52 -> inverseHyperbolic(frame)
        48 -> twoArgumentArctangent(frame)
        64 -> piecewise(frame)
        79 -> logistic(frame)
        20, 21, 22, 23, 24, 28, 29, 30, 34, 62, 63, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75 ->
            NlExpressionValue.Condition(logical(frame), logicalDomain(frame))
        else -> NlExpressionValue.Number(numeric(frame), frame.eagerDomain())
    }

    private fun negativeZero(frame: Frame, result: PolynomialExpression): PolynomialRealFormula? {
        fun operand(index: Int) = frame.values[index].numberValue()
        return when (frame.opcode) {
            0 -> nlAllSigns(listOf(operand(0).negativeZero, operand(1).negativeZero))
            1, 6 -> nlAllSigns(listOf(operand(0).negativeZero, operand(1).negatedZero(::constantSignum)))
            2 -> nlSignedZero(nlIsZero(result, ::constantSignum), operand(0), operand(1), ::constantSignum)
            3 -> nlSignedZero(
                nlIsZero(operand(0).expression, ::constantSignum), operand(0), operand(1), ::constantSignum,
            )
            5 -> powerNegativeZero(operand(0), operand(1).expression)
            11, 12 -> extremumNegativeZero(frame.values, result)
            16 -> operand(0).negatedZero(::constantSignum)
            35 -> nlSelectZeroSign(frame.values[0].condition(), operand(1).negativeZero, operand(2).negativeZero)
            15, 37, 38, 39, 40, 41, 49, 51 -> operand(0).negativeZero
            64 -> null
            else -> FALSE
        }
    }

    private fun powerNegativeZero(
        base: NlExpressionValue.Number,
        exponent: PolynomialExpression,
    ): PolynomialRealFormula? {
        if (base.negativeZero == FALSE) return FALSE
        val degree = constantRational(exponent) ?: return null
        if (!degree.isInteger || degree.signum() <= 0 || degree.num.rem(bigIntOf(2L)).isZero()) return FALSE
        return base.negativeZero
    }

    private fun extremumNegativeZero(
        operands: List<LocatedValue>,
        result: PolynomialExpression,
    ): PolynomialRealFormula? {
        var negative: PolynomialRealFormula? = FALSE
        for (index in operands.indices.reversed()) {
            val operand = operands[index].numberValue()
            val selected = relation(result, PolynomialRelation.EQ, operand.expression)
            negative = nlSelectZeroSign(selected, operand.negativeZero, negative)
        }
        return negative
    }

    private fun numeric(frame: Frame): PolynomialExpression {
        fun number(index: Int) = frame.values[index].number()
        return when (frame.opcode) {
            0, 54 -> sum(frame.values.map(LocatedValue::number))
            1 -> sum(listOf(number(0), negate(number(1))))
            2 -> product(listOf(number(0), number(1)))
            16 -> negate(number(0))
            82 -> PolynomialExpression.Power(number(0), 2)

            else -> frame.line.error("unsupported numeric NL operation ${frame.opcode}")
        }
    }

    private fun fixedPower(frame: Frame): NlExpressionValue.Number {
        val base = frame.values[0].number()
        val exponent = frame.values[1].number()
        val domain = frame.eagerDomain()
        val fixedExponent = constantRational(exponent)
        if (fixedExponent == null) {
            val fixedBase = constantRational(base)
            if (fixedBase != null) return fixedBasePower(frame, fixedBase, exponent, domain)
            variablePowerBases += frame.line to base
            return variablePower(base, exponent, domain)
        }
        val fixedBase = rational(base)
        val negative = fixedExponent.signum() < 0
        val numerator = if (negative) -fixedExponent.num else fixedExponent.num
        if (fixedExponent.isZero || fixedBase == BigFraction.ONE) return NlExpressionValue.Number(ONE, domain)
        if (fixedBase?.isZero == true) {
            val guarded = if (negative) {
                if (exact) FALSE else numericalDomain(FALSE, domain)
            } else domain
            return NlExpressionValue.Number(ZERO, guarded)
        }
        if (fixedExponent.isInteger) {
            val raised = sourcePower(base, numerator)
            val defined = and(listOf(domain, raised.domain))
            return if (negative) divide(ONE, raised.expression, defined)
            else NlExpressionValue.Number(raised.expression, defined)
        }
        val evaluatedBase = fixedBase ?: constantRational(base)
        if (evaluatedBase != null && evaluatedBase.signum() < 0) {
            return NlExpressionValue.Number(ZERO, if (exact) FALSE else numericalDomain(FALSE, domain))
        }
        if (!exact) {
            if (fixedExponent.denominatorLongOrNull() == 2L) {
                val root = squareRoot(NlExpressionValue.Number(base, domain))
                val raised = sourcePower(root.expression, numerator)
                val defined = and(listOf(root.domain, raised.domain))
                return if (negative) divide(ONE, raised.expression, defined)
                else NlExpressionValue.Number(raised.expression, defined)
            }
            return variablePower(base, constant(fixedExponent), domain)
        }
        val raised = sourcePower(base, numerator)
        val root = functions.auxiliaryReal()
        val nonnegative = relation(root, PolynomialRelation.GE, ZERO)
        val baseDomain = relation(base, if (negative) PolynomialRelation.GT else PolynomialRelation.GE, ZERO)
        val rootPower = sourcePower(root, fixedExponent.den)
        val equality = if (negative) relation(product(listOf(rootPower.expression, raised.expression)),
            PolynomialRelation.EQ, ONE)
        else relation(rootPower.expression, PolynomialRelation.EQ, raised.expression)
        return NlExpressionValue.Number(
            root,
            and(listOf(domain, baseDomain, nonnegative, rootPower.domain, raised.domain, equality)),
        )
    }

    private fun fixedBasePower(
        frame: Frame,
        base: BigFraction,
        exponent: PolynomialExpression,
        domain: PolynomialRealFormula,
    ): NlExpressionValue.Number = when {
        base == BigFraction.ONE -> NlExpressionValue.Number(ONE, domain)
        base.signum() < 0 -> frame.line.error("NL powers with a negative base require a fixed integer exponent")
        base.isZero -> {
            val nonnegative = relation(exponent, PolynomialRelation.GE, ZERO)
            val zero = relation(exponent, PolynomialRelation.EQ, ZERO)
            val chosen = selectNumber(zero, ONE, ZERO, domain)
            val guarded = if (exact) and(listOf(chosen.domain, nonnegative))
            else numericalDomain(nonnegative, chosen.domain)
            NlExpressionValue.Number(chosen.expression, guarded)
        }
        else -> {
            val scale = naturalLogarithm(NlExpressionValue.Number(constant(base)))
            exponential(NlExpressionValue.Number(product(listOf(exponent, scale.expression)),
                and(listOf(domain, scale.domain))))
        }
    }

    private fun variablePower(
        base: PolynomialExpression,
        exponent: PolynomialExpression,
        domain: PolynomialRealFormula,
    ): NlExpressionValue.Number {
        val posBase = relation(base, PolynomialRelation.GT, ZERO)
        val zeroBase = relation(base, PolynomialRelation.EQ, ZERO)
        val nonnegExp = relation(exponent, PolynomialRelation.GE, ZERO)
        val valid = or(listOf(posBase, and(listOf(zeroBase, nonnegExp))))
        val safeBase = selectNumber(posBase, base, ONE, domain)
        val logged = naturalLogarithm(safeBase)
        val raised = exponential(NlExpressionValue.Number(product(listOf(exponent, logged.expression)), logged.domain))
        val zeroVal = selectNumber(relation(exponent, PolynomialRelation.EQ, ZERO), ONE, ZERO, raised.domain)
        val chosen = selectNumber(posBase, raised.expression, zeroVal.expression, zeroVal.domain)
        val guarded = if (exact) and(listOf(chosen.domain, valid)) else numericalDomain(valid, chosen.domain)
        return NlExpressionValue.Number(chosen.expression, guarded)
    }

    private fun sourcePower(
        base: PolynomialExpression,
        exponent: BigInt,
    ): NlExpressionValue.Number {
        fun node(value: PolynomialExpression, degree: Int): PolynomialExpression = when (degree) {
            0 -> ONE
            1 -> value
            else -> PolynomialExpression.Power(value, degree)
        }
        val digits = exponent.toString()
        digits.toIntOrNull()?.let { degree ->
            return NlExpressionValue.Number(node(base, degree))
        }
        if (!exact) {
            var value: PolynomialExpression = ONE
            for (digit in digits) {
                val tenPower = node(value, 10)
                val factor = node(base, digit.digitToInt())
                value = when {
                    tenPower === ONE -> factor
                    factor === ONE -> tenPower
                    else -> PolynomialExpression.Product(listOf(tenPower, factor))
                }
            }
            return NlExpressionValue.Number(value)
        }
        val links = ArrayList<PolynomialRealFormula>()
        fun linked(value: PolynomialExpression): PolynomialExpression.Variable = functions.auxiliaryReal().also {
            links += relation(it, PolynomialRelation.EQ, value)
        }
        val operand = if (base is PolynomialExpression.Variable || base is PolynomialExpression.Constant) base
        else linked(base)
        var accumulated: PolynomialExpression = ONE
        for (digit in digits) {
            val tenPower = node(accumulated, 10)
            val factor = node(operand, digit.digitToInt())
            val combined = when {
                tenPower === ONE -> factor
                factor === ONE -> tenPower
                else -> PolynomialExpression.Product(listOf(tenPower, factor))
            }
            accumulated = linked(combined)
        }
        return NlExpressionValue.Number(accumulated, and(links))
    }

    private fun divide(
        numerator: PolynomialExpression,
        denominator: PolynomialExpression,
        operandsDomain: PolynomialRealFormula,
    ): NlExpressionValue.Number {
        val divisor = constantRational(denominator)
        if (divisor != null) {
            if (!divisor.isZero) {
                return NlExpressionValue.Number(
                    product(listOf(numerator, constant(divisor.reciprocal()))), operandsDomain,
                )
            }
            if (exact) return NlExpressionValue.Number(ZERO, FALSE)
        }
        val nonzero = relation(denominator, PolynomialRelation.NE, ZERO)
        val result = functions.auxiliaryReal()
        val link = relation(product(listOf(denominator, result)), PolynomialRelation.EQ, numerator)
        // A selected expression needs both a nonzero denominator and a value for its private quotient.
        if (!exact) {
            val quotientDomain = and(listOf(nonzero, link))
            numericalDefinitions[quotientDomain] =
                NlNumericalDefinition.Quotient(result.id.index, numerator, denominator)
            return NlExpressionValue.Number(result, and(listOf(operandsDomain, quotientDomain)))
        }
        return NlExpressionValue.Number(result, and(listOf(operandsDomain, nonzero, link)))
    }

    private fun selectNumber(
        condition: PolynomialRealFormula,
        whenTrue: PolynomialExpression,
        whenFalse: PolynomialExpression,
        domain: PolynomialRealFormula,
    ): NlExpressionValue.Number {
        if (exact) return NlExpressionValue.Number(lowering.conditional(condition, whenTrue, whenFalse), domain)
        if (condition is PolynomialRealFormula.Constant) {
            return NlExpressionValue.Number(if (condition.value) whenTrue else whenFalse, domain)
        }
        val result = functions.auxiliaryReal()
        val link = PolynomialSelection(result.id, condition, whenTrue, whenFalse)
        numericalDefinitions[link] = NlNumericalDefinition.Selection(result.id.index, condition, whenTrue, whenFalse)
        return NlExpressionValue.Number(result, and(listOf(domain, link)))
    }

    private fun count(frame: Frame): NlExpressionValue.Number {
        val conditions = if (frame.opcode == 59) frame.values.map(LocatedValue::condition) else {
            val target = frame.values.first().number()
            frame.values.drop(1).map { relation(it.number(), PolynomialRelation.EQ, target) }
        }
        val selected = conditions.map { selectNumber(it, ONE, ZERO, TRUE) }
        return NlExpressionValue.Number(sum(selected.map { it.expression }),
            and(listOf(frame.eagerDomain()) + selected.map { it.domain }))
    }

    private fun squareRoot(operand: NlExpressionValue.Number): NlExpressionValue.Number {
        val argument = operand.expression
        val constantSign = constantRational(argument)?.signum()
        if (constantSign == 0) return NlExpressionValue.Number(ZERO, operand.domain)
        if (exact && constantSign != null && constantSign < 0) return NlExpressionValue.Number(ZERO, FALSE)
        val root = functions.auxiliaryReal()
        val sign = relation(root, PolynomialRelation.GE, ZERO)
        val link = relation(PolynomialExpression.Power(root, 2), PolynomialRelation.EQ, argument)
        if (!exact) {
            val rootDomain = and(listOf(sign, link))
            numericalDefinitions[rootDomain] = NlNumericalDefinition.PrincipalRoot(root.id.index, argument)
            return NlExpressionValue.Number(root, and(listOf(operand.domain, rootDomain)))
        }
        return NlExpressionValue.Number(root, and(listOf(operand.domain, sign, link)))
    }

    private fun exponential(operand: NlExpressionValue.Number): NlExpressionValue.Number {
        val argument = operand.expression
        if (exact) {
            return NlExpressionValue.Number(function(TranscendentalFunction.EXP, argument), operand.domain)
        }
        val result = functions.auxiliaryReal()
        val link = relation(result, PolynomialRelation.GT, ZERO)
        numericalDefinitions[link] = NlNumericalDefinition.Exponential(result.id.index, argument)
        return NlExpressionValue.Number(result, and(listOf(operand.domain, link)))
    }

    private fun twoArgumentArctangent(frame: Frame): NlExpressionValue.Number {
        val y = frame.values[0].numberValue()
        val x = frame.values[1].numberValue()
        val xZero = nlIsZero(x.expression, ::constantSignum)
        val yZero = nlIsZero(y.expression, ::constantSignum)
        val xNegative = if (yZero == FALSE) nlIsNegative(x.expression, ::constantSignum) else {
            x.signBit(::constantSignum) ?: frame.line.error("cannot determine the zero sign of the atan2 abscissa")
        }
        val yNegative = if (xNegative == FALSE) nlIsNegative(y.expression, ::constantSignum) else {
            y.signBit(::constantSignum) ?: frame.line.error("cannot determine the zero sign of the atan2 ordinate")
        }
        val domain = frame.eagerDomain()
        val negativeZero = nlAllSigns(listOf(y.negativeZero, not(xNegative)))
        if (!exact) {
            if (yZero == TRUE && xNegative == FALSE) return NlExpressionValue.Number(ZERO, domain, negativeZero)
            val result = functions.auxiliaryReal()
            val marker = relation(result, PolynomialRelation.NE, y.expression)
            numericalDefinitions[marker] = NlNumericalDefinition.Atan2(result.id.index, y.expression, x.expression,
                y.negativeZero, x.negativeZero)
            return NlExpressionValue.Number(result, and(listOf(domain, marker)), negativeZero)
        }
        fun withOrdinateSign(magnitude: PolynomialExpression) =
            lowering.conditional(yNegative, negate(magnitude), magnitude)

        fun signedAxisZero(): PolynomialExpression = if (xNegative == FALSE) ZERO
        else lowering.conditional(xNegative, withOrdinateSign(pi), ZERO)

        if (yZero == TRUE) return NlExpressionValue.Number(signedAxisZero(), domain, negativeZero)
        fun verticalAxis(): PolynomialExpression {
            val vertical = withOrdinateSign(product(listOf(HALF, pi)))
            return if (yZero == FALSE) vertical else lowering.conditional(yZero, signedAxisZero(), vertical)
        }

        if (xZero == TRUE) return NlExpressionValue.Number(verticalAxis(), domain, negativeZero)
        // The quotient is defined on a vertical axis too, where only the axis value is selected.
        val divisor = lowering.conditional(xZero, ONE, x.expression)
        val quotient = divide(y.expression, divisor, domain)
        val principal = function(TranscendentalFunction.ATAN, quotient.expression)
        val angle = if (xNegative == FALSE) principal else sum(listOf(principal, signedAxisZero()))
        val result = if (xZero == FALSE) angle else lowering.conditional(xZero, verticalAxis(), angle)
        return NlExpressionValue.Number(result, quotient.domain, negativeZero)
    }

    private fun tangent(operand: LocatedValue): NlExpressionValue.Number {
        val argument = operand.number()
        return divide(function(TranscendentalFunction.SIN, argument),
            function(TranscendentalFunction.COS, argument), operand.domain)
    }

    private fun circular(frame: Frame): NlExpressionValue.Number {
        val operand = frame.values.single().numberValue()
        if (exact) {
            val operation = when (frame.opcode) {
                38 -> return tangent(frame.values.single())
                41 -> TranscendentalFunction.SIN
                46 -> TranscendentalFunction.COS
                49 -> TranscendentalFunction.ATAN
                else -> return inverseCircular(frame)
            }
            return NlExpressionValue.Number(function(operation, operand.expression), operand.domain)
        }
        val operation = when (frame.opcode) {
            38 -> CircularFunction.TAN
            41 -> CircularFunction.SIN
            46 -> CircularFunction.COS
            49 -> CircularFunction.ATAN
            51 -> CircularFunction.ASIN
            else -> CircularFunction.ACOS
        }
        val result = functions.auxiliaryReal()
        val marker = relation(result, PolynomialRelation.NE, operand.expression)
        numericalDefinitions[marker] = NlNumericalDefinition.Circular(result.id.index, operation, operand.expression)
        return NlExpressionValue.Number(result, and(listOf(operand.domain, marker)))
    }

    private fun hyperbolic(frame: Frame): NlExpressionValue.Number {
        val operand = frame.values.single().numberValue()
        if (!exact) {
            val fn = if (frame.opcode == 40) SourceElementaryFunction.SINH else SourceElementaryFunction.COSH
            return numericalElementary(fn, operand)
        }
        val direct = exponential(operand)
        val reflected = exponential(NlExpressionValue.Number(negate(operand.expression), operand.domain))
        val second = if (frame.opcode == 40) negate(reflected.expression) else reflected.expression
        return NlExpressionValue.Number(product(listOf(HALF, sum(listOf(direct.expression, second)))),
            and(listOf(direct.domain, reflected.domain)))
    }

    private fun hyperbolicTangent(located: LocatedValue): NlExpressionValue.Number {
        val operand = located.numberValue()
        if (!exact) return numericalElementary(SourceElementaryFunction.TANH, operand)
        val two = constant(BigFraction.ofLong(2L))
        val doubled = product(listOf(two, operand.expression))
        val exponential = function(TranscendentalFunction.EXP, doubled)
        return divide(sum(listOf(exponential, negate(ONE))), sum(listOf(exponential, ONE)), operand.domain)
    }

    private fun inverseCircular(frame: Frame): NlExpressionValue.Number {
        val operand = frame.values.single().numberValue()
        val argument = operand.expression
        val valid = and(listOf(relation(argument, PolynomialRelation.GE, negate(ONE)),
            relation(argument, PolynomialRelation.LE, ONE)))
        val safe = lowering.conditional(valid, argument, ZERO)
        val operation = if (frame.opcode == 51) TranscendentalFunction.ASIN else TranscendentalFunction.ACOS
        return NlExpressionValue.Number(function(operation, safe), and(listOf(operand.domain, valid)))
    }

    private fun inverseHyperbolic(frame: Frame): NlExpressionValue.Number {
        val operand = frame.values.single().numberValue()
        val argument = operand.expression
        if (frame.opcode == 47) {
            val numerator = sum(listOf(ONE, argument))
            val divisor = sum(listOf(ONE, negate(argument)))
            if (!exact) {
                val value = constantRational(argument)
                if (value != null && (value <= BigFraction.MINUS_ONE || value >= BigFraction.ONE)) {
                    return NlExpressionValue.Number(ZERO, numericalDomain(FALSE, operand.domain))
                }
                val left = logarithm(NlExpressionValue.Number(numerator, operand.domain))
                val right = logarithm(NlExpressionValue.Number(divisor, operand.domain))
                val difference = sum(listOf(left.expression, negate(right.expression)))
                val domain = and(listOf(left.domain, right.domain))
                return NlExpressionValue.Number(product(listOf(HALF, difference)), domain)
            }
            val domain = and(listOf(operand.domain, relation(numerator, PolynomialRelation.GT, ZERO),
                relation(divisor, PolynomialRelation.GT, ZERO)))
            val value = logarithm(divide(numerator, divisor, domain))
            val result = product(listOf(HALF, value.expression))
            recordObjectiveOrder(result, argument)
            return NlExpressionValue.Number(result, value.domain)
        }
        val acosh = frame.opcode == 52
        if (!exact) return if (acosh) numericalInverseHyperbolicCosine(operand)
        else numericalInverseHyperbolicSine(operand)
        val radicand = sum(listOf(PolynomialExpression.Power(argument, 2), if (acosh) negate(ONE) else ONE))
        val domain = if (acosh) and(listOf(operand.domain, relation(argument, PolynomialRelation.GE, ONE)))
        else operand.domain
        val root = squareRoot(NlExpressionValue.Number(radicand, domain))
        val value = logarithm(NlExpressionValue.Number(sum(listOf(argument, root.expression)), root.domain))
        if (!acosh) recordObjectiveOrder(value.expression, argument)
        return value
    }

    private fun numericalInverseHyperbolicSine(operand: NlExpressionValue.Number): NlExpressionValue.Number =
        numericalElementary(SourceElementaryFunction.ASINH, operand)

    // Factoring the scaled radicand keeps it finite and includes the endpoint one.
    private fun numericalInverseHyperbolicCosine(operand: NlExpressionValue.Number): NlExpressionValue.Number {
        val argument = operand.expression
        val valid = constantRational(argument)?.let { PolynomialRealFormula.Constant(it >= BigFraction.ONE) }
            ?: relation(argument, PolynomialRelation.GE, ONE)
        val domain = numericalDomain(valid, operand.domain)
        if (valid == FALSE) return NlExpressionValue.Number(ZERO, domain)
        return numericalElementary(SourceElementaryFunction.ACOSH, NlExpressionValue.Number(argument, domain))
    }

    private fun numericalElementary(
        fn: SourceElementaryFunction,
        operand: NlExpressionValue.Number,
    ): NlExpressionValue.Number {
        val result = functions.auxiliaryReal()
        val link = relation(result, PolynomialRelation.EQ, operand.expression)
        numericalDefinitions[link] = NlNumericalDefinition.Elementary(result.id.index, fn, operand.expression)
        return NlExpressionValue.Number(result, and(listOf(operand.domain, link)))
    }

    private fun numericalDomain(
        condition: PolynomialRealFormula,
        domain: PolynomialRealFormula,
    ): PolynomialRealFormula {
        if (condition == TRUE) return domain
        val coordinate = functions.auxiliaryReal()
        val marker = relation(coordinate, PolynomialRelation.GE, ZERO)
        numericalDefinitions[marker] = NlNumericalDefinition.Domain(coordinate.id.index, condition)
        return and(listOf(domain, marker))
    }

    private fun logistic(frame: Frame): NlExpressionValue.Number {
        val operand = frame.values.single().numberValue()
        if (!exact) return numericalElementary(SourceElementaryFunction.LOGISTIC, operand)
        return NlExpressionValue.Number(function(TranscendentalFunction.LOGISTIC, operand.expression), operand.domain)
    }

    private fun logarithm(operand: NlExpressionValue.Number, baseTen: Boolean = false): NlExpressionValue.Number {
        val natural = naturalLogarithm(operand)
        if (!baseTen) return natural
        val base = naturalLogarithm(NlExpressionValue.Number(constant(BigFraction.ofLong(10L))))
        return divide(natural.expression, base.expression, and(listOf(natural.domain, base.domain)))
    }

    private fun naturalLogarithm(operand: NlExpressionValue.Number): NlExpressionValue.Number {
        val argument = operand.expression
        if (!exact) {
            val result = functions.auxiliaryReal()
            val link = relation(result, PolynomialRelation.LT, argument)
            numericalDefinitions[link] = NlNumericalDefinition.Logarithm(result.id.index, argument)
            return NlExpressionValue.Number(result, and(listOf(operand.domain, link)))
        }
        val positive = constantRational(argument)?.let { PolynomialRealFormula.Constant(it.signum() > 0) }
            ?: relation(argument, PolynomialRelation.GT, ZERO)
        // A dormant graph node must leave all constraints on its operands to their active consumers.
        val safeArgument = lowering.conditional(positive, argument, ONE)
        val log = function(TranscendentalFunction.LOG, safeArgument)
        return NlExpressionValue.Number(log, and(listOf(operand.domain, positive)))
    }

    private fun piecewise(frame: Frame): NlExpressionValue.Number {
        val input = frame.values.last().number() as? PolynomialExpression.Variable
            ?: frame.line.error("NL piecewise-linear terms require a variable operand")
        fun coefficient(index: Int): BigFraction = constantRational(frame.values[index].number())
            ?: frame.line.error("NL slopes and breakpoints must be constant")
        var previousSlope = coefficient(0)
        var previousBreak: BigFraction? = null
        val terms = ArrayList<PolynomialExpression>()
        val domains = arrayListOf(frame.eagerDomain())
        terms += product(listOf(constant(previousSlope), input))
        for (index in 1 until frame.values.lastIndex step 2) {
            val breakpoint = coefficient(index)
            if (previousBreak != null && breakpoint < previousBreak) {
                frame.line.error("NL breakpoints must be nondecreasing")
            }
            val slope = coefficient(index + 1)
            val difference = sum(listOf(input, constant(breakpoint.negated())))
            val hinge = extremum(listOf(difference, ZERO), TRUE, maximum = true)
            domains += hinge.domain
            val atZero = if (breakpoint.signum() < 0) breakpoint.negated() else BigFraction.ZERO
            val offset = sum(listOf(hinge.expression, constant(atZero.negated())))
            terms += product(listOf(constant(slope - previousSlope), offset))
            previousSlope = slope
            previousBreak = breakpoint
        }
        return NlExpressionValue.Number(sum(terms), and(domains))
    }

    private fun extremum(frame: Frame): NlExpressionValue.Number {
        val arguments = frame.values.map(LocatedValue::number)
        val operands = when (frame.opcode) {
            6 -> listOf(sum(listOf(arguments[0], negate(arguments[1]))), ZERO)
            15 -> listOf(arguments.single(), negate(arguments.single()))
            else -> arguments
        }
        return extremum(operands, frame.eagerDomain(), maximum = frame.opcode != 11)
    }

    private fun extremum(
        operands: List<PolynomialExpression>,
        domain: PolynomialRealFormula,
        maximum: Boolean,
    ): NlExpressionValue.Number {
        if (exact || operands.size == 1) {
            val value = operands.reduce { left, right -> conditionalExtremum(left, right, maximum) }
            return NlExpressionValue.Number(value, domain)
        }
        val result = functions.auxiliaryReal()
        val link = relation(result, if (maximum) PolynomialRelation.GE else PolynomialRelation.LE, operands.first())
        numericalDefinitions[link] = NlNumericalDefinition.Extremum(result.id.index, operands, maximum)
        return NlExpressionValue.Number(result, and(listOf(domain, link)))
    }

    private fun conditionalExtremum(
        left: PolynomialExpression,
        right: PolynomialExpression,
        maximum: Boolean,
    ): PolynomialExpression = lowering.conditional(
        relation(left, if (maximum) PolynomialRelation.GE else PolynomialRelation.LE, right), left, right,
    )

    private fun function(op: TranscendentalFunction, value: PolynomialExpression): PolynomialExpression {
        hasNativeFunctions = true
        return functions.function(op, value)
    }

    private fun choose(
        condition: PolynomialRealFormula,
        whenTrue: PolynomialRealFormula,
        whenFalse: PolynomialRealFormula,
    ): PolynomialRealFormula = if (whenTrue == whenFalse) whenTrue
    else if (exact && hasNativeFunctions) functions.conditional(condition, whenTrue, whenFalse)
    else conditional(condition, whenTrue, whenFalse)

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
            20, 71 -> logicalSequence(frame.values, conjunction = false)
            21, 70 -> logicalSequence(frame.values, conjunction = true)
            34 -> not(condition(0))
            72 -> choose(condition(0), condition(1), condition(2))
            73 -> equivalent(condition(0), condition(1))
            62, 63, 66, 67, 68, 69 -> countComparison(frame)
            74, 75 -> {
                val values = frame.values.map(LocatedValue::number)
                val distinct = when (values.size) {
                    0, 1 -> TRUE
                    else -> PolynomialDistinct(values)
                }
                if (frame.opcode == 74) distinct else not(distinct)
            }

            else -> frame.line.error("unsupported logical NL operation ${frame.opcode}")
        }
    }

    private fun logicalDomain(frame: Frame): PolynomialRealFormula = when (frame.opcode) {
        20, 21, 70, 71 -> frame.shortCircuitDomain(conjunction = frame.opcode == 21 || frame.opcode == 70)
        72 -> frame.conditionalDomain()
        else -> frame.eagerDomain()
    }

    private fun logicalSequence(operands: List<LocatedValue>, conjunction: Boolean): PolynomialRealFormula {
        val conditions = operands.map(LocatedValue::condition)
        if (!exact || !hasNativeFunctions) return if (conjunction) and(conditions) else or(conditions)
        val identity: PolynomialRealFormula = if (conjunction) TRUE else FALSE
        return conditions.foldRight(identity) { first, rest ->
            if (conjunction) choose(first, rest, FALSE) else choose(first, TRUE, rest)
        }
    }

    private fun Frame.shortCircuitDomain(conjunction: Boolean): PolynomialRealFormula =
        values.foldRight<LocatedValue, PolynomialRealFormula>(TRUE) { first, rest ->
            val stop = if (conjunction) not(first.condition()) else first.condition()
            val right = domainSelection(stop, TRUE, rest)
            and(listOf(first.domain, right))
        }

    private fun Frame.conditionalDomain(): PolynomialRealFormula {
        val (test, whenTrue, whenFalse) = values
        val selected = domainSelection(test.condition(), whenTrue.domain, whenFalse.domain)
        return and(listOf(test.domain, selected))
    }

    private fun domainSelection(
        condition: PolynomialRealFormula,
        whenTrue: PolynomialRealFormula,
        whenFalse: PolynomialRealFormula,
    ): PolynomialRealFormula {
        if (exact) return choose(condition, whenTrue, whenFalse)
        if (condition is PolynomialRealFormula.Constant) return if (condition.value) whenTrue else whenFalse
        if (whenTrue == whenFalse) return whenTrue
        if (hasTotalDefinitions(whenTrue) && hasTotalDefinitions(whenFalse)) return and(listOf(whenTrue, whenFalse))
        val domain = PolynomialRealFormula.Or(listOf(
            PolynomialRealFormula.And(listOf(condition, whenTrue)),
            PolynomialRealFormula.And(listOf(not(condition), whenFalse)),
        ))
        numericalDomainBranches[domain] = NlDomainBranches(condition, whenTrue, whenFalse)
        return domain
    }

    private fun hasTotalDefinitions(domain: PolynomialRealFormula): Boolean {
        val remaining = ArrayDeque<Pair<PolynomialRealFormula, Boolean>>()
        remaining.addLast(domain to false)
        while (remaining.isNotEmpty()) {
            val (node, ready) = remaining.removeLast()
            if (node in totalDomains) continue
            val definition = numericalDefinitions[node]
            if (node is PolynomialRealFormula.And && definition == null && !ready) {
                remaining.addLast(node to true)
                for (operand in node.operands) remaining.addLast(operand to false)
                continue
            }
            totalDomains[node] = when {
                node == TRUE || definition is NlNumericalDefinition.Selection ||
                    definition is NlNumericalDefinition.Extremum -> true
                node is PolynomialRealFormula.And && definition == null -> node.operands.all(totalDomains::getValue)
                else -> false
            }
        }
        return totalDomains.getValue(domain)
    }

    private fun Frame.eagerDomain(): PolynomialRealFormula = and(values.map(LocatedValue::domain))

    private fun countComparison(frame: Frame): PolynomialRealFormula {
        val comparison = when (frame.opcode) {
            62 -> PolynomialRelation.GE
            63 -> PolynomialRelation.LE
            67 -> PolynomialRelation.LT
            68 -> PolynomialRelation.GT
            else -> PolynomialRelation.EQ
        }
        val formula = relation(frame.values[1].countExpression(), comparison, frame.values[0].number())
        return if (frame.opcode == 69) not(formula) else formula
    }
}

internal data class NlDomainBranches(
    val condition: PolynomialRealFormula,
    val whenTrue: PolynomialRealFormula,
    val whenFalse: PolynomialRealFormula,
)

internal sealed interface NlExpressionValue {
    val domain: PolynomialRealFormula

    data class Number(
        val expression: PolynomialExpression,
        override val domain: PolynomialRealFormula = TRUE,
        // Null means the sign at zero cannot be encoded for a consumer that distinguishes it.
        val negativeZero: PolynomialRealFormula? = FALSE,
    ) : NlExpressionValue

    data class Condition(val formula: PolynomialRealFormula, override val domain: PolynomialRealFormula) :
        NlExpressionValue
}

private class LocatedValue(private val line: NlLine, private val value: NlExpressionValue) {
    val domain: PolynomialRealFormula get() = value.domain

    fun number(): PolynomialExpression = numberValue().expression

    fun numberValue(): NlExpressionValue.Number = value as? NlExpressionValue.Number
        ?: line.error("expected a numeric NL expression")

    fun countExpression(): PolynomialExpression {
        if (line.tag != 'o' || line.fields.first().substring(1).toIntOrNull() != 59) {
            line.error("expected an NL count expression")
        }
        return number()
    }

    fun condition(): PolynomialRealFormula = when (value) {
        is NlExpressionValue.Condition -> value.formula
        is NlExpressionValue.Number -> not(relation(value.expression, PolynomialRelation.EQ, ZERO))
    }
}

private val TRUE = PolynomialRealFormula.Constant(true)
private val FALSE = PolynomialRealFormula.Constant(false)
private val ZERO = constant(BigFraction.ZERO)
private val ONE = constant(BigFraction.ONE)
private val HALF = constant(BigFraction.ofLong(2L).reciprocal())
