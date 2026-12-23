package com.eignex.klause.arithmetic.real

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealNodeIdentity
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.inverseCircularZeroArgument
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.shr

internal class RealCertificationUnavailable : RuntimeException()
internal class RealDomainInvalid : RuntimeException()

internal class ExactRealArithmetic(
    val transcendental: TranscendentalArithmetic,
    val algebraic: AlgebraicArithmetic,
    private val maximumComparisonTerms: Int = 32,
    private val compactExponentialSquaring: Boolean = false,
) {
    fun rational(value: BigFraction): ExactRealValue = scalar(algebraic.rational(value))
    fun scalar(value: AlgebraicReal): ExactRealValue = ExactRealValue(ExactRealExpression.Algebraic(value))
    fun pi(): ExactRealValue = ExactRealValue(ExactRealExpression.Pi)

    fun certify(value: ExactRealValue): ExactRealValue {
        if (value.certified) return value
        val computed = HashMap<ExactRealNodeIdentity, ExactRealValue>()
        val work = ArrayDeque<Pair<ExactRealExpression, Boolean>>()
        work.addLast(value.expression to false)
        while (work.isNotEmpty()) {
            transcendental.step()
            val (node, combine) = work.removeLast()
            val key = ExactRealNodeIdentity(node)
            if (key in computed) continue
            val children = children(node)
            if (!combine && children.isNotEmpty()) {
                work.addLast(node to true)
                children.asReversed().forEach { work.addLast(it to false) }
                continue
            }
            computed[key] = when (node) {
                is ExactRealExpression.Algebraic -> scalar(node.value)
                is ExactRealExpression.Root -> {
                    val roots = algebraic.roots(node.definingPolynomial)
                    if (node.rootIndex > roots.size) throw RealDomainInvalid()
                    scalar(roots[node.rootIndex - 1])
                }
                ExactRealExpression.Pi -> pi()
                is ExactRealExpression.Function ->
                    function(node.function, computed.getValue(ExactRealNodeIdentity(node.argument)))
                is ExactRealExpression.Sum -> add(children.map { computed.getValue(ExactRealNodeIdentity(it)) })
                is ExactRealExpression.Product ->
                    multiply(children.map { computed.getValue(ExactRealNodeIdentity(it)) })
                is ExactRealExpression.Power ->
                    power(computed.getValue(ExactRealNodeIdentity(node.base)), node.exponent)
            }
        }
        return computed.getValue(ExactRealNodeIdentity(value.expression))
    }

    fun function(function: ExactRealFunction, argument: ExactRealValue): ExactRealValue {
        transcendental.step()
        val node = argument.expression
        if (function == ExactRealFunction.LOG) {
            if (node is ExactRealExpression.Function && node.function == ExactRealFunction.EXP) {
                return ExactRealValue(node.argument)
            }
            val positive = compare(argument, rational(BigFraction.ZERO)) ?: throw RealCertificationUnavailable()
            if (positive <= 0) throw RealDomainInvalid()
            if (argument.rational == BigFraction.ONE) return rational(BigFraction.ZERO)
        }
        if (function == ExactRealFunction.EXP && node is ExactRealExpression.Function &&
            node.function == ExactRealFunction.LOG
        ) return ExactRealValue(node.argument)
        if (function == ExactRealFunction.LOGISTIC && node is ExactRealExpression.Function &&
            node.function == ExactRealFunction.LOG
        ) {
            val odds = ExactRealValue(node.argument).rational
            if (odds != null) return rational(transcendental.divide(odds, transcendental.add(BigFraction.ONE, odds)))
        }
        if (function == ExactRealFunction.EXP) {
            integerLogMultiple(node)?.let { (base, exponent) ->
                var remaining = exponent.num
                var factor = base
                var result = BigFraction.ONE
                while (remaining > BIG_ZERO) {
                    transcendental.step()
                    if (remaining.remainderOf(BIG_TWO) == BIG_ONE) result = transcendental.multiply(result, factor)
                    remaining = remaining shr 1
                    if (remaining > BIG_ZERO) factor = transcendental.multiply(factor, factor)
                }
                return rational(result)
            }
        }
        if (function == ExactRealFunction.ASIN || function == ExactRealFunction.ACOS) {
            checkUnitDomain(argument)
        }
        if (node is ExactRealExpression.Function &&
            ((function == ExactRealFunction.SIN && node.function == ExactRealFunction.ASIN) ||
                (function == ExactRealFunction.COS && node.function == ExactRealFunction.ACOS))
        ) return ExactRealValue(node.argument)
        val point = argument.rational
        if (point != null && point == function.inverseCircularZeroArgument) {
            return rational(BigFraction.ZERO)
        }
        if (point?.isZero == true) {
            when (function) {
                ExactRealFunction.SIN -> return rational(BigFraction.ZERO)
                ExactRealFunction.EXP, ExactRealFunction.COS -> return rational(BigFraction.ONE)
                ExactRealFunction.LOGISTIC ->
                    return rational(transcendental.divide(BigFraction.ONE, BigFraction.ofLong(2)))
                else -> Unit
            }
        }
        if (function == ExactRealFunction.SIN || function == ExactRealFunction.COS) {
            piMultiple(node)?.let { multiplier ->
                val twice = transcendental.multiply(multiplier, BigFraction.ofLong(2))
                if (twice.isInteger) {
                    val quadrant = twice.num.toString().let { integer ->
                        // The residue stays small even for arbitrary-width period counts.
                        var residue = 0
                        for (digit in integer.removePrefix("-")) {
                            transcendental.step()
                            residue = (10 * residue + (digit - '0')) % 4
                        }
                        if (integer.startsWith("-")) (4 - residue) % 4 else residue
                    }
                    val value = if (function == ExactRealFunction.SIN) {
                        when (quadrant) {
                            1 -> 1L
                            3 -> -1L
                            else -> 0L
                        }
                    } else when (quadrant) {
                        0 -> 1L
                        2 -> -1L
                        else -> 0L
                    }
                    return rational(BigFraction.ofLong(value))
                }
            }
        }
        return ExactRealValue(ExactRealExpression.Function(function, node))
    }

    private fun checkUnitDomain(argument: ExactRealValue) {
        val lower = compare(argument, rational(BigFraction.MINUS_ONE))
        val upper = compare(argument, rational(BigFraction.ONE))
        if (lower?.let { it < 0 } == true || upper?.let { it > 0 } == true) throw RealDomainInvalid()
        if (lower == null || upper == null) throw RealCertificationUnavailable()
    }

    fun add(values: List<ExactRealValue>): ExactRealValue {
        val operands = ArrayList<ExactRealExpression>()
        var constant = algebraic.rational(BigFraction.ZERO)
        for (value in values) {
            transcendental.step()
            val nodes = (value.expression as? ExactRealExpression.Sum)?.operands ?: listOf(value.expression)
            for (node in nodes) {
                if (node is ExactRealExpression.Algebraic) constant = algebraic.add(constant, node.value)
                else operands.add(node)
            }
        }
        var index = 0
        while (index < operands.size) {
            transcendental.step()
            val first = signed(operands[index])
            val opposite = (index + 1 until operands.size).firstOrNull { other ->
                val second = signed(operands[other])
                first.first + second.first == BigFraction.ZERO && same(first.second, second.second)
            }
            if (opposite != null) {
                operands.removeAt(opposite)
                operands.removeAt(index)
            } else index++
        }
        index = 0
        while (index < operands.size) {
            val first = trigSquare(operands[index])
            val mate = if (first == null) null else (index + 1 until operands.size).firstOrNull { other ->
                val second = trigSquare(operands[other])
                second != null && first.function != second.function && same(first.argument, second.argument)
            }
            if (mate != null) {
                operands.removeAt(mate)
                operands.removeAt(index)
                constant = algebraic.add(constant, algebraic.rational(BigFraction.ONE))
            } else index++
        }
        if (algebraic.sign(constant) != 0 || operands.isEmpty()) operands.add(ExactRealExpression.Algebraic(constant))
        return ExactRealValue(if (operands.size == 1) operands.single() else ExactRealExpression.Sum(operands))
    }

    fun multiply(values: List<ExactRealValue>): ExactRealValue {
        val operands = ArrayList<ExactRealExpression>()
        var constant = algebraic.rational(BigFraction.ONE)
        for (value in values) {
            transcendental.step()
            val nodes = (value.expression as? ExactRealExpression.Product)?.operands ?: listOf(value.expression)
            for (node in nodes) {
                if (node is ExactRealExpression.Algebraic) constant = algebraic.multiply(constant, node.value)
                else operands.add(node)
            }
        }
        if (algebraic.sign(constant) == 0) return scalar(constant)
        if (algebraic.compare(constant, algebraic.rational(BigFraction.ONE)) != 0 || operands.isEmpty()) {
            operands.add(0, ExactRealExpression.Algebraic(constant))
        }
        return ExactRealValue(if (operands.size == 1) operands.single() else ExactRealExpression.Product(operands))
    }

    fun power(value: ExactRealValue, exponent: Int): ExactRealValue {
        require(exponent >= 0)
        transcendental.step()
        if (exponent == 0) return rational(BigFraction.ONE)
        if (exponent == 1) return value
        value.algebraic?.let { return scalar(algebraic.power(it, exponent)) }
        return ExactRealValue(ExactRealExpression.Power(value.expression, exponent))
    }

    fun negate(value: ExactRealValue): ExactRealValue = multiply(listOf(rational(BigFraction.MINUS_ONE), value))

    fun logisticArgument(value: BigFraction): ExactRealValue? {
        if (value.signum() <= 0 || value >= BigFraction.ONE) return null
        val odds = transcendental.divide(value, transcendental.add(BigFraction.ONE, value.negated()))
        return function(ExactRealFunction.LOG, rational(odds))
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun compare(left: ExactRealValue, right: ExactRealValue, maximumTerms: Int = maximumComparisonTerms): Int? {
        transcendental.step()
        var currentLeft = if (left.certified) left else certify(left)
        var currentRight = if (right.certified) right else certify(right)
        while (true) {
            if (same(currentLeft.expression, currentRight.expression)) return 0
            val first = currentLeft.expression as? ExactRealExpression.Function
            val second = currentRight.expression as? ExactRealExpression.Function
            if (first != null && second != null && first.function == second.function) {
                when (first.function) {
                    ExactRealFunction.EXP, ExactRealFunction.LOG, ExactRealFunction.ATAN, ExactRealFunction.ASIN,
                    ExactRealFunction.LOGISTIC,
                    -> {
                        transcendental.step()
                        currentLeft = ExactRealValue(first.argument)
                        currentRight = ExactRealValue(second.argument)
                        continue
                    }
                    ExactRealFunction.ACOS -> {
                        transcendental.step()
                        currentLeft = ExactRealValue(second.argument)
                        currentRight = ExactRealValue(first.argument)
                        continue
                    }
                    ExactRealFunction.SIN, ExactRealFunction.COS -> Unit
                }
            }
            val rightRational = currentRight.rational
            if (first != null && rightRational != null) {
                if (rightRational.isZero) {
                    val zeroArg = first.function.inverseCircularZeroArgument
                    if (zeroArg != null) {
                        transcendental.step()
                        if (first.function == ExactRealFunction.ACOS) {
                            currentLeft = rational(zeroArg)
                            currentRight = ExactRealValue(first.argument)
                        } else {
                            currentLeft = ExactRealValue(first.argument)
                            currentRight = rational(zeroArg)
                        }
                        continue
                    }
                }
                if (first.function == ExactRealFunction.LOGISTIC) {
                    if (rightRational.signum() <= 0) return 1
                    if (rightRational >= BigFraction.ONE) return -1
                    transcendental.step()
                    currentLeft = ExactRealValue(first.argument)
                    currentRight = requireNotNull(logisticArgument(rightRational))
                    continue
                }
            }
            val leftRational = currentLeft.rational
            if (second != null && leftRational != null) {
                if (leftRational.isZero) {
                    val zeroArg = second.function.inverseCircularZeroArgument
                    if (zeroArg != null) {
                        transcendental.step()
                        if (second.function == ExactRealFunction.ACOS) {
                            currentLeft = ExactRealValue(second.argument)
                            currentRight = rational(zeroArg)
                        } else {
                            currentLeft = rational(zeroArg)
                            currentRight = ExactRealValue(second.argument)
                        }
                        continue
                    }
                }
                if (second.function == ExactRealFunction.LOGISTIC) {
                    if (leftRational.signum() <= 0) return -1
                    if (leftRational >= BigFraction.ONE) return 1
                    transcendental.step()
                    currentLeft = requireNotNull(logisticArgument(leftRational))
                    currentRight = ExactRealValue(second.argument)
                    continue
                }
            }
            break
        }
        if (currentLeft.algebraic != null && currentRight.algebraic != null) {
            return algebraic.compare(requireNotNull(currentLeft.algebraic), requireNotNull(currentRight.algebraic))
        }
        val first = currentLeft.expression as? ExactRealExpression.Function
        val second = currentRight.expression as? ExactRealExpression.Function
        if (first?.function == ExactRealFunction.EXP && currentRight.rational?.signum()?.let { it <= 0 } == true) {
            return 1
        }
        if (second?.function == ExactRealFunction.EXP && currentLeft.rational?.signum()?.let { it <= 0 } == true) {
            return -1
        }
        val difference = add(listOf(currentLeft, negate(currentRight)))
        difference.algebraic?.let { return algebraic.sign(it) }
        var terms = 4
        while (terms <= maximumTerms) {
            val interval = try {
                enclose(difference, terms)
            } catch (_: RealCertificationUnavailable) {
                null
            }
            if (interval != null) {
                if (interval.lower.signum() > 0) return 1
                if (interval.upper.signum() < 0) return -1
                if (interval.isPoint && interval.lower.isZero) return 0
            }
            if (terms > maximumTerms / 2) break
            terms *= 2
        }
        return null
    }

    fun enclose(value: ExactRealValue, terms: Int): RationalEnclosure {
        val certifiedValue = if (value.certified) value else certify(value)
        val computed = HashMap<ExactRealNodeIdentity, RationalEnclosure>()
        val work = ArrayDeque<Pair<ExactRealExpression, Boolean>>()
        work.addLast(certifiedValue.expression to false)
        while (work.isNotEmpty()) {
            transcendental.step()
            val (node, combine) = work.removeLast()
            val key = ExactRealNodeIdentity(node)
            if (key in computed) continue
            val children = children(node)
            if (!combine && children.isNotEmpty()) {
                work.addLast(node to true)
                children.asReversed().forEach { work.addLast(it to false) }
                continue
            }
            computed[key] = when (node) {
                is ExactRealExpression.Algebraic -> {
                    var refined = node.value
                    repeat(terms) { if (refined.rational == null) refined = algebraic.refine(refined) }
                    RationalEnclosure(refined.lowerBound, refined.upperBound)
                }
                is ExactRealExpression.Root -> {
                    val roots = algebraic.roots(node.definingPolynomial)
                    if (node.rootIndex > roots.size) throw RealDomainInvalid()
                    var refined = roots[node.rootIndex - 1]
                    repeat(terms) { if (refined.rational == null) refined = algebraic.refine(refined) }
                    RationalEnclosure(refined.lowerBound, refined.upperBound)
                }
                ExactRealExpression.Pi -> transcendental.pi(terms)
                is ExactRealExpression.Function -> {
                    val captured = computed.getValue(ExactRealNodeIdentity(node.argument))
                    val argument = if (node.argument is ExactRealExpression.Algebraic) captured
                    else captured.compactArgument(terms)
                    when (node.function) {
                        ExactRealFunction.EXP -> if (compactExponentialSquaring) {
                            transcendental.exp(argument, terms) { it.compactArgument(terms) }
                        } else transcendental.exp(argument, terms)
                        ExactRealFunction.LOG -> {
                            if (argument.lower.signum() <= 0) throw RealCertificationUnavailable()
                            transcendental.log(argument, terms)
                        }
                        ExactRealFunction.SIN -> transcendental.sin(argument, terms)
                        ExactRealFunction.COS -> transcendental.cos(argument, terms)
                        ExactRealFunction.ATAN -> transcendental.atan(argument, terms)
                        ExactRealFunction.ASIN -> transcendental.asin(argument.unitArgument(), terms)
                        ExactRealFunction.ACOS -> transcendental.acos(argument.unitArgument(), terms)
                        ExactRealFunction.LOGISTIC -> transcendental.logistic(argument, terms) {
                            it.compactArgument(terms)
                        }
                    }
                }
                is ExactRealExpression.Sum -> children.fold(RationalEnclosure.point(BigFraction.ZERO)) { sum, child ->
                    transcendental.add(sum, computed.getValue(ExactRealNodeIdentity(child)))
                }
                is ExactRealExpression.Product -> children.fold(
                    RationalEnclosure.point(BigFraction.ONE),
                ) { product, child ->
                    transcendental.multiply(product, computed.getValue(ExactRealNodeIdentity(child)))
                }
                is ExactRealExpression.Power ->
                    transcendental.power(computed.getValue(ExactRealNodeIdentity(node.base)), node.exponent)
            }
        }
        return computed.getValue(ExactRealNodeIdentity(certifiedValue.expression))
    }

    // Outward dyadics keep a composed series from raising an earlier series' large denominators to new powers.
    private fun RationalEnclosure.compactArgument(terms: Int): RationalEnclosure {
        val precision = 3L * terms + 20L
        fun round(value: BigFraction, upper: Boolean): BigFraction {
            val numeratorBits = value.numeratorBitLength()
            val denominatorBits = value.denominatorBitLength()
            if (value.isZero || denominatorBits <= precision) return value
            val shift = precision + denominatorBits - numeratorBits
            val grid = transcendental.dyadicGrid(shift)
            val scaled = transcendental.multiply(value, grid)
            val rounded = if (upper) scaled.ceil() else scaled.floor()
            return transcendental.divide(rounded, grid)
        }
        return try {
            RationalEnclosure(round(lower, upper = false), round(upper, upper = true))
        } catch (_: TranscendentalResourceLimit) {
            this
        }
    }

    // The source operator checks this domain before storing an authoritative expression.
    private fun RationalEnclosure.unitArgument(): RationalEnclosure {
        if (lower > BigFraction.ONE || upper < BigFraction.MINUS_ONE) throw RealCertificationUnavailable()
        return RationalEnclosure(if (lower >= BigFraction.MINUS_ONE) lower else BigFraction.MINUS_ONE,
            if (upper <= BigFraction.ONE) upper else BigFraction.ONE)
    }

    private fun children(value: ExactRealExpression): List<ExactRealExpression> = when (value) {
        is ExactRealExpression.Function -> listOf(value.argument)
        is ExactRealExpression.Sum -> value.operands
        is ExactRealExpression.Product -> value.operands
        is ExactRealExpression.Power -> listOf(value.base)
        else -> emptyList()
    }

    private fun same(left: ExactRealExpression, right: ExactRealExpression): Boolean {
        val pending = ArrayDeque<Pair<ExactRealExpression, ExactRealExpression>>()
        pending.addLast(left to right)
        while (pending.isNotEmpty()) {
            transcendental.step()
            val (first, second) = pending.removeLast()
            if (first === second) continue
            when (first) {
                is ExactRealExpression.Algebraic -> {
                    if (second !is ExactRealExpression.Algebraic || algebraic.compare(first.value, second.value) != 0) {
                        return false
                    }
                }
                is ExactRealExpression.Root -> {
                    if (second !is ExactRealExpression.Root || first.rootIndex != second.rootIndex ||
                        first.definingPolynomial != second.definingPolynomial
                    ) {
                        return false
                    }
                }
                ExactRealExpression.Pi -> if (second !== ExactRealExpression.Pi) return false
                is ExactRealExpression.Function -> {
                    if (second !is ExactRealExpression.Function || first.function != second.function) return false
                }
                is ExactRealExpression.Sum -> if (second !is ExactRealExpression.Sum) return false
                is ExactRealExpression.Product -> if (second !is ExactRealExpression.Product) return false
                is ExactRealExpression.Power -> {
                    if (second !is ExactRealExpression.Power || first.exponent != second.exponent) return false
                }
            }
            val firstChildren = children(first)
            val secondChildren = children(second)
            if (firstChildren.size != secondChildren.size) return false
            firstChildren.indices.forEach { pending.addLast(firstChildren[it] to secondChildren[it]) }
        }
        return true
    }

    private fun signed(node: ExactRealExpression): Pair<BigFraction, ExactRealExpression> {
        if (node is ExactRealExpression.Product && node.operands.size == 2) {
            val coefficient = (node.operands[0] as? ExactRealExpression.Algebraic)?.value?.rational
            if (coefficient != null) return coefficient to node.operands[1]
        }
        return BigFraction.ONE to node
    }

    private fun trigSquare(node: ExactRealExpression): ExactRealExpression.Function? {
        if (node !is ExactRealExpression.Power || node.exponent != 2) return null
        val function = node.base as? ExactRealExpression.Function ?: return null
        return function.takeIf { it.function in setOf(ExactRealFunction.SIN, ExactRealFunction.COS) }
    }

    private fun integerLogMultiple(node: ExactRealExpression): Pair<BigFraction, BigFraction>? {
        if (node !is ExactRealExpression.Product || node.operands.size != 2) return null
        val coefficient = (node.operands[0] as? ExactRealExpression.Algebraic)?.value?.rational ?: return null
        if (!coefficient.isInteger || coefficient.signum() < 0) return null
        val logarithm = node.operands[1] as? ExactRealExpression.Function ?: return null
        if (logarithm.function != ExactRealFunction.LOG) return null
        val base = (logarithm.argument as? ExactRealExpression.Algebraic)?.value?.rational ?: return null
        return base to coefficient
    }

    private fun piMultiple(node: ExactRealExpression): BigFraction? {
        if (node === ExactRealExpression.Pi) return BigFraction.ONE
        if (node is ExactRealExpression.Product && node.operands.size == 2 &&
            node.operands[1] === ExactRealExpression.Pi
        ) return (node.operands[0] as? ExactRealExpression.Algebraic)?.value?.rational
        return null
    }
}
