package com.eignex.klause.arithmetic.real

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExactRealValue
import com.eignex.klause.util.evaluate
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

// Answers `withheld` when a stop, a resource limit or a missing certificate keeps `block` from its own answer.
internal inline fun <T> certifiedOr(withheld: T, block: () -> T): T = try {
    block()
} catch (_: PolynomialInterrupted) {
    withheld
} catch (_: PolynomialResourceLimit) {
    withheld
} catch (_: TranscendentalInterrupted) {
    withheld
} catch (_: TranscendentalResourceLimit) {
    withheld
} catch (_: RealCertificationUnavailable) {
    withheld
}

// Answers `invalid` when an argument lies outside its function's domain.
internal inline fun <T> certifiedOr(withheld: T, invalid: T, block: () -> T): T = try {
    certifiedOr(withheld, block)
} catch (_: RealDomainInvalid) {
    invalid
}

internal class ExactRealArithmetic(
    val transcendental: TranscendentalArithmetic,
    val algebraic: AlgebraicArithmetic,
    private val maximumComparisonTerms: Int? = null,
    private val compactExponentialSquaring: Boolean = false,
) {
    private var scopedMaximumTerms: Int? = null
    private var scopedOnTruncated: (() -> Unit)? = null

    init {
        require(maximumComparisonTerms == null || maximumComparisonTerms > 0)
    }

    val hasComparisonLimit: Boolean get() = (scopedMaximumTerms ?: maximumComparisonTerms) != null

    fun <T> withComparisonLimit(
        maximumTerms: Int,
        onTruncated: () -> Unit,
        body: () -> T,
    ): T {
        require(maximumTerms > 0)
        val previousLimit = scopedMaximumTerms
        val previousOnTruncated = scopedOnTruncated
        scopedMaximumTerms = maximumTerms
        scopedOnTruncated = onTruncated
        return try {
            body()
        } finally {
            scopedMaximumTerms = previousLimit
            scopedOnTruncated = previousOnTruncated
        }
    }

    fun rational(value: BigFraction): ExactRealValue = scalar(algebraic.rational(value))
    fun scalar(value: AlgebraicReal): ExactRealValue = ExactRealValue(ExactRealExpression.Algebraic(value))
    fun pi(): ExactRealValue = ExactRealValue(ExactRealExpression.Pi)

    fun certify(value: ExactRealValue): ExactRealValue {
        if (value.certified) return value
        return value.expression.evaluate({ transcendental.step() }) { node, operands ->
            when (node) {
                is ExactRealExpression.Algebraic -> scalar(node.value)
                is ExactRealExpression.Root -> {
                    val roots = algebraic.roots(node.definingPolynomial)
                    if (node.rootIndex > roots.size) throw RealDomainInvalid()
                    scalar(roots[node.rootIndex - 1])
                }
                ExactRealExpression.Pi -> pi()
                is ExactRealExpression.Function -> function(node.function, operands.single())
                is ExactRealExpression.Sum -> add(operands)
                is ExactRealExpression.Product -> multiply(operands)
                is ExactRealExpression.Power -> power(operands.single(), node.exponent)
            }
        }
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
        val combined = ArrayList<Pair<AlgebraicReal, ExactRealExpression>>()
        for (operand in operands) {
            transcendental.step()
            val (coefficient, base) = signed(operand)
            val existing = combined.indexOfFirst { same(it.second, base) }
            if (existing >= 0) {
                val sum = algebraic.add(combined[existing].first, coefficient)
                if (algebraic.sign(sum) == 0) combined.removeAt(existing)
                else combined[existing] = sum to base
            } else {
                combined.add(coefficient to base)
            }
        }
        var index = 0
        while (index < combined.size) {
            transcendental.step()
            val (coefficient, base) = combined[index]
            val first = trigSquare(base)
            val mate = if (first == null) null else (index + 1 until combined.size).firstOrNull { other ->
                val (otherCoefficient, otherBase) = combined[other]
                val second = trigSquare(otherBase)
                second != null && first.function != second.function && same(first.argument, second.argument) &&
                    algebraic.compare(coefficient, otherCoefficient) == 0
            }
            if (mate != null) {
                combined.removeAt(mate)
                combined.removeAt(index)
                constant = algebraic.add(constant, coefficient)
            } else index++
        }
        val result = ArrayList<ExactRealExpression>(combined.size + 1)
        val one = algebraic.rational(BigFraction.ONE)
        for ((coefficient, base) in combined) {
            transcendental.step()
            if (algebraic.compare(coefficient, one) == 0) {
                result.add(base)
            } else {
                result.add(multiply(listOf(scalar(coefficient), ExactRealValue(base))).expression)
            }
        }
        if (algebraic.sign(constant) != 0 || result.isEmpty()) result.add(ExactRealExpression.Algebraic(constant))
        return ExactRealValue(if (result.size == 1) result.single() else ExactRealExpression.Sum(result))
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

    fun negate(value: ExactRealValue): ExactRealValue {
        if (value.expression !is ExactRealExpression.Sum) {
            return multiply(listOf(rational(BigFraction.MINUS_ONE), value))
        }
        val terms = ArrayList<ExactRealValue>()
        val pending = ArrayDeque<ExactRealExpression>()
        pending.addLast(value.expression)
        while (pending.isNotEmpty()) {
            transcendental.step()
            when (val node = pending.removeLast()) {
                is ExactRealExpression.Sum -> node.operands.asReversed().forEach(pending::addLast)
                else -> terms.add(multiply(listOf(rational(BigFraction.MINUS_ONE), ExactRealValue(node))))
            }
        }
        return add(terms)
    }

    fun logisticArgument(value: BigFraction): ExactRealValue? {
        if (value.signum() <= 0 || value >= BigFraction.ONE) return null
        val odds = transcendental.divide(value, transcendental.add(BigFraction.ONE, value.negated()))
        return function(ExactRealFunction.LOG, rational(odds))
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun compare(left: ExactRealValue, right: ExactRealValue, maximumTerms: Int? = null): Int? {
        require(maximumTerms == null || maximumTerms > 0)
        transcendental.step()
        val limit = maximumTerms ?: scopedMaximumTerms ?: maximumComparisonTerms
        val onTruncated = if (maximumTerms == null && scopedMaximumTerms != null) scopedOnTruncated else null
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
                if (first.function == ExactRealFunction.EXP) {
                    if (rightRational.signum() <= 0) return 1
                    if (rightRational == BigFraction.ONE) {
                        transcendental.step()
                        currentLeft = ExactRealValue(first.argument)
                        currentRight = rational(BigFraction.ZERO)
                        continue
                    }
                }
                if (first.function == ExactRealFunction.LOG && rightRational.isZero) {
                    transcendental.step()
                    currentLeft = ExactRealValue(first.argument)
                    currentRight = rational(BigFraction.ONE)
                    continue
                }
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
                if (second.function == ExactRealFunction.EXP) {
                    if (leftRational.signum() <= 0) return -1
                    if (leftRational == BigFraction.ONE) {
                        transcendental.step()
                        currentLeft = rational(BigFraction.ZERO)
                        currentRight = ExactRealValue(second.argument)
                        continue
                    }
                }
                if (second.function == ExactRealFunction.LOG && leftRational.isZero) {
                    transcendental.step()
                    currentLeft = rational(BigFraction.ONE)
                    currentRight = ExactRealValue(second.argument)
                    continue
                }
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
        val difference = add(listOf(currentLeft, negate(currentRight)))
        difference.algebraic?.let { return algebraic.sign(it) }
        var terms = if (limit != null) minOf(4, limit) else 4
        while (true) {
            transcendental.step()
            val interval = try {
                enclose(difference, terms)
            } catch (_: RealCertificationUnavailable) {
                null
            } catch (_: TranscendentalResourceLimit) {
                return null
            } catch (_: PolynomialResourceLimit) {
                return null
            }
            if (interval != null) {
                if (interval.lower.signum() > 0) return 1
                if (interval.upper.signum() < 0) return -1
                if (interval.isPoint && interval.lower.isZero) return 0
            }
            if (limit != null && terms >= limit) {
                onTruncated?.invoke()
                return null
            }
            if (terms > MAX_ENCLOSURE_TERMS / 2) return null
            terms = if (limit != null) minOf(terms * 2, limit) else terms * 2
        }
    }

    fun enclose(value: ExactRealValue, terms: Int): RationalEnclosure {
        val certifiedValue = if (value.certified) value else certify(value)
        return certifiedValue.expression.evaluate({ transcendental.step() }) { node, operands ->
            when (node) {
                is ExactRealExpression.Algebraic -> {
                    var refined = node.value
                    var step = 0
                    while (step++ < terms && refined.rational == null) {
                        transcendental.step()
                        refined = algebraic.refine(refined)
                    }
                    RationalEnclosure(refined.lowerBound, refined.upperBound)
                }
                is ExactRealExpression.Root -> {
                    val roots = algebraic.roots(node.definingPolynomial)
                    if (node.rootIndex > roots.size) throw RealDomainInvalid()
                    var refined = roots[node.rootIndex - 1]
                    var step = 0
                    while (step++ < terms && refined.rational == null) {
                        transcendental.step()
                        refined = algebraic.refine(refined)
                    }
                    RationalEnclosure(refined.lowerBound, refined.upperBound)
                }
                ExactRealExpression.Pi -> transcendental.pi(terms)
                is ExactRealExpression.Function -> {
                    val captured = operands.single()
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
                is ExactRealExpression.Sum ->
                    operands.fold(RationalEnclosure.point(BigFraction.ZERO), transcendental::add)
                is ExactRealExpression.Product ->
                    operands.fold(RationalEnclosure.point(BigFraction.ONE), transcendental::multiply)
                is ExactRealExpression.Power -> transcendental.power(operands.single(), node.exponent)
            }
        }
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

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun same(left: ExactRealExpression, right: ExactRealExpression): Boolean {
        val groups = ArrayDeque<UnorderedMatch>()
        var first = left
        var second = right
        fun nextAfterMatch(): Boolean {
            while (groups.isNotEmpty()) {
                val group = groups.last()
                if (group.advance()) {
                    val candidate = group.nextCandidate()
                    first = group.first[group.firstIndex]
                    second = group.second[candidate]
                    return true
                }
                groups.removeLast()
            }
            return false
        }
        fun nextAfterMismatch(): Boolean {
            while (groups.isNotEmpty()) {
                val group = groups.last()
                val candidate = group.nextCandidate()
                if (candidate >= 0) {
                    first = group.first[group.firstIndex]
                    second = group.second[candidate]
                    return true
                }
                groups.removeLast()
            }
            return false
        }
        fun beginGroup(leftOperands: List<ExactRealExpression>, rightOperands: List<ExactRealExpression>): Boolean {
            if (leftOperands.isEmpty()) return false
            val group = UnorderedMatch(leftOperands, rightOperands)
            val candidate = group.nextCandidate()
            groups.addLast(group)
            first = group.first[0]
            second = group.second[candidate]
            return true
        }
        while (true) {
            transcendental.step()
            val currentFirst = first
            val currentSecond = second
            if (currentFirst === currentSecond) {
                if (!nextAfterMatch()) return true
                continue
            }
            var descend = false
            val matched = when (currentFirst) {
                is ExactRealExpression.Algebraic ->
                    currentSecond is ExactRealExpression.Algebraic &&
                        algebraic.compare(currentFirst.value, currentSecond.value) == 0
                is ExactRealExpression.Root ->
                    currentSecond is ExactRealExpression.Root && currentFirst.rootIndex == currentSecond.rootIndex &&
                        currentFirst.definingPolynomial == currentSecond.definingPolynomial
                ExactRealExpression.Pi -> currentSecond === ExactRealExpression.Pi
                is ExactRealExpression.Function ->
                    if (currentSecond is ExactRealExpression.Function &&
                        currentFirst.function == currentSecond.function
                    ) {
                        first = currentFirst.argument
                        second = currentSecond.argument
                        descend = true
                        true
                    } else false
                is ExactRealExpression.Power ->
                    if (currentSecond is ExactRealExpression.Power && currentFirst.exponent == currentSecond.exponent) {
                        first = currentFirst.base
                        second = currentSecond.base
                        descend = true
                        true
                    } else false
                is ExactRealExpression.Sum ->
                    if (currentSecond is ExactRealExpression.Sum &&
                        currentFirst.operands.size == currentSecond.operands.size
                    ) {
                        descend = beginGroup(currentFirst.operands, currentSecond.operands)
                        true
                    } else false
                is ExactRealExpression.Product ->
                    if (currentSecond is ExactRealExpression.Product &&
                        currentFirst.operands.size == currentSecond.operands.size
                    ) {
                        descend = beginGroup(currentFirst.operands, currentSecond.operands)
                        true
                    } else false
            }
            if (descend) continue
            if (matched) {
                if (!nextAfterMatch()) return true
            } else if (!nextAfterMismatch()) {
                return false
            }
        }
    }

    private class UnorderedMatch(
        val first: List<ExactRealExpression>,
        val second: List<ExactRealExpression>,
    ) {
        private val used = BooleanArray(second.size)
        var firstIndex = 0
            private set
        private var activeCandidate = -1
        private var triedPositional = false
        private var nextScan = 0

        fun nextCandidate(): Int {
            if (!triedPositional && !used[firstIndex]) {
                triedPositional = true
                activeCandidate = firstIndex
                return firstIndex
            }
            while (nextScan < second.size) {
                val candidate = nextScan++
                if (!used[candidate] && !(triedPositional && candidate == firstIndex)) {
                    activeCandidate = candidate
                    return candidate
                }
            }
            return -1
        }

        fun advance(): Boolean {
            used[activeCandidate] = true
            firstIndex++
            activeCandidate = -1
            triedPositional = false
            nextScan = 0
            return firstIndex < first.size
        }
    }

    private fun signed(node: ExactRealExpression): Pair<AlgebraicReal, ExactRealExpression> {
        if (node is ExactRealExpression.Product && node.operands.size >= 2) {
            val coefficient = (node.operands[0] as? ExactRealExpression.Algebraic)?.value
            if (coefficient != null) {
                val base = if (node.operands.size == 2) node.operands[1]
                else ExactRealExpression.Product(node.operands.drop(1))
                return coefficient to base
            }
        }
        return algebraic.rational(BigFraction.ONE) to node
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

    companion object {
        const val MAX_ENCLOSURE_TERMS = (Int.MAX_VALUE - 1) / 2
    }
}
