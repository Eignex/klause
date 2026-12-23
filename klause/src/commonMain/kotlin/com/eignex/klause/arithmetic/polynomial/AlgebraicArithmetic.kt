package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.AlgebraicImage
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.DENSE_COEFFICIENT_SLOTS
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.SparseCoefficients
import com.eignex.klause.util.forEachStored
import com.eignex.klause.util.mapStored
import com.eignex.klause.util.resumeArithmetic
import com.eignex.util.numbers.BigFraction

// Sums, products and polynomial images take their defining polynomial from a resultant and pick the right
// root by refining enclosures (R. Loos, "Computing in algebraic extensions", Computer Algebra, Computing
// Supplementum 4, 1982, https://doi.org/10.1007/978-3-7091-3406-1_12).
internal class AlgebraicArithmetic(val arithmetic: PolynomialArithmetic = PolynomialArithmetic()) {
    private val univariate = RationalPolynomialArithmetic(arithmetic)
    private data class RootCount(val polynomial: RationalPolynomial, val count: Int)
    private data class CachedExtension(val bases: List<AlgebraicReal>, val extension: SimpleExtension)
    private var currentRootCount: RootCount? = null
    private var previousRootCount: RootCount? = null
    private var narrowing: Pair<RationalPolynomial, List<RationalPolynomial>>? = null
    private val extensionCache = ArrayDeque<CachedExtension>()

    fun rational(value: BigFraction): AlgebraicReal = arithmetic.execution.operation {
        arithmetic.step()
        return@operation AlgebraicReal(
            RationalPolynomial(listOf(value.negated(), BigFraction.ONE)),
            1,
            RationalInterval(value, value),
        )
    }

    fun roots(polynomial: RationalPolynomial): List<AlgebraicReal> =
        arithmetic.execution.operation { prepareRoots(polynomial).complete() }

    fun principalRoot(value: AlgebraicReal): AlgebraicReal? = arithmetic.execution.operation {
        val sign = sign(value)
        if (sign < 0) return@operation null
        if (sign == 0) return@operation rational(BigFraction.ZERO)
        val square = polynomial(listOf(negate(value), rational(BigFraction.ZERO), rational(BigFraction.ONE)))
        return@operation roots(square).first { sign(it) > 0 }
    }

    fun prepareRoots(polynomial: RationalPolynomial): Iterator<List<AlgebraicReal>?> =
        arithmetic.execution.iterator(sequence {
            val defining = resumeArithmetic(univariate.prepareSquareFree(polynomial))
            val intervals = if (defining.degree <= 1) univariate.isolate(defining) else {
                val chain = resumeArithmetic(univariate.prepareSquareFreeSturm(defining))
                resumeArithmetic(univariate.prepareIsolation(defining, chain))
            }
            yield(captureRoots(defining, intervals))
        }.iterator())

    private fun captureRoots(defining: RationalPolynomial, intervals: List<RationalInterval>): List<AlgebraicReal> {
        if (intervals.any {
                arithmetic.step()
                !it.isPoint
            }) rememberRootCount(defining, intervals.size)
        return intervals.mapIndexed { index, interval ->
            AlgebraicReal(defining, index + 1, interval)
        }
    }

    private fun knownRootCount(polynomial: RationalPolynomial): Int? {
        arithmetic.step()
        for (entry in arrayOf(currentRootCount, previousRootCount)) {
            arithmetic.step()
            if (entry == null) continue
            if (entry.polynomial === polynomial) return entry.count
            if (entry.polynomial.degree != polynomial.degree) continue
            if (entry.polynomial.sparse || polynomial.sparse) {
                if (sameSparsePolynomial(entry.polynomial, polynomial)) return entry.count
                continue
            }
            var same = true
            for (index in 0..polynomial.degree) {
                arithmetic.step()
                if (entry.polynomial[index] != polynomial[index]) {
                    same = false
                    break
                }
            }
            if (same) return entry.count
        }
        return null
    }

    private fun rememberRootCount(polynomial: RationalPolynomial, count: Int) {
        if (knownRootCount(polynomial) != null) return
        arithmetic.step()
        val completed = RootCount(polynomial, count)
        previousRootCount = currentRootCount
        currentRootCount = completed
    }

    private fun realRootCount(polynomial: RationalPolynomial): Int = knownRootCount(polynomial)
        ?: univariate.realRootCount(univariate.sturm(polynomial)).also { rememberRootCount(polynomial, it) }

    fun refine(value: AlgebraicReal): AlgebraicReal = AlgebraicReal(
        value.definingPolynomial, value.rootIndex, univariate.refine(value.definingPolynomial, value.interval),
        value.image, value.lift,
    )

    // A split outside the open interval leaves value unchanged.
    fun splitAt(value: AlgebraicReal, split: BigFraction): AlgebraicReal = arithmetic.execution.operation {
        arithmetic.step()
        if (split <= value.interval.lower || value.interval.upper <= split) return@operation value
        val polynomial = value.definingPolynomial
        val splitSign = univariate.evaluate(polynomial, split).signum()
        val interval = if (splitSign == 0) {
            RationalInterval(split, split)
        } else {
            val lowSign = univariate.evaluate(polynomial, value.interval.lower).signum()
            val highSign = univariate.evaluate(polynomial, value.interval.upper).signum()
            if (lowSign != 0 && highSign != 0 && lowSign != highSign) {
                if (lowSign != splitSign) RationalInterval(value.interval.lower, split)
                else RationalInterval(split, value.interval.upper)
            } else {
                val below = RationalInterval(value.interval.lower, split)
                if (univariate.countOpen(narrowingSequence(polynomial), below) == 1) below
                else RationalInterval(split, value.interval.upper)
            }
        }
        return@operation AlgebraicReal(polynomial, value.rootIndex, interval, value.image, value.lift)
    }

    private fun narrowingSequence(polynomial: RationalPolynomial): List<RationalPolynomial> {
        narrowing?.let { (cached, sequence) -> if (cached === polynomial) return sequence }
        return univariate.sturm(polynomial).also { narrowing = polynomial to it }
    }

    fun compare(left: AlgebraicReal, right: AlgebraicReal): Int = arithmetic.execution.operation {
        compareValue(left, right)
    }

    private fun compareValue(left: AlgebraicReal, right: AlgebraicReal): Int {
        arithmetic.step()
        if (left === right) return 0
        if (left.rootIndex == right.rootIndex) {
            val a = left.definingPolynomial
            val b = right.definingPolynomial
            if (a === b) return 0
            if (a.degree == b.degree && (if (a.sparse || b.sparse) sameSparsePolynomial(a, b) else a == b)) return 0
        }
        left.rational?.let { return -compareRational(right, it) }
        right.rational?.let { return compareRational(left, it) }
        if (left.interval.upper <= right.interval.lower) return -1
        if (right.interval.upper <= left.interval.lower) return 1
        sharedSign(left, right)?.let { return it }
        val common = univariate.gcd(left.definingPolynomial, right.definingPolynomial)
        val sequence = if (common.degree > 0) univariate.sturm(common) else emptyList()
        var a = left
        var b = right
        while (true) {
            arithmetic.step()
            if (a.interval.upper <= b.interval.lower) return -1
            if (b.interval.upper <= a.interval.lower) return 1
            val overlap = RationalInterval(
                if (a.interval.lower >= b.interval.lower) a.interval.lower else b.interval.lower,
                if (a.interval.upper <= b.interval.upper) a.interval.upper else b.interval.upper,
            )
            if (sequence.isNotEmpty() && univariate.countOpen(sequence, overlap) > 0) return 0
            a = refine(a)
            b = refine(b)
            a.rational?.let { return -compareRational(b, it) }
            b.rational?.let { return compareRational(a, it) }
        }
    }

    private fun compareRational(value: AlgebraicReal, other: BigFraction): Int {
        arithmetic.step()
        value.rational?.let { return it.compareTo(other) }
        if (value.interval.upper <= other) return -1
        if (value.interval.lower >= other) return 1
        value.image?.let { image ->
            try {
                val defining = image.base.definingPolynomial
                if (!defining.sparse) arithmetic.denseSize(defining.degree)
                val difference = univariate.add(image.polynomial, RationalPolynomial(listOf(other.negated())))
                return signAt(difference, image.base)
            } catch (_: PolynomialResourceLimit) {
                // Image provenance is optional; the scalar's own representation remains available.
            }
        }
        var current = value
        while (true) {
            arithmetic.step()
            current.rational?.let { return it.compareTo(other) }
            if (current.interval.upper <= other) return -1
            if (current.interval.lower >= other) return 1
            if (univariate.evaluate(current.definingPolynomial, other).isZero) return 0
            current = refine(current)
        }
    }

    fun sign(value: AlgebraicReal): Int = arithmetic.execution.operation {
        compareRational(value, BigFraction.ZERO)
    }

    fun sampleBetween(lower: AlgebraicReal?, upper: AlgebraicReal?): BigFraction = arithmetic.execution.operation {
        arithmetic.step()
        if (lower == null && upper == null) return@operation BigFraction.ZERO
        if (lower == null) return@operation checkNotNull(upper).lowerBound - BigFraction.ONE
        if (upper == null) return@operation lower.upperBound + BigFraction.ONE
        require(compare(lower, upper) < 0) { "sector boundaries must be strictly ordered" }
        var a: AlgebraicReal = lower
        var b: AlgebraicReal = upper
        while (a.upperBound >= b.lowerBound) {
            a = refine(a)
            b = refine(b)
        }
        return@operation (a.upperBound + b.lowerBound) * BigFraction.ofLong(2).reciprocal()
    }

    fun signAt(polynomial: RationalPolynomial, value: AlgebraicReal): Int = arithmetic.execution.operation {
        signAtValue(polynomial, value)
    }

    private fun signAtValue(polynomial: RationalPolynomial, value: AlgebraicReal): Int {
        arithmetic.step()
        value.rational?.let { return univariate.evaluate(polynomial, it).signum() }
        val reduceFirst = polynomial.sparse && value.definingPolynomial.sparse
        if (!reduceFirst || (value.interval.lower.hasUnitPower() && value.interval.upper.hasUnitPower())) {
            enclosedSign {
                if (!polynomial.sparse) arithmetic.denseSize(polynomial.degree)
                enclose(polynomial, value.interval)
            }?.let { return it }
        }
        val remainder = univariate.divide(polynomial, value.definingPolynomial).second
        if (remainder.degree <= 0) return remainder[0].signum()
        if (reduceFirst) enclosedSign { enclose(remainder, value.interval) }?.let { return it }
        val common = univariate.gcd(remainder, value.definingPolynomial)
        if (common.degree > 0 && univariate.countOpen(univariate.sturm(common), value.interval) > 0) return 0
        var current = value
        while (true) {
            arithmetic.step()
            val enclosure = enclose(remainder, current.interval)
            if (enclosure.lower.signum() > 0) return 1
            if (enclosure.upper.signum() < 0) return -1
            current = refine(current)
            current.rational?.let { return univariate.evaluate(remainder, it).signum() }
        }
    }

    fun evaluate(polynomial: RationalPolynomial, value: AlgebraicReal): AlgebraicReal =
        arithmetic.execution.operation { prepareEvaluation(polynomial, value).complete() }

    fun prepareEvaluation(polynomial: RationalPolynomial, value: AlgebraicReal): Iterator<AlgebraicReal?> =
        arithmetic.execution.iterator(sequence { yield(evaluateAtRoot(polynomial, value)) }.iterator())

    private suspend fun SequenceScope<AlgebraicReal?>.evaluateAtRoot(
        polynomial: RationalPolynomial,
        value: AlgebraicReal,
    ): AlgebraicReal {
        arithmetic.step()
        value.rational?.let { return rational(univariate.evaluate(polynomial, it)) }
        val remainder = resumeArithmetic(univariate.prepareDivision(polynomial, value.definingPolynomial)).second
        if (remainder.degree <= 0) return rational(remainder[0])
        if (remainder == RationalPolynomial.X) return value
        if (remainder.degree == 1) return affine(value, remainder[1], remainder[0])
        value.image?.let { image ->
            try {
                return evaluateAtRoot(composeImage(remainder, image), image.base)
            } catch (_: PolynomialResourceLimit) {
                // The captured base can be wider than the scalar admitted by this caller.
            }
        }
        val initialBounds = try {
            enclose(remainder, value.interval)
        } catch (_: PolynomialResourceLimit) {
            null
        }
        if (initialBounds == null || (initialBounds.lower.signum() <= 0 && initialBounds.upper.signum() >= 0)) {
            val common = resumeArithmetic(univariate.prepareGcd(remainder, value.definingPolynomial))
            if (common.degree > 0 && univariate.countOpen(univariate.sturm(common), value.interval) > 0) {
                return rational(BigFraction.ZERO)
            }
        }
        val y = lift(value.definingPolynomial, 0)
        val relation = arithmetic.subtract(Polynomial.variable(1), lift(remainder, 0))
        val annihilator = extract(resumeArithmetic(arithmetic.prepareResultant(y, relation, 0)), 1)
        var current = value
        val result = selectRoot(annihilator) {
            val enclosure = enclose(remainder, current.interval)
            current = refine(current)
            enclosure
        }
        return captureImage(result, value, remainder)
    }

    fun negate(value: AlgebraicReal): AlgebraicReal = arithmetic.execution.operation {
        affine(value, BigFraction.MINUS_ONE, BigFraction.ZERO)
    }

    private fun affine(value: AlgebraicReal, scale: BigFraction, offset: BigFraction): AlgebraicReal {
        arithmetic.step()
        value.rational?.let { return rational(it * scale + offset) }
        if (scale.isZero) return rational(offset)
        val inverse = scale.reciprocal()
        val replacement = RationalPolynomial(listOf(offset.negated() * inverse, inverse))
        val defining = univariate.compose(value.definingPolynomial, replacement)
        val a = value.lowerBound * scale + offset
        val b = value.upperBound * scale + offset
        val interval = if (scale.signum() > 0) RationalInterval(a, b) else RationalInterval(b, a)
        val index = if (scale.signum() > 0) value.rootIndex else {
            realRootCount(value.definingPolynomial) - value.rootIndex + 1
        }
        val result = AlgebraicReal(univariate.monic(defining), index, interval)
        return captureImage(result, value, RationalPolynomial(listOf(offset, scale)))
    }

    fun add(left: AlgebraicReal, right: AlgebraicReal): AlgebraicReal = arithmetic.execution.operation {
        arithmetic.step()
        left.rational?.let { return@operation evaluate(RationalPolynomial(listOf(it, BigFraction.ONE)), right) }
        right.rational?.let { return@operation evaluate(RationalPolynomial(listOf(it, BigFraction.ONE)), left) }
        sharedImage(left, right, product = false)?.let { return@operation it }
        if (compare(left, right) == 0) return@operation evaluate(RationalPolynomial.of(0, 2), left)
        if (compare(left, negate(right)) == 0) return@operation rational(BigFraction.ZERO)
        val first = lift(left.definingPolynomial, 0)
        val replacement = arithmetic.subtract(Polynomial.variable(1), Polynomial.variable(0))
        val second = arithmetic.substitute(lift(right.definingPolynomial, 0), 0, replacement)
        val annihilator = extract(arithmetic.resultant(first, second, 0), 1)
        var a = left
        var b = right
        return@operation select(annihilator) {
            val enclosure = intervalAdd(a.interval, b.interval)
            a = refine(a)
            b = refine(b)
            enclosure
        }
    }

    fun subtract(left: AlgebraicReal, right: AlgebraicReal): AlgebraicReal = arithmetic.execution.operation {
        arithmetic.step()
        sharedImage(left, right, product = false, subtract = true)?.let { return@operation it }
        if (compare(left, right) == 0) return@operation rational(BigFraction.ZERO)
        return@operation add(left, negate(right))
    }

    fun multiply(left: AlgebraicReal, right: AlgebraicReal): AlgebraicReal = arithmetic.execution.operation {
        arithmetic.step()
        left.rational?.let { return@operation evaluate(RationalPolynomial(listOf(BigFraction.ZERO, it)), right) }
        right.rational?.let { return@operation evaluate(RationalPolynomial(listOf(BigFraction.ZERO, it)), left) }
        sharedImage(left, right, product = true)?.let { return@operation it }
        if (compare(left, right) == 0) return@operation evaluate(RationalPolynomial.of(0, 0, 1), left)
        val first = lift(left.definingPolynomial, 0)
        val degree = right.definingPolynomial.degree
        val second = Polynomial.of(buildList {
            right.definingPolynomial.forEachCoefficient { index, coefficient ->
                arithmetic.step()
                if (!coefficient.isZero) {
                    add(PolynomialTerm(Monomial.of(mapOf(0 to degree - index, 1 to index)), coefficient))
                }
            }
        })
        val annihilator = extract(arithmetic.resultant(first, second, 0), 1)
        var a = left
        var b = right
        return@operation select(annihilator) {
            val enclosure = intervalMultiply(a.interval, b.interval)
            a = refine(a)
            b = refine(b)
            enclosure
        }
    }

    fun reciprocal(value: AlgebraicReal): AlgebraicReal = arithmetic.execution.operation {
        require(sign(value) != 0) { "reciprocal of zero" }
        value.rational?.let { return@operation rational(it.reciprocal()) }
        val annihilator = univariate.reverse(value.definingPolynomial)
        var current = value
        return@operation select(annihilator) {
            while (current.interval.lower.signum() <= 0 && current.interval.upper.signum() >= 0) {
                current = refine(current)
            }
            val enclosure = RationalInterval(current.interval.upper.reciprocal(), current.interval.lower.reciprocal())
            current = refine(current)
            enclosure
        }
    }

    private data class CommonImages(
        val base: AlgebraicReal,
        val left: RationalPolynomial,
        val right: RationalPolynomial,
    )

    private fun commonImages(left: AlgebraicReal, right: AlgebraicReal): CommonImages? {
        if (left.image == null && right.image == null) return null
        if (left.rational != null || right.rational != null) return null
        arithmetic.step()
        val a = left.image?.base ?: left
        val b = right.image?.base ?: right
        if (!sameIndexedRoot(a, b)) return null
        return CommonImages(a, left.image?.polynomial ?: RationalPolynomial.X,
            right.image?.polynomial ?: RationalPolynomial.X)
    }

    internal fun sameIndexedRoot(a: AlgebraicReal, b: AlgebraicReal): Boolean {
        arithmetic.step()
        if (a.rootIndex != b.rootIndex) return false
        if (!a.definingPolynomial.sparse) arithmetic.denseSize(a.definingPolynomial.degree)
        if (!b.definingPolynomial.sparse) arithmetic.denseSize(b.definingPolynomial.degree)
        if (a === b) return true
        if (a.definingPolynomial.degree != b.definingPolynomial.degree) return false
        if (a.definingPolynomial.sparse || b.definingPolynomial.sparse) {
            return sameSparsePolynomial(a.definingPolynomial, b.definingPolynomial)
        }
        for (index in 0..a.definingPolynomial.degree) {
            arithmetic.step()
            if (a.definingPolynomial[index] != b.definingPolynomial[index]) return false
        }
        return true
    }

    private fun sameSparsePolynomial(left: RationalPolynomial, right: RationalPolynomial): Boolean {
        var matches = true
        left.forEachCoefficient { index, coefficient ->
            arithmetic.step()
            if (coefficient != right[index]) matches = false
        }
        if (!matches) return false
        right.forEachCoefficient { index, coefficient ->
            arithmetic.step()
            if (coefficient != left[index]) matches = false
        }
        return matches
    }

    private fun sharedImage(
        left: AlgebraicReal,
        right: AlgebraicReal,
        product: Boolean,
        subtract: Boolean = false,
    ): AlgebraicReal? = try {
        commonImages(left, right)?.let { image ->
            val polynomial = if (product) univariate.multiply(image.left, image.right)
            else univariate.add(image.left, if (subtract) {
                univariate.scale(image.right, BigFraction.MINUS_ONE)
            } else image.right)
            evaluate(polynomial, image.base)
        }
    } catch (_: PolynomialResourceLimit) {
        null
    }

    private fun sharedSign(left: AlgebraicReal, right: AlgebraicReal): Int? = try {
        commonImages(left, right)?.let { image ->
            signAt(univariate.add(image.left, univariate.scale(image.right, BigFraction.MINUS_ONE)), image.base)
        }
    } catch (_: PolynomialResourceLimit) {
        null
    }

    private fun composeImage(polynomial: RationalPolynomial, image: AlgebraicImage): RationalPolynomial {
        val defining = image.base.definingPolynomial
        if (!defining.sparse) arithmetic.denseSize(defining.degree)
        return univariate.compose(polynomial, image.polynomial, defining)
    }

    private fun captureImage(
        result: AlgebraicReal,
        value: AlgebraicReal,
        polynomial: RationalPolynomial,
    ): AlgebraicReal {
        if (result.rational != null) return result
        arithmetic.step()
        val previous = value.image
        val image = if (previous == null) AlgebraicImage(value, polynomial) else {
            try {
                AlgebraicImage(previous.base, composeImage(polynomial, previous))
            } catch (_: PolynomialResourceLimit) {
                return result
            }
        }
        return AlgebraicReal(result.definingPolynomial, result.rootIndex, result.interval, image)
    }

    fun power(value: AlgebraicReal, exponent: Int): AlgebraicReal = arithmetic.execution.operation {
        require(exponent >= 0)
        value.rational?.let { arithmetic.admitRationalPower(it, exponent) }
        var result = rational(BigFraction.ONE)
        var base = value
        var remaining = exponent
        while (remaining != 0) {
            arithmetic.step()
            if (remaining and 1 != 0) result = multiply(result, base)
            remaining = remaining ushr 1
            if (remaining != 0) base = multiply(base, base)
        }
        return@operation result
    }

    fun evaluate(polynomial: Polynomial, coordinates: Map<Int, AlgebraicReal>): AlgebraicReal =
        arithmetic.execution.operation {
            sparseCoordinate(polynomial, coordinates)?.let { (image, root) ->
                return@operation evaluate(image, root)
            }
            if (allRational(polynomial, coordinates)) {
                return@operation rational(evaluateRational(polynomial, coordinates))
            }
            captureSingleExpression(polynomial, coordinates)?.let { (base, expression) ->
                return@operation evaluate(expression, base)
            }
            evaluateAt(polynomial) { variable, exponent ->
                val coordinate = requireNotNull(coordinates[variable]) { "missing algebraic coordinate" }
                power(coordinate, exponent)
            }
        }

    fun signAt(polynomial: Polynomial, coordinates: Map<Int, AlgebraicReal>): Int =
        arithmetic.execution.operation {
            sparseCoordinate(polynomial, coordinates)?.let { (image, root) ->
                return@operation signAtValue(image, root)
            }
            if (allRational(polynomial, coordinates)) {
                return@operation evaluateRational(polynomial, coordinates).signum()
            }
            enclosedSignAt(polynomial, coordinates)?.let { return@operation it }
            refinedSignAt(polynomial, coordinates)?.let { return@operation it }
            captureSingleExpression(polynomial, coordinates)?.let { (base, expression) ->
                return@operation signAtValue(expression, base)
            }
            sign(evaluate(polynomial, coordinates))
        }

    // A sign over several independent roots needs their common field only when it is zero. A few interval halvings
    // separate the usual nonzero value from zero for far less than one field construction.
    private fun refinedSignAt(polynomial: Polynomial, coordinates: Map<Int, AlgebraicReal>): Int? = try {
        refineSign(polynomial, coordinates)
    } catch (_: PolynomialResourceLimit) {
        null
    }

    private fun refineSign(polynomial: Polynomial, coordinates: Map<Int, AlgebraicReal>): Int? {
        val origins = ArrayList<AlgebraicReal>()
        val point = HashMap<Int, AlgebraicReal>()
        for (id in polynomial.variables) {
            arithmetic.step()
            val value = coordinates.getValue(id)
            if (value.definingPolynomial.sparse) return null
            point[id] = value
            if (value.rational != null) continue
            val origin = value.image?.base ?: value
            if (origins.none { sameIndexedRoot(it, origin) }) origins.add(origin)
        }
        if (origins.size < 2) return null
        repeat(ALGEBRAIC_SIGN_REFINEMENTS) {
            for (id in polynomial.variables) point[id] = refine(point.getValue(id))
            enclosedSignAt(polynomial, point)?.let { return it }
        }
        return null
    }

    fun enclosedSignAt(polynomial: Polynomial, coordinates: Map<Int, AlgebraicReal>): Int? =
        arithmetic.execution.operation {
            enclosedSign {
                encloseAt(polynomial) { variable, exponent ->
                    intervalPower(coordinates.getValue(variable).interval, exponent)
                }
            }
        }

    fun pointEvaluation(coordinates: Map<Int, AlgebraicReal>): PointEvaluation = arithmetic.execution.operation {
        PointEvaluation(coordinates)
    }

    inner class PointEvaluation internal constructor(coordinates: Map<Int, AlgebraicReal>) {
        private val point = buildMap {
            arithmetic.step()
            for ((id, value) in coordinates) {
                arithmetic.step()
                put(id, value)
            }
        }
        private val powers = HashMap<Pair<Int, Int>, AlgebraicReal>()
        private var constantPoint: AffineLineEvaluation.Point? = null
        private var classified = false
        val coordinateCount: Int get() = point.size

        fun coordinate(variable: Int): AlgebraicReal = point.getValue(variable)

        fun evaluate(polynomial: Polynomial): AlgebraicReal =
            arithmetic.execution.operation {
                capturedConstantPoint()?.evaluate(polynomial)
                    ?: sparseCoordinate(polynomial, point)?.let { (image, root) -> evaluate(image, root) }
                    ?: evaluateAt(polynomial, ::power)
            }

        fun signAt(polynomial: Polynomial): Int = arithmetic.execution.operation {
            capturedConstantPoint()?.let { return@operation sign(it.evaluate(polynomial)) }
            sparseCoordinate(polynomial, point)?.let { (image, root) ->
                return@operation signAtValue(image, root)
            }
            enclosedSign {
                encloseAt(polynomial) { variable, exponent -> intervalPower(coordinate(variable).interval, exponent) }
            } ?: sign(evaluateAt(polynomial, ::power))
        }

        private fun capturedConstantPoint(): AffineLineEvaluation.Point? {
            arithmetic.step()
            if (classified) return constantPoint
            val base = ArrayList<BigFraction>()
            for (id in 0 until point.size) {
                arithmetic.step()
                val value = point[id]?.rational
                if (value == null) {
                    arithmetic.step()
                    classified = true
                    return null
                }
                base.add(value)
            }
            val direction = List(base.size) {
                arithmetic.step()
                BigFraction.ZERO
            }
            val completed = AffineLineEvaluation(base, direction, this@AlgebraicArithmetic)
                .at(rational(BigFraction.ZERO))
            arithmetic.step()
            constantPoint = completed
            classified = true
            return completed
        }

        private fun power(variable: Int, exponent: Int): AlgebraicReal {
            arithmetic.step()
            val key = variable to exponent
            powers[key]?.let { return it }
            val value = this@AlgebraicArithmetic.power(coordinate(variable), exponent)
            arithmetic.step()
            powers[key] = value
            return value
        }
    }

    private fun sparseCoordinate(
        polynomial: Polynomial,
        coordinates: Map<Int, AlgebraicReal>,
    ): Pair<RationalPolynomial, AlgebraicReal>? {
        val variable = polynomial.wideUnivariateVariable ?: return null
        val root = coordinates[variable]?.takeIf { it.definingPolynomial.sparse } ?: return null
        return extract(polynomial, variable) to root
    }

    private inline fun evaluateAt(
        polynomial: Polynomial,
        power: (Int, Int) -> AlgebraicReal,
    ): AlgebraicReal {
        var result = rational(BigFraction.ZERO)
        for ((monomial, coefficient) in polynomial.terms) {
            arithmetic.step()
            var term = rational(coefficient)
            for (variable in monomial.variables) {
                term = multiply(term, power(variable, monomial.exponent(variable)))
            }
            result = add(result, term)
        }
        return result
    }

    fun specialize(polynomial: Polynomial, variable: Int, coordinates: Map<Int, AlgebraicReal>): AlgebraicPolynomial =
        arithmetic.execution.operation {
            val coefficients = arithmetic.coefficients(polynomial, variable)
            if (coefficients is SparseCoefficients<*>) {
                val zero = rational(BigFraction.ZERO)
                return@operation this.polynomial(coefficients.mapStored(zero, { it.rational?.isZero == true }) {
                    evaluate(it, coordinates)
                })
            }
            val captured = captureSpecialization(coefficients, coordinates)
                ?: return@operation this.polynomial(coefficients.map { evaluate(it, coordinates) })
            if (captured.base.definingPolynomial.sparse || captured.coefficients.any { it.sparse }) {
                return@operation this.polynomial(coefficients.map { evaluate(it, coordinates) })
            }
            val expressions = captured.coefficients
            var size = expressions.size
            while (size > 0 && signAt(expressions[size - 1], captured.base) == 0) size--
            return@operation AlgebraicPolynomial(AlgebraicSpecialization(captured.base, expressions.take(size)))
        }

    private fun captureSpecialization(
        coefficients: List<Polynomial>,
        coordinates: Map<Int, AlgebraicReal>,
    ): AlgebraicSpecialization? {
        var baseId: Int? = null
        for (coefficient in coefficients) {
            for (id in coefficient.variables) {
                arithmetic.step()
                if (requireNotNull(coordinates[id]).rational != null) continue
                if (baseId != null && baseId != id) return captureSharedSpecialization(coefficients, coordinates)
                baseId = id
            }
        }
        val id = baseId ?: return null
        val base = coordinates.getValue(id)
        val captured = coefficients.map { coefficient ->
            arithmetic.step()
            var remaining = coefficient
            for (other in coefficient.variables) {
                arithmetic.step()
                if (other == id) continue
                remaining = arithmetic.substitute(
                    remaining, other, Polynomial.constant(requireNotNull(coordinates.getValue(other).rational)),
                )
            }
            extract(remaining, id)
        }
        return AlgebraicSpecialization(base, captured)
    }

    private fun captureSharedSpecialization(
        coefficients: List<Polynomial>,
        coordinates: Map<Int, AlgebraicReal>,
    ): AlgebraicSpecialization? {
        return try {
            val origins = ArrayList<AlgebraicReal>()
            for (coefficient in coefficients) {
                for (id in coefficient.variables) {
                    arithmetic.step()
                    val value = coordinates.getValue(id)
                    if (value.rational != null) continue
                    val origin = value.image?.base ?: value
                    if (origins.none { sameIndexedRoot(it, origin) }) origins.add(origin)
                }
            }
            if (origins.isEmpty()) return null
            val root: AlgebraicReal
            val originExpressions: List<RationalPolynomial>?
            if (origins.size == 1) {
                root = origins[0]
                if (root.definingPolynomial.sparse) return null
                arithmetic.denseSize(root.definingPolynomial.degree)
                originExpressions = null
            } else {
                val extension = cachedExtension(origins) ?: return null
                root = extension.primitive
                originExpressions = extension.expressions
            }
            val modulus = root.definingPolynomial
            val coordinateExpressions = HashMap<Int, RationalPolynomial>()
            val captured = coefficients.map { coefficient ->
                evaluateInExtension(
                    coefficient, coordinates, origins, originExpressions, modulus, coordinateExpressions,
                )
            }
            AlgebraicSpecialization(root, captured)
        } catch (_: PolynomialResourceLimit) {
            // Optional shared images cannot exclude an admitted scalar coefficient representation.
            null
        }
    }

    private fun evaluateInExtension(
        coefficient: Polynomial,
        coordinates: Map<Int, AlgebraicReal>,
        origins: List<AlgebraicReal>,
        originExpressions: List<RationalPolynomial>?,
        modulus: RationalPolynomial,
        coordinateExpressions: MutableMap<Int, RationalPolynomial>,
    ): RationalPolynomial {
        var result = RationalPolynomial.ZERO
        for (term in coefficient.terms) {
            arithmetic.step()
            var scalar = term.coefficient
            var product = RationalPolynomial.ONE
            for (id in term.monomial.variables) {
                arithmetic.step()
                val exponent = term.monomial.exponent(id)
                val value = coordinates.getValue(id)
                val rationalValue = value.rational
                if (rationalValue != null) {
                    scalar *= rationalPower(rationalValue, exponent)
                    if (scalar.isZero) break
                } else {
                    val expression = coordinateExpressions.getOrPut(id) {
                        resolveExtensionCoordinate(value, origins, originExpressions, modulus)
                    }
                    val factor = modularPower(expression, exponent, modulus)
                    product = univariate.multiplyModulo(product, factor, modulus)
                }
            }
            if (!scalar.isZero) {
                val scaled = if (scalar == BigFraction.ONE) product else univariate.scale(product, scalar)
                result = univariate.add(result, scaled)
            }
        }
        return result
    }

    private fun modularPower(
        base: RationalPolynomial,
        exponent: Int,
        modulus: RationalPolynomial,
    ): RationalPolynomial {
        require(exponent >= 0)
        var result = RationalPolynomial.ONE
        var factor = base
        var remaining = exponent
        while (remaining != 0) {
            arithmetic.step()
            if (remaining and 1 != 0) {
                result = univariate.multiplyModulo(result, factor, modulus)
            }
            remaining = remaining ushr 1
            if (remaining != 0) {
                factor = univariate.multiplyModulo(factor, factor, modulus)
            }
        }
        return result
    }

    private fun resolveExtensionCoordinate(
        value: AlgebraicReal,
        origins: List<AlgebraicReal>,
        originExpressions: List<RationalPolynomial>?,
        modulus: RationalPolynomial,
    ): RationalPolynomial {
        if (originExpressions == null) return value.image?.polynomial ?: RationalPolynomial.X
        val origin = value.image?.base ?: value
        val originIndex = origins.indexOfFirst { sameIndexedRoot(it, origin) }
        val baseExpr = originExpressions[originIndex]
        val image = value.image ?: return baseExpr
        return univariate.compose(image.polynomial, baseExpr, modulus)
    }

    private fun captureSingleExpression(
        polynomial: Polynomial,
        coordinates: Map<Int, AlgebraicReal>,
    ): Pair<AlgebraicReal, RationalPolynomial>? = try {
        val captured = captureSpecialization(listOf(polynomial), coordinates)
        if (captured == null || captured.base.definingPolynomial.sparse || captured.coefficients[0].sparse) null
        else captured.base to captured.coefficients[0]
    } catch (_: PolynomialResourceLimit) {
        null
    }

    private fun allRational(polynomial: Polynomial, coordinates: Map<Int, AlgebraicReal>): Boolean {
        for (id in polynomial.variables) {
            arithmetic.step()
            if (requireNotNull(coordinates[id]) { "missing algebraic coordinate" }.rational == null) return false
        }
        return true
    }

    private fun evaluateRational(polynomial: Polynomial, coordinates: Map<Int, AlgebraicReal>): BigFraction {
        var result = BigFraction.ZERO
        for ((monomial, coefficient) in polynomial.terms) {
            arithmetic.step()
            var term = coefficient
            for (variable in monomial.variables) {
                arithmetic.step()
                val value = requireNotNull(coordinates[variable]?.rational) { "missing rational coordinate" }
                term *= rationalPower(value, monomial.exponent(variable))
            }
            result += term
        }
        return result
    }

    private fun rationalPower(value: BigFraction, exponent: Int): BigFraction {
        require(exponent >= 0)
        arithmetic.admitRationalPower(value, exponent)
        var result = BigFraction.ONE
        var base = value
        var remaining = exponent
        while (remaining != 0) {
            arithmetic.step()
            if (remaining and 1 != 0) result *= base
            remaining = remaining ushr 1
            if (remaining != 0) base *= base
        }
        return result
    }

    private fun cachedExtension(origins: List<AlgebraicReal>): SimpleExtension? {
        for (position in extensionCache.indices) {
            arithmetic.step()
            val entry = extensionCache[position]
            if (entry.bases.size != origins.size) continue
            var matches = true
            for (index in origins.indices) {
                if (!sameIndexedRoot(entry.bases[index], origins[index])) {
                    matches = false
                    break
                }
            }
            if (matches) {
                // Lifting returns to the tuples of a shared prefix, so eviction keeps the recently used ones.
                extensionCache.addLast(extensionCache.removeAt(position))
                return entry.extension
            }
        }
        val built = buildSimpleExtension(origins, this) ?: return null
        if (extensionCache.size >= ALGEBRAIC_EXTENSION_CACHE_CAPACITY) extensionCache.removeFirst()
        extensionCache.addLast(CachedExtension(origins.toList(), built))
        return built
    }

    internal fun selectSquareFree(
        polynomial: RationalPolynomial,
        enclosure: () -> RationalInterval,
    ): AlgebraicReal = arithmetic.execution.iterator(
        sequence { yield(selectRoot(polynomial, isSquareFree = true, enclosure = enclosure)) }.iterator(),
    ).complete()

    internal fun narrowDefiningPolynomial(value: AlgebraicReal, factor: RationalPolynomial): AlgebraicReal {
        val monicFactor = univariate.monic(factor)
        val chain = univariate.sturm(monicFactor)
        val negInf = univariate.variationsAtNegativeInfinity(chain)
        val posInf = univariate.variationsAtPositiveInfinity(chain)
        rememberRootCount(monicFactor, negInf - posInf)
        val lowerVariations = univariate.variations(chain, value.interval.lower)
        return AlgebraicReal(monicFactor, negInf - lowerVariations + 1, value.interval)
    }

    internal fun liftPolynomial(value: RationalPolynomial, variable: Int): Polynomial = lift(value, variable)

    internal fun extractPolynomial(value: Polynomial, variable: Int): RationalPolynomial = extract(value, variable)

    fun polynomial(coefficients: List<AlgebraicReal>): AlgebraicPolynomial = arithmetic.execution.operation {
        arithmetic.step()
        if (coefficients is SparseCoefficients<*>) {
            val nonzero = coefficients.mapStored(rational(BigFraction.ZERO), { sign(it) == 0 }) { it }

            @Suppress("UNCHECKED_CAST")
            val sparse = nonzero as SparseCoefficients<AlgebraicReal>
            return@operation AlgebraicPolynomial(sparse.trimTo(sparse.storedDegree + 1))
        }
        var size = coefficients.size
        while (size > 0 && sign(coefficients[size - 1]) == 0) size--
        return@operation AlgebraicPolynomial(coefficients.take(size))
    }

    fun evaluate(polynomial: AlgebraicPolynomial, value: AlgebraicReal): AlgebraicReal =
        arithmetic.execution.operation {
            var result = rational(BigFraction.ZERO)
            val coefficients = polynomial.coefficients(this)
            if (coefficients is SparseCoefficients<*>) {
                rationalCoefficients(coefficients)?.let { return@operation evaluate(it, value) }
                if (coefficients.isEmpty()) return@operation result
                var degree = coefficients.lastIndex
                result = coefficients[degree]
                for (position in coefficients.storedCount - 2 downTo 0) {
                    val next = coefficients.degreeAt(position)
                    result = add(multiply(result, power(value, degree - next)), coefficients[next])
                    degree = next
                }
                return@operation if (degree == 0) result else multiply(result, power(value, degree))
            }
            for (coefficient in coefficients.asReversed()) {
                result = add(multiply(result, value), coefficient)
            }
            return@operation result
        }

    fun signAt(polynomial: AlgebraicPolynomial, value: AlgebraicReal): Int =
        arithmetic.execution.operation {
            val coefficients = polynomial.coefficients(this)
            if (coefficients is SparseCoefficients<*>) {
                rationalCoefficients(coefficients)?.let { return@operation signAt(it, value) }
                return@operation sign(evaluate(polynomial, value))
            }
            enclosedSign {
                var result = RationalInterval(BigFraction.ZERO, BigFraction.ZERO)
                for (coefficient in coefficients.asReversed()) {
                    arithmetic.step()
                    result = intervalAdd(intervalMultiply(result, value.interval), coefficient.interval)
                }
                result
            } ?: sign(evaluate(polynomial, value))
        }

    fun roots(polynomial: AlgebraicPolynomial): List<AlgebraicReal> =
        arithmetic.execution.operation { prepareRoots(polynomial).complete() }

    fun prepareRoots(polynomial: AlgebraicPolynomial): Iterator<List<AlgebraicReal>?> =
        arithmetic.execution.iterator(sequence {
            arithmetic.step()
            require(!polynomial.isZero) { "zero polynomial has no finite root list" }
            if (polynomial.degree == 0) {
                yield(emptyList())
                return@sequence
            }
            polynomial.specialization?.let {
                yield(resumeArithmetic(CorrelatedAlgebraicRoots(this@AlgebraicArithmetic).prepareRoots(it)))
                return@sequence
            }
            // Independent coefficient conjugates give a superset of roots. The leading coefficient's
            // annihilator excludes zero, ensuring every conjugate polynomial retains positive degree.
            val coefficients = polynomial.coefficients(this@AlgebraicArithmetic)
            rationalCoefficients(coefficients)?.let {
                if (!it.sparse) arithmetic.denseSize(polynomial.degree)
                yield(resumeArithmetic(prepareRoots(it)))
                return@sequence
            }
            val variable = coefficients.size
            val terms = buildList {
                coefficients.forEachStored { index, coefficient ->
                    arithmetic.step()
                    val scalar = coefficient.rational
                    if (scalar?.isZero != true) {
                        val powers =
                            if (scalar == null) mapOf(index to 1, variable to index) else mapOf(variable to index)
                        add(PolynomialTerm(Monomial.of(powers), scalar ?: BigFraction.ONE))
                    }
                }
            }
            var relation = Polynomial.of(terms)
            coefficients.forEachStored { index, coefficient ->
                if (coefficient.rational != null) return@forEachStored
                var defining = coefficient.definingPolynomial
                if (index == polynomial.degree && defining[0].isZero) {
                    defining = univariate.divideExact(defining, RationalPolynomial.X)
                }
                relation = resumeArithmetic(arithmetic.prepareResultant(lift(defining, index), relation, index))
            }
            val annihilator = extract(relation, variable)
            val candidates = resumeArithmetic(prepareRoots(annihilator))
            val checked = ArrayList<AlgebraicReal>()
            for ((index, candidate) in candidates.withIndex()) {
                if (signAt(polynomial, candidate) == 0) checked.add(candidate)
                if ((index + 1) % 32 == 0) yield(null)
            }
            yield(checked)
        }.iterator())

    private fun <T : Any> Iterator<T?>.complete(): T {
        while (true) next()?.let { return it }
    }

    private fun rationalCoefficients(coefficients: List<AlgebraicReal>): RationalPolynomial? {
        if (coefficients is SparseCoefficients<*>) {
            return RationalPolynomial(coefficients.mapStored(BigFraction.ZERO, { it.isZero }) {
                arithmetic.step()
                it.rational ?: return null
            })
        }
        val rational = ArrayList<BigFraction>()
        for (coefficient in coefficients) {
            arithmetic.step()
            rational.add(coefficient.rational ?: return null)
        }
        return RationalPolynomial(rational)
    }

    private fun select(polynomial: RationalPolynomial, enclosure: () -> RationalInterval): AlgebraicReal =
        arithmetic.execution.iterator(sequence { yield(selectRoot(polynomial, enclosure = enclosure)) }.iterator())
            .complete()

    private suspend fun SequenceScope<AlgebraicReal?>.selectRoot(
        polynomial: RationalPolynomial,
        isSquareFree: Boolean = false,
        enclosure: () -> RationalInterval,
    ): AlgebraicReal {
        val defining = if (isSquareFree) univariate.monic(polynomial)
        else resumeArithmetic(univariate.prepareSquareFree(polynomial))
        check(defining.degree > 0) { "annihilator has no real root" }
        if (defining.degree == 1) {
            val root = defining[0].negated() * defining[1].reciprocal()
            return rational(root)
        }
        val chain = resumeArithmetic(univariate.prepareSquareFreeSturm(defining))
        val negInfVariations = univariate.variationsAtNegativeInfinity(chain)
        val posInfVariations = univariate.variationsAtPositiveInfinity(chain)
        val totalRoots = negInfVariations - posInfVariations
        check(totalRoots > 0) { "annihilator has no real root" }
        rememberRootCount(defining, totalRoots)
        var narrowed: RationalInterval? = null
        while (true) {
            arithmetic.step()
            val candidate = enclosure()
            val interval = narrowed?.let {
                val lower = if (it.lower >= candidate.lower) it.lower else candidate.lower
                val upper = if (it.upper <= candidate.upper) it.upper else candidate.upper
                RationalInterval(lower, upper)
            } ?: candidate
            narrowed = interval
            if (interval.isPoint) {
                check(univariate.evaluate(defining, interval.lower).isZero) { "root enclosure lost its annihilator" }
                return rational(interval.lower)
            }
            val lowerZero = univariate.evaluate(defining, interval.lower).isZero
            val upperZero = univariate.evaluate(defining, interval.upper).isZero
            val lowerVariations = univariate.variations(chain, interval.lower)
            val upperVariations = univariate.variations(chain, interval.upper)
            val closedCount = lowerVariations - upperVariations + if (lowerZero) 1 else 0
            check(closedCount > 0) { "root enclosure lost its annihilator" }
            if (closedCount == 1) {
                if (lowerZero) return rational(interval.lower)
                if (upperZero) return rational(interval.upper)
                val rootIndex = negInfVariations - lowerVariations + 1
                return AlgebraicReal(defining, rootIndex, interval)
            }
            yield(null)
        }
    }

    private fun lift(value: RationalPolynomial, variable: Int): Polynomial = Polynomial.of(buildList {
        value.forEachCoefficient { degree, coefficient ->
            arithmetic.step()
            if (!coefficient.isZero) add(PolynomialTerm(Monomial.of(mapOf(variable to degree)), coefficient))
        }
    })

    private fun extract(value: Polynomial, variable: Int): RationalPolynomial {
        require(value.variables.all { it == variable })
        return RationalPolynomial(arithmetic.coefficients(value, variable)
            .mapStored(BigFraction.ZERO, { it.isZero }) { it.coefficient(Monomial.ONE) })
    }

    private fun enclose(polynomial: RationalPolynomial, interval: RationalInterval): RationalInterval {
        var result = RationalInterval(BigFraction.ZERO, BigFraction.ZERO)
        val coefficients = polynomial.coefficients
        if (coefficients is SparseCoefficients<*>) {
            if (coefficients.isEmpty()) return result
            var degree = coefficients.lastIndex
            val leading = coefficients[degree]
            result = RationalInterval(leading, leading)
            for (position in coefficients.storedCount - 2 downTo 0) {
                val next = coefficients.degreeAt(position)
                val coefficient = coefficients[next]
                result = intervalAdd(intervalMultiply(result, intervalPower(interval, degree - next)),
                    RationalInterval(coefficient, coefficient))
                degree = next
            }
            return intervalMultiply(result, intervalPower(interval, degree))
        }
        for (coefficient in coefficients.asReversed()) {
            arithmetic.step()
            result = intervalAdd(intervalMultiply(result, interval), RationalInterval(coefficient, coefficient))
        }
        return result
    }

    private inline fun enclosedSign(enclosure: () -> RationalInterval): Int? = try {
        arithmetic.step()
        val bounds = enclosure()
        when {
            bounds.lower.signum() > 0 -> 1
            bounds.upper.signum() < 0 -> -1
            bounds.isPoint && bounds.lower.isZero -> 0
            else -> null
        }
    } catch (_: PolynomialResourceLimit) {
        // Enclosures are optional certificates; the exact scalar route keeps its admission limits.
        null
    }

    private inline fun encloseAt(
        polynomial: Polynomial,
        power: (Int, Int) -> RationalInterval,
    ): RationalInterval {
        var result = RationalInterval(BigFraction.ZERO, BigFraction.ZERO)
        for ((monomial, coefficient) in polynomial.terms) {
            arithmetic.step()
            var term = RationalInterval(coefficient, coefficient)
            for (variable in monomial.variables) {
                arithmetic.step()
                term = intervalMultiply(term, power(variable, monomial.exponent(variable)))
            }
            result = intervalAdd(result, term)
        }
        return result
    }

    private fun intervalPower(interval: RationalInterval, exponent: Int): RationalInterval {
        arithmetic.step()
        if (exponent == 0) return RationalInterval(BigFraction.ONE, BigFraction.ONE)
        if (exponent < DENSE_COEFFICIENT_SLOTS) arithmetic.denseSize(exponent)
        val lower = endpointPower(interval.lower, exponent)
        val upper = endpointPower(interval.upper, exponent)
        if (exponent and 1 != 0) return RationalInterval(lower, upper)
        val minimum = if (interval.lower.signum() <= 0 && interval.upper.signum() >= 0) BigFraction.ZERO
        else if (lower <= upper) lower else upper
        return RationalInterval(minimum, if (lower >= upper) lower else upper)
    }

    private fun BigFraction.hasUnitPower(): Boolean = isZero || this == BigFraction.ONE || this == BigFraction.MINUS_ONE

    private fun endpointPower(value: BigFraction, exponent: Int): BigFraction = when {
        value.isZero || value == BigFraction.ONE -> value
        value == BigFraction.MINUS_ONE -> if (exponent and 1 == 0) BigFraction.ONE else value
        else -> arithmetic.power(Polynomial.constant(value), exponent).coefficient(Monomial.ONE)
    }

    private fun intervalAdd(left: RationalInterval, right: RationalInterval): RationalInterval =
        RationalInterval(left.lower + right.lower, left.upper + right.upper)

    private fun intervalMultiply(left: RationalInterval, right: RationalInterval): RationalInterval {
        arithmetic.step()
        val products = listOf(
            left.lower * right.lower, left.lower * right.upper, left.upper * right.lower, left.upper * right.upper,
        )
        return RationalInterval(
            products.reduce { a, b -> if (a <= b) a else b },
            products.reduce { a, b -> if (a >= b) a else b },
        )
    }
}
