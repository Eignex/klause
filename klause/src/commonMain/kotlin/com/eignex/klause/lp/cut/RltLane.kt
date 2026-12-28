package com.eignex.klause.lp.cut

import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.outwardAddUpper
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.util.SparseLongRow
import com.eignex.klause.util.sortedRowTerms
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.sortedKeys
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.nextUp
import kotlin.math.sqrt

// The arithmetic `RltSystem` multiplies rows in. A product cut is `row * h(x_k)` for the nonnegative bound factor
// `h(v) = v - lower(k)`, or `h(v) = upper(k) - v` when `fromUpper`, with every `x_j * x_k` replaced by its column.
// The accumulated row lives in the lane, so machine integers never box.
internal abstract class RltLane(
    val primal: DoubleArray,
    val isBinary: BooleanArray,
    feasibilityTolerance: Double,
    val tuning: CutTuning,
) {
    protected val violationTolerance: Double = cutViolationTolerance(feasibilityTolerance)
    private val efficacyFloor = minCutEfficacy(feasibilityTolerance, tuning.minCutEfficacy)
    protected var k: Int = -1
        private set
    protected var fromUpper: Boolean = false
        private set

    abstract fun accepts(row: RltLinearRow): Boolean

    // Resets the accumulated row to `-rhs * h(x_k) <= 0`. False when `x_k` lacks the bound or is fixed.
    protected abstract fun start(row: RltLinearRow): Boolean

    // Makes the coefficient at [t] the one the add functions scale. False when it is zero.
    protected abstract fun select(row: RltLinearRow, t: Int): Boolean

    // Adds `coefficient * factor * x_col`.
    protected abstract fun addScaled(col: Int, factor: Long)

    // Adds `coefficient * h(value) * x_col`.
    protected abstract fun addAtValue(col: Int, value: Long)

    // Adds `coefficient * value` to the left-hand side, negated when `fromUpper`.
    protected abstract fun addConstant(value: Long)

    // Adds `min(coefficient * x_j) * h(x_k)`, a sound relaxation of a product without a column. False when `x_j`
    // lacks the bound that attains the minimum.
    protected abstract fun addRelaxed(j: Int): Boolean

    // Null when the row is outside the lane's coefficient limits or the point does not violate it.
    protected abstract fun finish(row: RltLinearRow): RltCut?

    @Suppress("CyclomaticComplexMethod")
    open fun multiply(system: RltSystem, row: RltLinearRow, k: Int, fromUpper: Boolean): RltCut? {
        this.k = k
        this.fromUpper = fromUpper
        if (!start(row)) return null
        val orientation = if (fromUpper) -1L else 1L
        var hasProduct = false
        for (t in row.cols.indices) {
            if (!select(row, t)) continue
            val j = row.cols[t]
            if (j == k && isBinary[k]) {
                // `x_k * x_k = x_k`, so the term is linear in `x_k` with the bound factor taken at 1.
                hasProduct = true
                addAtValue(k, 1L)
                continue
            }
            val rep = system.lookupProduct(k, j)
            if (rep == null) {
                if (!addRelaxed(j)) return null
                continue
            }
            hasProduct = true
            val ck = if (rep.colA == k) rep.ca else rep.cb
            val cj = if (rep.colA == k) rep.cb else rep.ca
            addScaled(rep.wCol, orientation * rep.sign)
            if (ck != 0L) addScaled(k, orientation * ck)
            addAtValue(j, cj)
            if (rep.c0 != 0L) addConstant(rep.c0)
        }
        return if (hasProduct) finish(row) else null
    }

    protected fun efficacyOrNull(cols: IntArray, coeffs: DoubleArray, rhs: Double): Double? {
        var lhs = 0.0
        var normSq = 0.0
        for (i in cols.indices) {
            lhs += coeffs[i] * primal[cols[i]]
            normSq += coeffs[i] * coeffs[i]
        }
        val violation = lhs - rhs
        if (!violation.isFinite() || violation <= violationTolerance * maxOf(1.0, abs(rhs))) return null
        val efficacy = violation / sqrt(normSq)
        return if (efficacy.isFinite() && efficacy > efficacyFloor) efficacy else null
    }
}

// Outward-rounded binary64 intervals; the cut's right-hand side absorbs every enclosure width.
internal class NumericalRltLane(
    primal: DoubleArray,
    private val lowerBounds: DoubleArray,
    private val upperBounds: DoubleArray,
    isBinary: BooleanArray,
    feasibilityTolerance: Double,
    tuning: CutTuning = CutTuning.DEFAULT,
) : RltLane(primal, isBinary, feasibilityTolerance, tuning) {
    private val coefficients = MutableIntObjectMap<RealBox>()
    private var rhs = RealBox.ZERO
    private var bound = RealBox.ZERO
    private var coefficient = RealBox.ZERO
    private var slackMultiplier = 0.0

    override fun accepts(row: RltLinearRow): Boolean = row.rhs.isFinite()

    override fun start(row: RltLinearRow): Boolean {
        val lower = lowerBounds[k]
        val upper = upperBounds[k]
        val value = if (fromUpper) upper else lower
        if (!value.isFinite()) return false
        val bounded = lower.isFinite() && upper.isFinite()
        if (bounded && upper - lower <= violationTolerance) return false
        slackMultiplier = when {
            !row.readsSlack -> 0.0
            bounded -> (upper - lower).coerceAtLeast(1.0)
            else -> Double.POSITIVE_INFINITY
        }
        bound = RealBox.point(value)
        val rowRhs = row.rhsBox ?: RealBox.point(row.rhs)
        val product = rowRhs.timesOutward(bound)
        coefficients.clear()
        add(k, if (fromUpper) rowRhs else rowRhs.negate())
        rhs = if (fromUpper) product else product.negate()
        return true
    }

    override fun select(row: RltLinearRow, t: Int): Boolean {
        coefficient = row.coeffBoxes?.get(t) ?: RealBox.point(row.coeffs[t])
        return !coefficient.isZero()
    }

    override fun addScaled(col: Int, factor: Long) =
        add(col, coefficient.timesOutward(RealBox.point(factor.toDouble())))

    override fun addAtValue(col: Int, value: Long) {
        val point = RealBox.point(value.toDouble())
        val factor = if (fromUpper) bound.minusOutward(point) else point.minusOutward(bound)
        add(col, coefficient.timesOutward(factor))
    }

    override fun addConstant(value: Long) {
        val constant = coefficient.timesOutward(RealBox.point(value.toDouble()))
        rhs = if (fromUpper) rhs.plusOutward(constant) else rhs.minusOutward(constant)
    }

    override fun addRelaxed(j: Int): Boolean {
        val lower = lowerBounds[j]
        val upper = upperBounds[j]
        if (coefficient.upper > 0.0 && !lower.isFinite()) return false
        if (coefficient.lower < 0.0 && !upper.isFinite()) return false
        val range = when {
            coefficient.lower >= 0.0 -> RealBox.point(lower)
            coefficient.upper <= 0.0 -> RealBox.point(upper)
            else -> RealBox(lower, upper)
        }
        val least = coefficient.timesOutward(range).lower
        if (!least.isFinite()) return false
        if (least == 0.0) return true
        val leastBox = RealBox.point(least)
        val atBound = leastBox.timesOutward(bound)
        add(k, if (fromUpper) leastBox.negate() else leastBox)
        rhs = if (fromUpper) rhs.minusOutward(atBound) else rhs.plusOutward(atBound)
        return true
    }

    @Suppress("CyclomaticComplexMethod")
    override fun finish(row: RltLinearRow): RltCut? {
        if (coefficients.size < 2 || !rhs.upper.isFinite()) return null
        val cols = coefficients.sortedKeys()
        val coeffs = DoubleArray(cols.size)
        var cutRhs = rhs.upper
        var minAbs = Double.POSITIVE_INFINITY
        var maxAbs = 0.0
        for (i in cols.indices) {
            val box = coefficients.getValue(cols[i])
            if (!box.lower.isFinite() || !box.upper.isFinite()) return null
            val mid = box.midpoint()
            if (!mid.isFinite()) return null
            val error = maxOf(mid - box.lower, box.upper - mid)
            if (error > 0.0) {
                val lower = lowerBounds[cols[i]]
                val upper = upperBounds[cols[i]]
                if (!lower.isFinite() || !upper.isFinite()) return null
                val termError = (error * maxOf(abs(lower), abs(upper))).nextUp()
                if (!termError.isFinite()) return null
                cutRhs = outwardAddUpper(cutRhs, termError)
                if (!cutRhs.isFinite()) return null
            }
            val magnitude = abs(mid)
            if (magnitude < MODEL_CUT_MIN_COEFF || magnitude > MODEL_CUT_MAX_COEFF) return null
            minAbs = minOf(minAbs, magnitude)
            maxAbs = maxOf(maxAbs, magnitude)
            coeffs[i] = mid
        }
        if (maxAbs / minAbs > MODEL_CUT_MAX_DYNAMISM) return null
        val efficacy = efficacyOrNull(cols, coeffs, cutRhs) ?: return null
        return RltCut(
            columns = cols,
            coefficients = coeffs,
            rhs = cutRhs,
            efficacy = efficacy,
            signature = scaledSignature(cols, coeffs, cutRhs),
            readsSlack = row.readsSlack,
            rowSource = row.rowSource,
            slackMultiplier = slackMultiplier,
        )
    }

    private fun add(col: Int, delta: RealBox) {
        if (delta.isZero()) return
        val next = coefficients[col]?.plusOutward(delta) ?: delta
        if (next.isZero()) coefficients.remove(col) else coefficients.put(col, next)
    }

    private fun RealBox.isZero(): Boolean = isPoint && lower == 0.0
}

// Exact rationals under a bit limit.
internal class ExactRltLane(
    primal: DoubleArray,
    private val lowerBounds: Array<BigFraction?>,
    private val upperBounds: Array<BigFraction?>,
    isBinary: BooleanArray,
    private val maxBits: Int,
    tuning: CutTuning,
) : RltLane(primal, isBinary, SIMPLEX_FEASIBILITY_TOLERANCE, tuning) {
    private val coefficients = MutableIntObjectMap<BigFraction>()
    private var rhs = BigFraction.ZERO
    private var bound = BigFraction.ZERO
    private var coefficient = BigFraction.ZERO

    override fun accepts(row: RltLinearRow): Boolean = row.exactCoeffs != null && row.exactRhs != null

    override fun start(row: RltLinearRow): Boolean {
        val lower = lowerBounds[k]
        val upper = upperBounds[k]
        bound = (if (fromUpper) upper else lower) ?: return false
        if (lower != null && upper != null && lower >= upper) return false
        val rowRhs = checkNotNull(row.exactRhs)
        val product = rowRhs * bound
        coefficients.clear()
        add(k, if (fromUpper) rowRhs else rowRhs.negated())
        rhs = if (fromUpper) product else product.negated()
        return true
    }

    override fun select(row: RltLinearRow, t: Int): Boolean {
        coefficient = checkNotNull(row.exactCoeffs)[t]
        return !coefficient.isZero
    }

    override fun addScaled(col: Int, factor: Long) = add(col, coefficient * BigFraction.ofLong(factor))

    override fun addAtValue(col: Int, value: Long) {
        val point = BigFraction.ofLong(value)
        add(col, coefficient * (if (fromUpper) bound - point else point - bound))
    }

    override fun addConstant(value: Long) {
        val constant = coefficient * BigFraction.ofLong(value)
        rhs = if (fromUpper) rhs + constant else rhs - constant
    }

    override fun addRelaxed(j: Int): Boolean {
        val attaining = (if (coefficient.signum() > 0) lowerBounds[j] else upperBounds[j]) ?: return false
        val least = coefficient * attaining
        if (least.isZero) return true
        add(k, if (fromUpper) least.negated() else least)
        rhs = if (fromUpper) rhs - least * bound else rhs + least * bound
        return true
    }

    override fun finish(row: RltLinearRow): RltCut? {
        if (coefficients.size < 2 || rhs.maxBitLength() > maxBits) return null
        val cols = coefficients.sortedKeys()
        val exact = cols.map { coefficients.getValue(it) }
        if (exact.any { it.maxBitLength() > maxBits }) return null
        val coeffs = DoubleArray(cols.size) { exact[it].toDouble() }
        val cutRhs = rhs.toDouble()
        val efficacy = efficacyOrNull(cols, coeffs, cutRhs) ?: return null
        return RltCut(
            columns = cols,
            coefficients = coeffs,
            rhs = cutRhs,
            efficacy = efficacy,
            signature = scaledSignature(cols, coeffs, cutRhs),
            exactCoefficients = exact,
            exactRhs = rhs,
        )
    }

    private fun add(col: Int, delta: BigFraction) {
        if (delta.isZero) return
        val next = coefficients[col]?.plus(delta) ?: delta
        if (next.isZero) coefficients.remove(col) else coefficients.put(col, next)
    }
}

// Checked machine integers; a product that overflows is dropped.
@Suppress("LongParameterList")
internal class LongRltLane(
    primal: DoubleArray,
    private val hasLower: BooleanArray,
    private val lowerBounds: LongArray,
    private val hasUpper: BooleanArray,
    private val upperBounds: LongArray,
    isBinary: BooleanArray,
    feasibilityTolerance: Double,
    tuning: CutTuning,
) : RltLane(primal, isBinary, feasibilityTolerance, tuning) {
    private val coefficients = MutableIntLongMap()
    private var rhs = 0L
    private var bound = 0L
    private var coefficient = 0L

    override fun accepts(row: RltLinearRow): Boolean = row.intCoeffs != null

    override fun multiply(system: RltSystem, row: RltLinearRow, k: Int, fromUpper: Boolean): RltCut? = try {
        super.multiply(system, row, k, fromUpper)
    } catch (_: CheckedLongOverflowException) {
        null
    }

    override fun start(row: RltLinearRow): Boolean {
        if (!(if (fromUpper) hasUpper[k] else hasLower[k])) return false
        if (hasLower[k] && hasUpper[k] && lowerBounds[k] >= upperBounds[k]) return false
        bound = if (fromUpper) upperBounds[k] else lowerBounds[k]
        val product = mulExact(row.intRhs, bound)
        coefficients.clear()
        add(k, if (fromUpper) row.intRhs else mulExact(-1L, row.intRhs))
        rhs = if (fromUpper) product else mulExact(-1L, product)
        return true
    }

    override fun select(row: RltLinearRow, t: Int): Boolean {
        coefficient = checkNotNull(row.intCoeffs)[t]
        return coefficient != 0L
    }

    override fun addScaled(col: Int, factor: Long) = add(col, mulExact(coefficient, factor))

    override fun addAtValue(col: Int, value: Long) =
        add(col, mulExact(coefficient, if (fromUpper) subExact(bound, value) else subExact(value, bound)))

    override fun addConstant(value: Long) {
        val constant = mulExact(coefficient, value)
        rhs = if (fromUpper) addExact(rhs, constant) else subExact(rhs, constant)
    }

    override fun addRelaxed(j: Int): Boolean {
        if (!(if (coefficient > 0L) hasLower[j] else hasUpper[j])) return false
        val least = mulExact(coefficient, if (coefficient > 0L) lowerBounds[j] else upperBounds[j])
        if (least == 0L) return true
        val atBound = mulExact(least, bound)
        add(k, if (fromUpper) mulExact(-1L, least) else least)
        rhs = if (fromUpper) subExact(rhs, atBound) else addExact(rhs, atBound)
        return true
    }

    override fun finish(row: RltLinearRow): RltCut? {
        if (coefficients.size < 2 || abs(rhs) > tuning.modelCutMaxIntRhs) return null
        val (cols, longs) = sortedRowTerms(coefficients)
        if (longs.any { abs(it) > tuning.modelCutMaxIntCoeff }) return null
        val coeffs = DoubleArray(longs.size) { longs[it].toDouble() }
        val cutRhs = rhs.toDouble()
        val efficacy = efficacyOrNull(cols, coeffs, cutRhs) ?: return null
        val signature = buildString {
            append(rhs)
            for (i in cols.indices) append(':').append(cols[i]).append(',').append(longs[i])
        }
        val terms = SparseLongRow.takeSorted(cols, longs)
        val cut = Cut(terms, Relation.LE, rhs, global = true, family = CutFamily.RLT)
        return RltCut(cols, coeffs, cutRhs, efficacy, signature, intCut = cut)
    }

    private fun add(col: Int, delta: Long) {
        if (delta == 0L) return
        val next = addExact(coefficients.getOrDefault(col, 0L), delta)
        if (next == 0L) coefficients.remove(col) else coefficients.put(col, next)
    }
}

private fun scaledSignature(cols: IntArray, coeffs: DoubleArray, rhs: Double): String {
    val scale = coeffs.maxOf { abs(it) }
    return buildString {
        append((rhs / scale * 1e6).toLong())
        for (i in cols.indices) {
            append(':').append(cols[i]).append(',').append((coeffs[i] / scale * 1e6).toLong())
        }
    }
}
