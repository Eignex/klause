package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.MIN_NORMAL
import com.eignex.klause.util.PollStride
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.negate
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLong
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.max
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round
import kotlin.math.sign

// Exact duals enter the float sums as their nearest doubles, each within an ulp.
private const val EXACT_DUAL_ROUNDING: Int = 2

internal enum class FloatDualVerdict {
    ACCEPTED,

    // Some reduced cost is wrong-signed beyond doubt under the duals checked.
    WRONG_SIGNED,
    REFUSED,
}

// Every wrong-signed reduced cost, basic columns included, improves the objective by at most its magnitude plus noise
// times its column's range; the total must stay within `tolerance` of the objective's size. `offset` is the minimized
// objective's constant held outside `model`, in source units. A column with no opposite bound spans the range its
// rows imply; a wrong sign beyond rounding on a column still unbounded rejects, however small.
internal fun floatDualFeasible(model: LpModel, result: FloatLpResult, offset: Double = 0.0): Boolean =
    floatDualVerdict(model, result, offset) == FloatDualVerdict.ACCEPTED

// With `exactDuals` the bound is taken for those duals instead of `result`'s. The Lagrangian bound holds for any
// duals, so exact duals change only which reduced costs are decided exactly:
// their doubles lie within an ulp of them, which two more units of rounding cover, and inside the band the exact
// value decides. Every column, basic included, is priced over its box or implied range so a residual on an
// unbounded basic column cannot hide an unbounded objective.
@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
internal fun floatDualVerdict(
    model: LpModel,
    result: FloatLpResult,
    offset: Double = 0.0,
    exactDuals: ExactDuals? = null,
): FloatDualVerdict {
    val refused = FloatDualVerdict.REFUSED
    val tolerance = floatEvidenceTolerance()
    if (model.exactState == null && !model.floatProjectionAuthoritative()) return refused
    if (exactDuals != null && model.exactState == null) return refused
    val exact = FloatEvidenceModel(model)
    val duals = exactDuals?.approximations ?: result.duals
    val status = result.basis.status
    if (duals.size != exact.m || status.size != exact.numVars || result.primal.size < exact.n) return refused
    // The float objective is the minimized source value, every model constant and bound shift included; the primal
    // is unshifted, so summing costs over it would count a shifted column twice. Reduced costs are in scaled units.
    val objective = (result.objective + offset) * exact.scale
    if (!objective.isFinite()) return refused
    val rows by lazy { RowView(exact) }
    val dualRounding = if (exactDuals == null) 0 else EXACT_DUAL_ROUNDING
    var wrongSigned = false
    // Nonbasic finite-range columns whose sign the doubles leave to their rounding, with whether each rests on a
    // bound: only a refusal needs their exact signs.
    val undecided = ArrayList<Pair<Int, Boolean>>()
    fun refusal(): FloatDualVerdict {
        if (!wrongSigned) {
            wrongSigned = undecided.any { (j, resting) ->
                (exactWrong(exact, duals, exactDuals, j, status[j], resting) ?: 1.0) > 0.0
            }
        }
        return if (wrongSigned) FloatDualVerdict.WRONG_SIGNED else refused
    }
    var improvement = 0.0
    for (j in 0 until exact.numVars) {
        val cost = exact.cost(j)
        if (exact.fixed(j)) continue
        var priced = 0.0
        var terms = abs(cost)
        var count = 1
        if (j < exact.n) {
            exact.forEachInColumn(j) { row, coefficient ->
                val term = coefficient * duals[row]
                priced += term
                terms += abs(term)
                count++
            }
        } else {
            priced = duals[j - exact.n]
            terms += abs(priced)
            count++
        }
        val reduced = cost - priced
        if (!reduced.isFinite()) return refusal()
        val lower = exact.lower(j)
        val upper = exact.upper(j)
        // A basic column's reduced cost is zero only up to the basis solve's residual, and a status resting on a
        // missing bound leaves the column free to move either way: both count over the whole box, and any nonzero
        // exact residual on an unbounded column refuses unless a row bounds it.
        val resting = when (status[j]) {
            VarStatus.AT_LOWER -> lower.isFinite()
            VarStatus.AT_UPPER -> upper.isFinite()
            else -> false
        }
        var wrong = when {
            !resting -> abs(reduced)
            status[j] == VarStatus.AT_LOWER -> -reduced
            else -> reduced
        }
        val rounding = (count + 4 + dualRounding) * (UNIT_ROUNDOFF * terms + Double.MIN_VALUE)
        val noise = max(rounding, minOf(DUAL_NOISE * terms, tolerance))
        if (wrong > rounding) wrongSigned = true
        var range = max(upper - lower, 0.0)
        if (range.isInfinite()) {
            // Within its rounding the double's sign says nothing: the exact reduced cost of these duals decides.
            if (wrong <= -rounding) continue
            if (wrong <= rounding) {
                wrong = exactWrong(exact, duals, exactDuals, j, status[j], resting) ?: return refusal()
                if (wrong > 0.0) wrongSigned = true
            }
            if (wrong <= 0.0) continue
            range = rows.impliedRange(j)
            if (range.isInfinite()) return refusal()
        } else if (exactDuals != null && status[j] != VarStatus.BASIC && wrong > -rounding && wrong <= rounding) {
            undecided += j to resting
        }
        improvement += (max(wrong, 0.0) + noise) * range
        if (!improvement.isFinite()) return refusal()
    }
    val limit = tolerance * max(1.0, abs(objective) - objectiveRounding(exact, result, offset))
    if (improvement > limit) return refusal()
    // The padded residuals decide cheaply; a point whose padding alone would refuse it has its residuals taken exactly.
    val weights = exactDuals?.magnitudes ?: result.duals
    val padded = dualResidualGap(exact, result, weights, padded = true) ?: return refusal()
    if (improvement + padded <= limit) return FloatDualVerdict.ACCEPTED
    val residual = dualResidualGap(exact, result, weights, padded = false) ?: return refusal()
    return if (improvement + residual <= limit) FloatDualVerdict.ACCEPTED else refusal()
}

// Σ|y(i)|·|A(i)·ẑ + s(i) − b(i)| over rows with a nonbasic slack; `duals` may be magnitude bounds. A residual below
// the source tolerance still counts once a large dual multiplies it; a basic slack leaves none. `padded` sums in
// doubles padded by rounding, otherwise exactly. Null when a nonbasic slack rests on no bound or a value is not finite.
private fun dualResidualGap(
    exact: FloatEvidenceModel,
    result: FloatLpResult,
    duals: DoubleArray,
    padded: Boolean,
): Double? = if (padded) paddedResidualGap(exact, result, duals) else exactResidualGap(exact, result, duals)

private fun nonbasicSlack(exact: FloatEvidenceModel, result: FloatLpResult, i: Int): BigFraction? {
    val column = exact.n + i
    exact.model.exactState?.model?.column(column)?.bounds?.let { bounds ->
        return when (result.basis.status[column]) {
            VarStatus.AT_LOWER -> bounds.lower?.number?.value
            VarStatus.AT_UPPER -> bounds.upper?.number?.value
            else -> BigFraction.ZERO
        }
    }
    return when (result.basis.status[column]) {
        VarStatus.AT_LOWER -> if (exact.lower(column).isFinite()) exact.model.exactLower(column) else null
        VarStatus.AT_UPPER -> if (exact.upper(column).isFinite()) exact.model.exactUpper(column) else null
        else -> BigFraction.ZERO
    }
}

private fun nonbasicSlackD(exact: FloatEvidenceModel, result: FloatLpResult, i: Int): Double? {
    val column = exact.n + i
    exact.model.exactState?.model?.column(column)?.bounds?.let { bounds ->
        return when (result.basis.status[column]) {
            VarStatus.AT_LOWER -> bounds.lower?.number?.approximation
            VarStatus.AT_UPPER -> bounds.upper?.number?.approximation
            else -> 0.0
        }
    }
    return when (result.basis.status[column]) {
        VarStatus.AT_LOWER -> exact.lower(column).takeIf { it.isFinite() }
        VarStatus.AT_UPPER -> exact.upper(column).takeIf { it.isFinite() }
        else -> 0.0
    }
}

// How far the float objective can overstate the true one: its summation's rounding over every priced term and the
// constants, in the scaled units the limit is taken in. The limit scales with the smaller size, never the larger.
private fun objectiveRounding(exact: FloatEvidenceModel, result: FloatLpResult, offset: Double): Double {
    val scale = exact.scale
    var magnitude = abs(exact.constant) + abs(offset * scale)
    for (j in 0 until exact.n) magnitude += abs(exact.cost(j) * result.primal[j])
    return (exact.n + 4) * UNIT_ROUNDOFF * magnitude
}

private fun exactResidualGap(exact: FloatEvidenceModel, result: FloatLpResult, duals: DoubleArray): Double? {
    // Only rows whose slack rests on a bound under a nonzero dual add to the gap, so only they need exact activity.
    val counted = BooleanArray(exact.m) { result.basis.status[exact.n + it] != VarStatus.BASIC && duals[it] != 0.0 }
    val activity = Array(exact.m) { BigFraction.ZERO }
    for (j in 0 until exact.n) {
        var needed = false
        exact.forEachInColumn(j) { row, _ -> if (counted[row]) needed = true }
        if (!needed) continue
        val shifted = (BigFraction.ofDouble(result.primal[j]) ?: return null) - exact.model.exactShift(j)
        if (shifted.isZero) continue
        exact.model.forEachRationalColumn(j) { row, coefficient ->
            if (counted[row]) activity[row] += coefficient * shifted
        }
    }
    var gap = 0.0
    for (i in 0 until exact.m) {
        if (!counted[i]) continue
        val slack = nonbasicSlack(exact, result, i) ?: return null
        val residual = magnitudeAbove(activity[i] + slack - exact.model.exactRhs(i)) ?: return null
        // The residual is already rounded up; the factor covers the product.
        gap += abs(duals[i]) * residual * (1 + 2 * UNIT_ROUNDOFF)
    }
    return gap * (1 + exact.m * UNIT_ROUNDOFF)
}

private fun paddedResidualGap(exact: FloatEvidenceModel, result: FloatLpResult, duals: DoubleArray): Double? {
    val activity = DoubleArray(exact.m)
    val magnitude = DoubleArray(exact.m)
    val terms = IntArray(exact.m)
    for (j in 0 until exact.n) {
        val origin = exact.origin(j)
        val shifted = result.primal[j] - origin
        exact.forEachInColumn(j) { row, a ->
            activity[row] += a * shifted
            magnitude[row] += abs(a) * (abs(result.primal[j]) + abs(origin))
            terms[row]++
        }
    }
    var gap = 0.0
    for (i in 0 until exact.m) {
        val slackColumn = exact.n + i
        if (result.basis.status[slackColumn] == VarStatus.BASIC || duals[i] == 0.0) continue
        val slack = nonbasicSlackD(exact, result, i) ?: return null
        val rhs = exact.rhs(i)
        val residual = abs(activity[i] + slack - rhs) +
            (terms[i] + 8) * UNIT_ROUNDOFF * (magnitude[i] + abs(slack) + abs(rhs))
        gap += abs(duals[i]) * residual
    }
    return gap
}

// How far column j's reduced cost under `duals`, taken as exact rationals, lies on the wrong side of `status` (both
// sides when it rests on no bound), rounded up to a double; null when a dual is not finite. `exactDuals`, when
// given, are the rationals `duals` approximate and are priced instead.
@Suppress("LongParameterList")
private fun exactWrong(
    exact: FloatEvidenceModel,
    duals: DoubleArray,
    exactDuals: ExactDuals?,
    j: Int,
    status: VarStatus,
    resting: Boolean,
): Double? {
    val reduced = if (exactDuals != null) {
        val (numerator, denominator) = exactDuals.reducedTimesDenominator(checkNotNull(exact.model.exactState).model, j)
        BigFraction.of(numerator, denominator * exactDuals.denominator)
    } else {
        var sum = exact.model.exactCost(j)
        if (j < exact.n) {
            var finite = true
            exact.model.forEachRationalColumn(j) { row, coefficient ->
                if (duals[row] == 0.0) return@forEachRationalColumn
                val dual = BigFraction.ofDouble(duals[row])
                if (dual == null) finite = false else sum -= coefficient * dual
            }
            if (!finite) return null
        } else {
            sum -= BigFraction.ofDouble(duals[j - exact.n]) ?: return null
        }
        sum
    }
    val wrong = when {
        !resting -> if (reduced.signum() < 0) reduced.negated() else reduced
        status == VarStatus.AT_LOWER -> reduced.negated()
        else -> reduced
    }
    return if (wrong.signum() <= 0) 0.0 else magnitudeAbove(wrong)
}

// Null past the double range. `BigFraction.toDouble` divides two doubles, so a denominator past 2^1024 reads a real
// magnitude as 0; this scales a 60-bit integer quotient by powers of two instead.
private fun magnitudeAbove(value: BigFraction): Double? =
    quotientAbove(if (value.signum() < 0) value.num.negate() else value.num, value.den)

// Rows as equalities Σ a(i, j)·z(j) + s(i) = b(i) with their activity extremes, implying a column's range from the
// other columns' bounds. Implied bounds include the rounding of their operands, so cancellation cannot understate a
// range.
internal class RowView(private val exact: FloatEvidenceModel, keepMembers: Boolean = true) {
    private val lower = DoubleArray(exact.numVars) { exact.lower(it) }
    private val upper = DoubleArray(exact.numVars) { exact.upper(it) }

    // Finite parts of each row's activity extremes, their absolute sums, how many terms are infinite, and the
    // row's term count.
    private val least = DoubleArray(exact.m)
    private val most = DoubleArray(exact.m)
    private val leastMagnitude = DoubleArray(exact.m)
    private val mostMagnitude = DoubleArray(exact.m)
    private val leastInfinite = IntArray(exact.m)
    private val mostInfinite = IntArray(exact.m)
    private val terms = IntArray(exact.m)

    // Each row's terms as `column shl 1` plus one when the coefficient is positive, its slack included.
    private val members = if (keepMembers) Array(exact.m) { IntArrayList() } else null

    init {
        for (i in 0 until exact.m) add(i, exact.n + i, 1.0)
        for (j in 0 until exact.n) exact.forEachInColumn(j) { row, a -> add(row, j, a) }
    }

    class Implied(val row: Int, val coefficient: Double, val value: Double)

    // Rows a reason can cite are preferred; another row serves only when none of them bounds `j`.
    fun impliedBy(j: Int, lowSide: Boolean): Implied? {
        var best: Implied? = null
        var bestCitable: Implied? = null
        fun offer(i: Int, a: Double) {
            val value = implied(i, j, a, lowSide)
            if (!value.isFinite()) return
            val candidate = Implied(i, a, value)
            if (best.let { it == null || lowSide == value > it.value }) best = candidate
            if (exact.rowCitable(i) && bestCitable.let { it == null || lowSide == value > it.value }) {
                bestCitable = candidate
            }
        }
        if (j >= exact.n) offer(j - exact.n, 1.0) else exact.forEachInColumn(j) { row, a -> offer(row, a) }
        return bestCitable ?: best
    }

    // Sides are 1 for lower, 2 for upper. `cache`, two slots per row, holds the first column cited through each row and
    // direction, so a row is scanned once per direction and a later column adds only the first column's read side.
    fun citeReads(implied: Implied, j: Int, lowSide: Boolean, cache: IntArray, cite: (Int, Int) -> Unit) {
        val fromMost = lowSide == implied.coefficient > 0
        val slot = 2 * implied.row + if (fromMost) 0 else 1
        val first = cache[slot]
        if (first == CITED_ALL || (first >= 0 && first ushr 1 == j)) return
        if (first >= 0) {
            citeRead(first, fromMost, cite)
            cache[slot] = CITED_ALL
            return
        }
        val terms = checkNotNull(members)[implied.row]
        for (k in 0 until terms.size) {
            if (terms[k] ushr 1 == j) cache[slot] = terms[k] else citeRead(terms[k], fromMost, cite)
        }
    }

    private fun citeRead(term: Int, fromMost: Boolean, cite: (Int, Int) -> Unit) {
        val column = term ushr 1
        val upperSide = fromMost == (term and 1 == 1)
        if (if (upperSide) upper[column].isFinite() else lower[column].isFinite()) cite(column, if (upperSide) 2 else 1)
    }

    private fun add(i: Int, j: Int, a: Double) {
        members?.get(i)?.add((j shl 1) or if (a > 0) 1 else 0)
        val low = if (a > 0) a * lower[j] else a * upper[j]
        val high = if (a > 0) a * upper[j] else a * lower[j]
        // A subnormal coefficient carries no relative accuracy, so its term is as good as unbounded.
        if (subnormal(a)) {
            leastInfinite[i]++
            mostInfinite[i]++
            terms[i]++
            return
        }
        if (low.isFinite()) {
            least[i] += low
            leastMagnitude[i] += abs(low)
        } else {
            leastInfinite[i]++
        }
        if (high.isFinite()) {
            most[i] += high
            mostMagnitude[i] += abs(high)
        } else {
            mostInfinite[i]++
        }
        terms[i]++
    }

    fun impliedRange(j: Int): Double = impliedBounds(j).let { max(it.second - it.first, 0.0) }

    fun impliedBounds(j: Int): Pair<Double, Double> {
        var low = lower[j]
        var high = upper[j]
        if (j >= exact.n) {
            low = max(low, implied(j - exact.n, j, 1.0, lowSide = true))
            high = minOf(high, implied(j - exact.n, j, 1.0, lowSide = false))
        } else {
            exact.forEachInColumn(j) { row, a ->
                low = max(low, implied(row, j, a, lowSide = true))
                high = minOf(high, implied(row, j, a, lowSide = false))
            }
        }
        return low to high
    }

    // One side of the interval row i implies for column j, (b(i) − the others' activity) / a(i, j), widened by
    // γ·(Σ|terms| + |b|)/|a| with γ covering the row's summation, the doubles standing in for its rationals, and
    // the division. The smallest double per operation covers terms that underflow, which a tiny a magnifies.
    private fun implied(i: Int, j: Int, a: Double, lowSide: Boolean): Double {
        // The low side of j comes from the others' greatest activity when a > 0, their least when a < 0.
        val fromMost = lowSide == a > 0
        if (subnormal(a)) return if (lowSide) Double.NEGATIVE_INFINITY else Double.POSITIVE_INFINITY
        val own = if (fromMost == a > 0) a * upper[j] else a * lower[j]
        val finite = if (fromMost) most[i] else least[i]
        val magnitude = if (fromMost) mostMagnitude[i] else leastMagnitude[i]
        val infinite = if (fromMost) mostInfinite[i] else leastInfinite[i]
        val unbounded = if (lowSide) Double.NEGATIVE_INFINITY else Double.POSITIVE_INFINITY
        val others = when {
            own.isFinite() -> if (infinite == 0) finite - own else return unbounded
            infinite == 1 -> finite
            else -> return unbounded
        }
        val rhs = exact.rhs(i)
        val bound = (rhs - others) / a
        val operations = terms[i] + 8
        val widening = (operations * UNIT_ROUNDOFF * (magnitude + abs(rhs)) + operations * Double.MIN_VALUE) / abs(a)
        return if (lowSide) bound - widening else bound + widening
    }

    private fun subnormal(a: Double): Boolean = a != 0.0 && abs(a) < MIN_NORMAL
}

private const val NONE_CITED: Int = -1

private const val CITED_ALL: Int = -2

// An unrounded source projection has the same numeric data as its exact working model. Rounded bounds or shifts
// require importing authority before solving; their projected feasible regions can differ.
internal fun LpModel.floatProjectionAuthoritative(): Boolean {
    if (exactState != null) return true
    if (!finiteExactInput()) return false
    val view = doubleView
    if (view != null) {
        val shifts = view.shifts.value
        return shifts.rows.isEmpty() && shifts.columns.isEmpty() && shifts.lowerColumns.isEmpty() &&
            view.exactObjConstant() == exactDouble(view.objConstant)
    }
    val exactRange = -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER
    return csc.colVal.all { it in exactRange } && rhs.all { it in exactRange } &&
        cost.all { it in exactRange } && loShift.all { it in exactRange } &&
        lower.indices.all { !hasLower[it] || lower[it] in exactRange } &&
        upper.indices.all { !hasUpper[it] || upper[it] in exactRange } && objConstant in exactRange
}

internal class FloatChildSide(val column: Int, val upper: Boolean, val side: Double)

internal class FloatEvidenceModel(val model: LpModel, private val child: FloatChildSide? = null) {
    private val source = model.exactState?.model
    val n: Int get() = model.n
    val m: Int get() = model.m
    val numVars: Int get() = model.numVars
    val scale: Double get() = source?.objective?.scale?.approximation ?: 1.0
    val constant: Double get() = source?.objective?.constant?.approximation ?: model.objConstantD
    val externalConstant: Double get() = source?.objective?.externalConstant?.approximation ?: 0.0

    fun cost(column: Int): Double = source?.objective?.cost(column)?.approximation ?: model.costD(column)
    fun rhs(row: Int): Double = source?.rhs(row)?.approximation ?: model.rhsD(row)
    fun origin(column: Int): Double = source?.column(column)?.origin?.approximation ?: model.loShiftD(column)
    fun fixed(column: Int): Boolean = model.fixed(column)
    fun integral(column: Int): Boolean =
        column < n && (source?.column(column)?.integral ?: !model.colContinuous[column])
    fun hasLongOnlyData(): Boolean = source == null && model.doubleView == null

    fun globalEqualitySlack(row: Int): Double? {
        val slack = n + row
        val state = model.exactState
        if (state != null) {
            if (slack >= state.baseModel.numVars) return null
            val bounds = state.model.column(slack).bounds
            val lower = bounds.lower ?: return null
            val upper = bounds.upper ?: return null
            if (lower.strict || upper.strict || lower.premises != null || upper.premises != null) return null
            if (!bounds.fixed || bounds != state.baseModel.column(slack).bounds) return null
            return lower.number.approximation
        }
        if (model.rowStrict[row] || !model.fixed(slack)) return null
        return lower(slack)
    }

    fun rowCitable(i: Int): Boolean = source?.row(i)?.let { it.global || it.premises != null }
        ?: (model.rowGlobal.getOrElse(i) { false } || model.rowPremises.getOrNull(i) != null)

    fun lower(column: Int): Double {
        val sourceLower = if (model.hasFiniteLower(column)) model.lowerD(column) else Double.NEGATIVE_INFINITY
        val side = child
        return if (side != null && side.column == column && !side.upper) maxOf(sourceLower, side.side)
        else sourceLower
    }

    fun upper(column: Int): Double {
        val sourceUpper = if (model.hasFiniteUpper(column)) model.upperD(column) else Double.POSITIVE_INFINITY
        val side = child
        return if (side != null && side.column == column && side.upper) minOf(sourceUpper, side.side)
        else sourceUpper
    }

    inline fun forEachInColumn(column: Int, action: (Int, Double) -> Unit) {
        val exact = model.exactState?.model
        if (exact != null) {
            for (entry in exact.columnEntries(column)) action(entry.row, entry.number.approximation)
        } else {
            model.forEachInColumnD(column, action)
        }
    }

    // The rounding a column's combination under `ray` can carry when summed in binary64: zero when its coefficients are
    // doubles and no operation rounds.
    fun combinationError(column: Int, ray: DoubleArray, arithmetic: ExactDoubleArithmetic): Double {
        arithmetic.reset()
        var sum = 0.0
        var size = 0.0
        var terms = 0
        var represented = true
        fun add(weight: Double, coefficient: Double) {
            val term = arithmetic.product(weight, coefficient)
            sum = arithmetic.sum(sum, term)
            size += abs(term)
            terms++
        }
        val exact = source
        if (exact == null) {
            if (model.doubleView == null) {
                model.forEachInColumn(column) { row, value ->
                    if (ray[row] == 0.0) return@forEachInColumn
                    val approx = value.toDouble()
                    represented = represented && approx < Long.MAX_VALUE.toDouble() && approx.toLong() == value
                    add(ray[row], approx)
                }
            } else {
                model.forEachInColumnD(column) { row, a -> if (ray[row] != 0.0) add(ray[row], a) }
            }
        } else {
            for (entry in exact.columnEntries(column)) {
                if (ray[entry.row] == 0.0) continue
                represented = represented && entry.number.roundTripsThroughFloat()
                add(ray[entry.row], entry.number.approximation)
            }
        }
        if (represented && !arithmetic.rounded) return 0.0
        return (terms + 4) * UNIT_ROUNDOFF * size + terms * Double.MIN_VALUE
    }

    // Accept zero residual on an unsupported open side only when every participating input and operation preserves it
    // exactly in binary64.
    @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    fun residualIsZeroWithoutRounding(
        column: Int,
        duals: DoubleArray,
        arithmetic: ExactDoubleArithmetic,
        objectiveScale: Double = 1.0,
    ): Boolean {
        arithmetic.reset()
        val exact = source
        if (exact != null) {
            val cost = exact.objective.cost(column)
            if (!cost.roundTripsThroughFloat()) return false
            var residual = arithmetic.product(cost.approximation, objectiveScale)
            if (arithmetic.rounded) return false
            if (column < n) {
                for (entry in exact.columnEntries(column)) {
                    val dual = duals[entry.row]
                    if (dual == 0.0) continue
                    if (!entry.number.roundTripsThroughFloat()) return false
                    residual = arithmetic.sum(residual, -arithmetic.product(dual, entry.number.approximation))
                    if (arithmetic.rounded) return false
                }
            } else {
                residual = arithmetic.sum(residual, -duals[column - n])
            }
            return residual == 0.0 && !arithmetic.rounded
        }
        val view = model.doubleView
        if (view != null && view.inexactCoefficients) return false
        val rawCost = if (view == null) {
            val cost = model.cost[column]
            if (!cost.roundTripsThroughFloat()) return false
            cost.toDouble()
        } else {
            val cost = model.costD(column)
            if (!cost.isFinite()) return false
            cost
        }
        var residual = arithmetic.product(rawCost, objectiveScale)
        if (arithmetic.rounded) return false
        if (column < n) {
            var valid = true
            if (view == null) {
                model.forEachInColumn(column) { row, value ->
                    if (!valid) return@forEachInColumn
                    val dual = duals[row]
                    if (dual == 0.0) return@forEachInColumn
                    if (!value.roundTripsThroughFloat()) {
                        valid = false
                        return@forEachInColumn
                    }
                    residual = arithmetic.sum(residual, -arithmetic.product(dual, value.toDouble()))
                    if (arithmetic.rounded) valid = false
                }
            } else {
                model.forEachInColumnD(column) { row, a ->
                    if (!valid) return@forEachInColumnD
                    val dual = duals[row]
                    if (dual == 0.0) return@forEachInColumnD
                    if (!a.isFinite()) {
                        valid = false
                        return@forEachInColumnD
                    }
                    residual = arithmetic.sum(residual, -arithmetic.product(dual, a))
                    if (arithmetic.rounded) valid = false
                }
            }
            if (!valid) return false
        } else {
            residual = arithmetic.sum(residual, -duals[column - n])
        }
        return residual == 0.0 && !arithmetic.rounded
    }
}

private fun Long.roundTripsThroughFloat(): Boolean {
    val approx = toDouble()
    return approx < Long.MAX_VALUE.toDouble() && approx.toLong() == this
}

private fun ExactLpNumber.roundTripsThroughFloat(): Boolean =
    ieeeBits != null || exactLong()?.roundTripsThroughFloat() == true

// Shared by the certificates priced against one node model.
internal class FloatNodeView(
    model: LpModel,
    internal val cancellation: ExecutionControl = ExecutionControl.Never,
) {
    val finite: Boolean by lazy { model.finiteExactInput() }
    val evidence = FloatEvidenceModel(model)
    val rows = lazy { RowView(evidence) }
    val integralObjectiveRows = lazy { floatIntegralObjectiveRows(evidence, cancellation) }
}

// For `LpSolveContext.numericalDeductions`. L(y) = y·rhs + Σⱼ min_{[lⱼ,uⱼ]} dⱼ·zⱼ bounds the objective for any
// multipliers; summed in binary64, it is lowered by its rounding and a slack so float noise above an integer never
// rounds an integral bound up. A reduced cost beyond rounding prices and cites its minimizing side, storing a
// conservative lower bound on `|d_j| / scale` for reduced-cost fixing; one within rounding prices both and cites the
// finite ones. An open side is priced at the tightest single-row implied bound, citing that row and the sides it
// reads; a side no row bounds is accepted only when the reduced cost is zero without binary64 rounding. Reduced costs
// are in source units.
internal class FloatDeductionCertificate private constructor(
    private val model: LpModel,
    private val duals: DoubleArray,
    private val dualScale: Double,
    private val reduced: DoubleArray,
    private val sides: ByteArray,
    private val rows: BooleanArray,
    val lowerBound: Double,
    val continuousLowerBound: Double,
    private val integralRows: Lazy<IntArray?>,
) : LpDeductionCertificate {
    fun multiplier(row: Int): Double {
        val w = duals[row]
        if (dualScale == 1.0 || w == 0.0) return w
        val mag = (abs(w) / dualScale).nextUp()
        return if (w < 0.0) -mag else mag
    }
    fun reducedCost(col: Int): Double = reduced[col]
    fun isIntegralObjective(): Boolean = integralRows.value != null
    val roundedLowerBound: Double
        get() = if (isIntegralObjective()) ceil(lowerBound).let { if (it == 0.0) 0.0 else it } else lowerBound

    override fun extraCitedSides(col: Int): Int = sides[col].toInt()
    private val bound by lazy { checkNotNull(BigFraction.ofDouble(lowerBound)) }

    override fun belongsTo(model: LpModel, observer: LpCertificationObserver?): Boolean = model === this.model
    override fun exactMultipliers(): List<BigFraction> = duals.indices.map(::exactMultiplier)
    override fun exactMultiplier(row: Int): BigFraction = if (dualScale == 1.0) {
        checkNotNull(BigFraction.ofDouble(duals[row]))
    } else {
        checkNotNull(BigFraction.ofDouble(duals[row])) * checkNotNull(BigFraction.ofDouble(dualScale)).reciprocal()
    }
    override fun exactReducedCost(col: Int): BigFraction = checkNotNull(BigFraction.ofDouble(reduced[col]))
    override fun exactObjectiveBound(): BigFraction = bound
    override fun integralObjectiveRows(): IntArray? = integralRows.value?.copyOf()
    override fun dualNonzeroRow(row: Int): Boolean = duals[row] != 0.0 || rows[row]
    override fun reducedCostSign(col: Int): Int = sign(reduced[col]).toInt()
    override fun objectiveBoundCeil(extraConstant: Long): Long? {
        val ceiling = ceil(lowerBound)
        if (!ceiling.isFinite() || ceiling < Long.MIN_VALUE.toDouble() || ceiling >= Long.MAX_VALUE.toDouble()) {
            return null
        }
        return addExactOrNull(ceiling.toLong(), extraConstant)
    }
    override fun improvingGapNonNegative(improvingMax: Long, sourceConstant: Long): Boolean =
        gap(improvingMax.toDouble(), sourceConstant) >= 0.0
    override fun rationalFixingWork(col: Int, cutoff: BigFraction): Long = 0L
    override fun permitsMovement(col: Int, steps: Long, cutoff: Long, sourceConstant: Long): Boolean =
        permitsMovementWithinGap(col, steps, gap(cutoff.toDouble(), sourceConstant))
    override fun permitsMovementWithin(col: Int, steps: Long, gap: BigFraction): Boolean =
        gap.signum() >= 0 && permitsMovementWithinGap(col, steps, gapUpperDouble(gap))
    override fun fixStepsForGap(col: Int, gap: BigFraction): Long? =
        if (gap.signum() < 0) null else steps(col, gapUpperDouble(gap))
    override fun fixStepsAtCutoff(col: Int, cutoff: BigFraction, sourceConstant: Long): Long? =
        steps(col, gap(cutoff.toDouble(), sourceConstant))
    override fun fixSteps(col: Int, improvingMax: Long, sourceConstant: Long): Long? =
        steps(col, gap(improvingMax.toDouble(), sourceConstant))

    // Widened by the rounding of the conversions and the subtraction, so a fixing never moves past the cutoff.
    private fun gap(cutoff: Double, sourceConstant: Long): Double {
        val constant = sourceConstant.toDouble()
        return cutoff - constant - lowerBound + 4 * UNIT_ROUNDOFF * (abs(cutoff) + abs(constant) + abs(lowerBound))
    }

    private fun gapUpperDouble(gap: BigFraction): Double =
        if (gap.isZero) 0.0 else magnitudeAbove(gap) ?: Double.POSITIVE_INFINITY

    private fun permitsMovementWithinGap(col: Int, steps: Long, gap: Double): Boolean {
        if (!(gap >= 0.0)) return false
        if (steps <= 0L) return true
        val stepLower = steps.toDouble().let {
            if (it == Long.MAX_VALUE.toDouble() || it.toLong() > steps) it.nextDown() else it
        }
        val lowerProduct = (abs(reduced[col]) * stepLower).nextDown().coerceAtLeast(0.0)
        return lowerProduct <= gap
    }

    private fun steps(col: Int, gap: Double): Long? {
        val cost = abs(reduced[col])
        if (cost == 0.0 || !(gap >= 0.0)) return null
        val steps = floor((gap / cost).nextUp())
        return if (steps < Long.MAX_VALUE.toDouble()) steps.toLong() else null
    }

    internal class ChildBounds(
        private val model: LpModel,
        private val meter: LpProjectionMeter,
        private val retainDeductions: Boolean = true,
        private val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    ) {
        private val entries = (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n].toLong()

        // A row-implied interval for the parent holds in both restricted children.
        private val parentRows = lazy {
            if (retainDeductions) {
                meter.reserve(8L * entries + 8L * model.numVars + 12L * model.m,
                    24L * entries + 48L * model.numVars + 72L * model.m, matrix = false)
            } else {
                meter.reserve(7L * entries + 8L * model.numVars + 11L * model.m,
                    20L * entries + 48L * model.numVars + 48L * model.m, matrix = false)
            }
            RowView(FloatEvidenceModel(model), keepMembers = retainDeductions)
        }

        fun lowerBound(y: DoubleArray, side: FloatChildSide): Double? {
            if (model.exactState == null || !model.finiteExactInput() ||
                side.column !in 0 until model.n || !side.side.isFinite()
            ) return null
            val view = FloatEvidenceModel(model, side)
            if (view.lower(side.column) > view.upper(side.column)) return null
            if (retainDeductions) {
                meter.reserve(4L * entries + 12L * model.numVars + 8L * model.m,
                    64L * model.numVars + 24L * model.m, matrix = false)
            } else {
                meter.reserve(4L * entries + 10L * model.numVars + 8L * model.m,
                    55L * model.numVars + 15L * model.m, matrix = false)
            }
            val rows = lazy {
                meter.reserve(8L * entries + 4L * model.numVars + 4L * model.m,
                    16L * model.numVars + 24L * model.m, matrix = false)
                parentRows.value
            }
            return build(
                view, rows, y, arrayOf("INPUT"), retainDeductions = retainDeductions,
                feasibilityTolerance = feasibilityTolerance,
                onWork = { work -> meter.reserve(work, 0L, matrix = false) },
            ) { _, _, _, _, _, _, lowerBound, _ -> lowerBound }
        }
    }

    companion object {
        // Null when a reduced cost meets a side no row bounds without an exact binary64 zero residual.
        fun of(
            model: LpModel,
            y: DoubleArray,
            observer: LpCertificationObserver? = null,
            node: FloatNodeView = FloatNodeView(model),
            feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
            cancellation: ExecutionControl = node.cancellation,
            onWork: ((Long) -> Unit)? = null,
        ): FloatDeductionCertificate? {
            val timer = LpPhaseTimer(observer, LpSolvePhase.NODE_DEDUCTION)
            val declined = arrayOf("INPUT")
            var repairWork = 0L
            val chargeWork: (Long) -> Unit = { work ->
                if (work > 0L) {
                    repairWork += work
                    cancellation.charge(work)
                    onWork?.invoke(work)
                }
            }
            val certificate = if (node.finite) {
                build(
                    node.evidence, node.rows, y, declined, retainDeductions = true,
                    feasibilityTolerance = feasibilityTolerance,
                    cancellation = cancellation,
                    onWork = chargeWork,
                ) { checkedModel, duals, dualScale, reduced, sides, citedRows, lowerBound, continuousBound ->
                    FloatDeductionCertificate(
                        checkedModel, duals, dualScale, checkNotNull(reduced), checkNotNull(sides),
                        checkNotNull(citedRows), lowerBound, continuousBound, node.integralObjectiveRows,
                    )
                }
            } else null
            return certificate.also {
                timer.finish(if (it != null) "FLOAT_COMPLETE" else "FLOAT_${declined[0]}", work = repairWork)
            }
        }

        @Suppress("ReturnCount", "LongParameterList")
        private fun <T> build(
            view: FloatEvidenceModel, rows: Lazy<RowView>, y: DoubleArray, declined: Array<String>,
            retainDeductions: Boolean,
            feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
            cancellation: ExecutionControl = ExecutionControl.Never,
            onWork: ((Long) -> Unit)? = null,
            finish: (LpModel, DoubleArray, Double, DoubleArray?, ByteArray?, BooleanArray?, Double, Double) -> T,
        ): T? {
            val model = view.model
            if (y.size != model.m) return null
            val scale = view.scale
            if (!(scale > 0.0) || !scale.isFinite()) return null
            val duals = repairedDuals(view, y) ?: return null
            buildWithScale(
                view, rows, duals, 1.0, scale, declined, retainDeductions, feasibilityTolerance, finish,
            )?.let { return it }
            if (declined[0] == "OPEN_SIDE_ROUNDING") {
                scaledWholeDuals(duals)?.let { (objectiveScale, wholeDuals) ->
                    repairedDuals(view, wholeDuals, objectiveScale)?.let { repairedWhole ->
                        buildWithScale(
                            view, rows, repairedWhole, objectiveScale, scale, declined, retainDeductions,
                            feasibilityTolerance, finish,
                        )?.let { return it }
                    }
                }
            }
            if (declined[0] != "OPEN_SIDE_ROUNDING" && declined[0] != "OPEN_COLUMN") return null
            return buildWithNudgedOpenDuals(
                view, rows, duals, scale, declined, retainDeductions, feasibilityTolerance,
                cancellation, onWork, finish,
            )
        }

        // Nudges dual multipliers within slack feasibility so one-sided open columns with near-zero or tiny
        // wrong-sign reduced costs sit strictly on their finite side, then re-certifies from scratch via
        // `buildWithScale` so soundness never depends on the nudge heuristic. A two-stage reverse-BFS (active rows
        // first, then inactive rows) orders one-sided open columns by acyclic escape distance to bounded columns so
        // a single reverse sweep settles arbitrary coupling depth in linear time while funded by the solve's work.
        @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
        private fun <T> buildWithNudgedOpenDuals(
            view: FloatEvidenceModel,
            rows: Lazy<RowView>,
            initialDuals: DoubleArray,
            scale: Double,
            declined: Array<String>,
            retainDeductions: Boolean,
            feasibilityTolerance: Double,
            cancellation: ExecutionControl,
            onWork: ((Long) -> Unit)?,
            finish: (LpModel, DoubleArray, Double, DoubleArray?, ByteArray?, BooleanArray?, Double, Double) -> T,
        ): T? {
            fun chargeAndStopped(work: Long): Boolean {
                if (work > 0L) onWork?.invoke(work)
                if (cancellation()) {
                    declined[0] = "CANCELLED"
                    return true
                }
                return false
            }
            if (chargeAndStopped(0L)) return null
            val n = view.n
            val m = view.m
            val colPtr = view.model.doubleView?.colPtr ?: view.model.csc.colPtr
            val openSide = ByteArray(n)
            val blocking = BooleanArray(n)
            val remPos = IntArray(m)
            val remNeg = IntArray(m)
            val rowDeg = IntArray(m)
            var anyFailing = false
            var totalOpenEntries = 0
            var work = 0L
            for (j in 0 until n) {
                work++
                val openBelow = !view.lower(j).isFinite()
                val openAbove = !view.upper(j).isFinite()
                if (openBelow || openAbove) {
                    if (openBelow && openAbove) {
                        openSide[j] = 2
                        blocking[j] = true
                    } else {
                        openSide[j] = if (openAbove) 1 else -1
                        work += (colPtr[j + 1] - colPtr[j]).toLong()
                        val (d, error) = reducedCost(view, initialDuals, j, trackUnderflow = true, objectiveScale = 1.0)
                        if (!d.isFinite() || !error.isFinite()) return null
                        val target = maxOf(OPEN_COLUMN_NUDGE_FACTOR * error, OPEN_DUAL_MIN_TARGET)
                        val cap = openDualNudgeCap(feasibilityTolerance, target)
                        val safeMargin = if (openAbove) d - error else -d - error
                        blocking[j] = safeMargin <= cap
                        if (safeMargin <= 0.0) anyFailing = true
                    }
                    view.forEachInColumn(j) { row, a ->
                        work++
                        if (a == 0.0 || !a.isFinite()) return@forEachInColumn
                        if (openSide[j] == 1.toByte() || openSide[j] == (-1).toByte()) {
                            rowDeg[row]++
                            totalOpenEntries++
                        }
                        if (blocking[j]) {
                            if (openAbove) {
                                if (a > 0.0) remPos[row]++ else remNeg[row]++
                            }
                            if (openBelow) {
                                if (a < 0.0) remPos[row]++ else remNeg[row]++
                            }
                        }
                    }
                }
                if (work >= FLOAT_DUAL_REPAIR_POLL_BATCH) {
                    if (chargeAndStopped(work)) return null
                    work = 0L
                }
            }
            if (chargeAndStopped(work)) return null
            if (!anyFailing || totalOpenEntries == 0) return null
            val rowPtr = IntArray(m + 1)
            for (r in 0 until m) rowPtr[r + 1] = rowPtr[r] + rowDeg[r]
            val cursor = rowPtr.copyOf()
            val rowCols = IntArray(totalOpenEntries)
            val rowVals = DoubleArray(totalOpenEntries)
            work = 0L
            for (j in 0 until n) {
                if (openSide[j] != 1.toByte() && openSide[j] != (-1).toByte()) continue
                view.forEachInColumn(j) { row, a ->
                    work++
                    if (a == 0.0 || !a.isFinite()) return@forEachInColumn
                    val pos = cursor[row]++
                    rowCols[pos] = j
                    rowVals[pos] = a
                }
                if (work >= FLOAT_DUAL_REPAIR_POLL_BATCH) {
                    if (chargeAndStopped(work)) return null
                    work = 0L
                }
            }
            if (chargeAndStopped(work)) return null

            fun rowAllowsDir(row: Int, posDir: Boolean): Boolean {
                val slack = n + row
                val slackCost = view.cost(slack)
                val y0 = initialDuals[row]
                return if (posDir) {
                    view.upper(slack) != Double.POSITIVE_INFINITY || y0 < slackCost
                } else {
                    view.lower(slack) != Double.NEGATIVE_INFINITY || y0 > slackCost
                }
            }

            val settled = BooleanArray(n) { !blocking[it] }
            val escapeRow = IntArray(n) { -1 }
            val escapeCoeff = DoubleArray(n)
            val escapeOrder = IntArray(n)
            var orderSize = 0
            val enqueued = BooleanArray(2 * m)
            val queue = IntArray(2 * m)
            var qHead = 0
            var qTail = 0

            fun enqueueIfReady(row: Int, posDir: Boolean, activeOnly: Boolean) {
                val slot = (row shl 1) or if (posDir) 1 else 0
                if (enqueued[slot]) return
                if ((if (posDir) remPos[row] else remNeg[row]) != 0) return
                if (!rowAllowsDir(row, posDir)) return
                if (activeOnly && initialDuals[row] == 0.0 && view.lower(n + row) != view.upper(n + row)) return
                enqueued[slot] = true
                queue[qTail++] = slot
            }

            fun drainQueue(activeOnly: Boolean): Boolean {
                var bfsWork = 0L
                while (qHead < qTail) {
                    val slot = queue[qHead++]
                    val row = slot ushr 1
                    val posDir = (slot and 1) != 0
                    for (p in rowPtr[row] until rowPtr[row + 1]) {
                        bfsWork++
                        val j = rowCols[p]
                        if (settled[j]) continue
                        val a = rowVals[p]
                        val openAbove = openSide[j] > 0
                        val helps = if (openAbove) posDir == (a < 0.0) else posDir == (a > 0.0)
                        if (!helps) continue
                        settled[j] = true
                        escapeRow[j] = row
                        escapeCoeff[j] = a
                        escapeOrder[orderSize++] = j
                        view.forEachInColumn(j) { r2, a2 ->
                            bfsWork++
                            if (a2 == 0.0 || !a2.isFinite()) return@forEachInColumn
                            if (openAbove) {
                                if (a2 > 0.0) {
                                    if (--remPos[r2] == 0) enqueueIfReady(r2, true, activeOnly)
                                } else {
                                    if (--remNeg[r2] == 0) enqueueIfReady(r2, false, activeOnly)
                                }
                            } else {
                                if (a2 < 0.0) {
                                    if (--remPos[r2] == 0) enqueueIfReady(r2, true, activeOnly)
                                } else {
                                    if (--remNeg[r2] == 0) enqueueIfReady(r2, false, activeOnly)
                                }
                            }
                        }
                    }
                    if (bfsWork >= FLOAT_DUAL_REPAIR_POLL_BATCH) {
                        if (chargeAndStopped(bfsWork)) return false
                        bfsWork = 0L
                    }
                }
                return !chargeAndStopped(bfsWork)
            }

            for (activeOnly in booleanArrayOf(true, false)) {
                var seedWork = 0L
                for (row in 0 until m) {
                    seedWork++
                    enqueueIfReady(row, false, activeOnly)
                    enqueueIfReady(row, true, activeOnly)
                    if (seedWork >= FLOAT_DUAL_REPAIR_POLL_BATCH) {
                        if (chargeAndStopped(seedWork)) return null
                        seedWork = 0L
                    }
                }
                if (chargeAndStopped(seedWork)) return null
                if (!drainQueue(activeOnly)) return null
            }

            val nudged = initialDuals.copyOf()
            var changed = false
            var sweepWork = 0L
            for (idx in orderSize - 1 downTo 0) {
                val j = escapeOrder[idx]
                sweepWork += (colPtr[j + 1] - colPtr[j]).toLong() + 1L
                val openAbove = openSide[j] > 0
                val (d, error) = reducedCost(view, nudged, j, trackUnderflow = true, objectiveScale = 1.0)
                if (!d.isFinite() || !error.isFinite()) return null
                if ((openAbove && d > error) || (!openAbove && d < -error) ||
                    rows.value.impliedBy(j, lowSide = !openAbove) != null
                ) {
                    if (sweepWork >= FLOAT_DUAL_REPAIR_POLL_BATCH) {
                        if (chargeAndStopped(sweepWork)) return null
                        sweepWork = 0L
                    }
                    continue
                }
                val target = maxOf(OPEN_COLUMN_NUDGE_FACTOR * error, OPEN_DUAL_MIN_TARGET)
                val need = if (openAbove) target - d else target + d
                val maxNeed = openDualNudgeCap(feasibilityTolerance, target)
                if (!(need > 0.0) || !need.isFinite() || need > maxNeed) return null
                val wantYDotA = if (openAbove) -need else need
                val row = escapeRow[j]
                val a = escapeCoeff[j]
                val delta = wantYDotA / a
                val nextY = nudged[row] + delta
                if (!delta.isFinite() || !nextY.isFinite()) return null
                val slack = n + row
                val slackCost = view.cost(slack)
                val slackErr = 6.0 * UNIT_ROUNDOFF * (abs(slackCost) + abs(nextY)) + 6.0 * Double.MIN_VALUE
                val feasible = (
                    view.lower(slack) != Double.NEGATIVE_INFINITY ||
                        nextY == slackCost ||
                        nextY - slackCost > slackErr
                    ) && (
                    view.upper(slack) != Double.POSITIVE_INFINITY ||
                        nextY == slackCost ||
                        slackCost - nextY > slackErr
                    )
                if (!feasible) return null
                nudged[row] = nextY
                changed = true
                if (sweepWork >= FLOAT_DUAL_REPAIR_POLL_BATCH) {
                    if (chargeAndStopped(sweepWork)) return null
                    sweepWork = 0L
                }
            }
            if (chargeAndStopped(sweepWork)) return null
            if (!changed) return null
            return buildWithScale(
                view, rows, nudged, 1.0, scale, declined, retainDeductions, feasibilityTolerance, finish,
            )
        }

        @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod", "LongParameterList")
        private fun <T> buildWithScale(
            view: FloatEvidenceModel, rows: Lazy<RowView>, duals: DoubleArray, objectiveScale: Double,
            scale: Double, declined: Array<String>, retainDeductions: Boolean,
            feasibilityTolerance: Double,
            finish: (LpModel, DoubleArray, Double, DoubleArray?, ByteArray?, BooleanArray?, Double, Double) -> T,
        ): T? {
            val model = view.model
            var value = objectiveScale * view.constant
            var magnitude = abs(value)
            for (i in 0 until view.m) {
                value += duals[i] * view.rhs(i)
                magnitude += abs(duals[i] * view.rhs(i))
            }
            var margin = 0.0
            val reduced = if (retainDeductions) DoubleArray(view.numVars) else null
            val sides = if (retainDeductions) ByteArray(view.numVars) else null
            val citedRows = if (retainDeductions) BooleanArray(view.m) else null
            val cache = if (retainDeductions) IntArray(2 * view.m) { NONE_CITED } else null
            val openSideArithmetic = ExactDoubleArithmetic()

            // An open side is priced at the tightest bound one row implies; that row and each side the implied bound
            // reads are cited.
            fun implied(j: Int, lowSide: Boolean): Double? {
                val implied = rows.value.impliedBy(j, lowSide) ?: return null
                if (citedRows != null && sides != null && cache != null) {
                    citedRows[implied.row] = true
                    rows.value.citeReads(implied, j, lowSide, cache) { column, side ->
                        sides[column] = (sides[column].toInt() or side).toByte()
                    }
                }
                return implied.value
            }
            for (j in 0 until view.numVars) {
                val (d, error) = reducedCost(view, duals, j, trackUnderflow = true, objectiveScale = objectiveScale)
                if (!d.isFinite() || !error.isFinite()) {
                    declined[0] = "NONFINITE"
                    return null
                }
                val lower = view.lower(j)
                val upper = view.upper(j)
                if (abs(d) > error) {
                    val boxed = if (d > 0.0) lower else upper
                    declined[0] = if (j >= view.n) "OPEN_SLACK" else "OPEN_COLUMN"
                    val side = if (boxed.isFinite()) boxed else implied(j, d > 0.0) ?: return null
                    value += d * side
                    magnitude += abs(d * side)
                    margin += error * abs(side)
                    if (boxed.isFinite()) {
                        // Conservative lower bound on `|d_true| / (scale * objectiveScale)` for reduced-cost fixing.
                        val diff = (abs(d) - error).nextDown()
                        val safeMag = if (diff > 0.0) {
                            if (scale == 1.0 && objectiveScale == 1.0) {
                                diff
                            } else {
                                val denom = (scale.nextUp() * objectiveScale).nextUp()
                                if (denom.isFinite()) (diff / denom).nextDown().coerceAtLeast(0.0) else 0.0
                            }
                        } else {
                            0.0
                        }
                        if (safeMag > 0.0) {
                            reduced?.set(j, if (d > 0.0) safeMag else -safeMag)
                        } else if (sides != null) {
                            sides[j] = (sides[j].toInt() or if (d > 0.0) 1 else 2).toByte()
                        }
                    }
                    continue
                }
                // A sign within rounding prices both sides, and the finite box sides are cited. An unsupported open
                // side can only pass when the reduced cost is zero without binary64 rounding.
                val low = if (lower.isFinite()) lower else implied(j, true) ?: Double.NaN
                val high = if (upper.isFinite()) upper else implied(j, false) ?: Double.NaN
                if (low.isNaN() || high.isNaN()) {
                    if (view.residualIsZeroWithoutRounding(j, duals, openSideArithmetic, objectiveScale)) continue
                    declined[0] = "OPEN_SIDE_ROUNDING"
                    return null
                }
                margin += (abs(d) + error) * max(abs(low), abs(high))
                if (sides != null) sides[j] = (sides[j].toInt() or finiteSides(view, j)).toByte()
            }
            margin += (view.numVars + view.m + 4) * UNIT_ROUNDOFF * magnitude
            val scaledBound = value - margin
            val unscaled = if (objectiveScale == 1.0) scaledBound else (scaledBound / objectiveScale).nextDown()
            val source = model.objectiveD(unscaled)
            val continuousBound = source - 2 * UNIT_ROUNDOFF * abs(source)
            val lowerBound = continuousBound - integralObjectiveSlack(feasibilityTolerance) -
                integralObjectiveRelativeSlack(feasibilityTolerance) * abs(source)
            declined[0] = "NONFINITE"
            if (!lowerBound.isFinite()) return null
            return finish(model, duals, objectiveScale, reduced, sides, citedRows, lowerBound, continuousBound)
        }
    }
}

// The finite box sides of column `j`: bit 0 the lower, bit 1 the upper.
private fun finiteSides(view: FloatEvidenceModel, j: Int): Int =
    (if (view.lower(j).isFinite()) 1 else 0) or (if (view.upper(j).isFinite()) 2 else 0)

// Duals at noise level are dropped, and a one-sided slack's dual moves to its cost so the slack prices nothing:
// any multipliers bound the objective, and these keep the bound finite and the cited rows few.
private fun repairedDuals(view: FloatEvidenceModel, y: DoubleArray, objectiveScale: Double = 1.0): DoubleArray? {
    var largest = 0.0
    for (value in y) {
        if (!value.isFinite()) return null
        largest = max(largest, abs(value))
    }
    return DoubleArray(view.m) { i ->
        val slack = view.n + i
        val cost = objectiveScale * view.cost(slack)
        val dual = if (abs(y[i]) <= NEGLIGIBLE_DUAL * largest) 0.0 else y[i]
        val open = (view.lower(slack) == Double.NEGATIVE_INFINITY && dual < cost) ||
            (view.upper(slack) == Double.POSITIVE_INFINITY && dual > cost)
        if (open) cost else dual
    }
}

// Scales `duals` by `round(1 / smallest)` when that reciprocal is nearly whole, turning non-dyadic rational duals
// (such as `1/20`) into exact binary64 values that can cancel an open column's reduced cost without rounding.
@Suppress("ReturnCount")
private fun scaledWholeDuals(duals: DoubleArray): Pair<Double, DoubleArray>? {
    var smallest = Double.POSITIVE_INFINITY
    var largest = 0.0
    for (value in duals) {
        val mag = abs(value)
        if (!mag.isFinite()) return null
        if (mag > 0.0) {
            smallest = minOf(smallest, mag)
            largest = max(largest, mag)
        }
    }
    if (!smallest.isFinite() || largest == 0.0) return null
    val inverse = 1.0 / smallest
    val scale = round(inverse)
    if (!scale.isFinite() || !(scale > 1.0) || scale >= INTEGRAL_DOUBLE_LIMIT) return null
    if (abs(inverse - scale) > WHOLE_MULTIPLE_TOLERANCE * scale) return null
    if (!(largest * scale).isFinite()) return null
    val scaled = DoubleArray(duals.size) { i ->
        val product = duals[i] * scale
        val whole = round(product)
        when {
            duals[i] == 0.0 -> 0.0
            abs(product - whole) <= WHOLE_MULTIPLE_TOLERANCE * abs(product) -> if (whole == 0.0) 0.0 else whole
            else -> product
        }
    }
    return scale to scaled
}

// Column j's reduced cost under `y`, with the rounding its summation can carry.
private fun reducedCost(
    view: FloatEvidenceModel,
    y: DoubleArray,
    j: Int,
    trackUnderflow: Boolean = false,
    objectiveScale: Double = 1.0,
): Pair<Double, Double> {
    var d = objectiveScale * view.cost(j)
    var magnitude = abs(d)
    var terms = 1
    if (j >= view.n) {
        d -= y[j - view.n]
        magnitude += abs(y[j - view.n])
        terms++
    } else {
        view.forEachInColumn(j) { row, a ->
            d -= y[row] * a
            magnitude += abs(y[row] * a)
            terms++
        }
    }
    val operations = terms + 4.0
    val underflow = if (trackUnderflow) operations * Double.MIN_VALUE else 0.0
    return d to (operations * UNIT_ROUNDOFF * magnitude + underflow)
}

// Numerical counterpart of `certifyLpFarkas` using binary64 arithmetic alone (no exact rational
// elimination or re-checking). Oriented multipliers are folded in binary64 and verified directly
// against the live box with rounding error charged; columns whose sign binary64 cannot decide cite
// both finite sides, and any needed open side withholds the certificate.
internal class FloatFarkasCertificate private constructor(
    private val model: LpModel,
    val citedRows: IntArray,
    // Bit 0: lower bound cited; bit 1: upper bound cited.
    val citedSides: ByteArray,
) {
    fun belongsTo(model: LpModel): Boolean = model === this.model

    companion object {
        @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
        fun of(
            model: LpModel,
            ray: DoubleArray,
            cancellation: ExecutionControl = ExecutionControl.Never,
            feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
        ): FloatFarkasCertificate? {
            if (ray.size != model.m || !model.finiteExactInput(cancellation)) return null
            val evidenceTolerance = floatEvidenceTolerance(feasibilityTolerance)
            val normalized = normalizedRay(ray) ?: return null
            if (cancellation()) return null
            val view = FloatEvidenceModel(model)
            val rows = lazy { RowView(view) }
            val sign = farkasSign(view, normalized, rows, evidenceTolerance = evidenceTolerance) ?: return null
            if (cancellation()) return null
            val oriented = DoubleArray(ray.size) { sign * normalized[it] }
            foldOpenColumns(view, oriented, rows, openColumns(view))
            if (cancellation()) return null

            var activity = 0.0
            var magnitude = 0.0
            val citedRowList = IntArrayList()
            for (i in 0 until view.m) {
                val w = oriented[i]
                if (!w.isFinite()) return null
                if (w == 0.0) continue
                citedRowList.add(i)
                val rhs = view.rhs(i)
                if (!rhs.isFinite()) return null
                val term = w * rhs
                activity += term
                magnitude += abs(term)
            }
            if (citedRowList.isEmpty() || !activity.isFinite()) return null

            val citedSides = ByteArray(view.numVars)
            val arithmetic = ExactDoubleArithmetic()
            var most = 0.0
            var mostError = 0.0
            for (j in 0 until view.numVars) {
                if (j >= view.n) {
                    val r = oriented[j - view.n]
                    if (r == 0.0) continue
                    val side = if (r > 0.0) view.upper(j) else view.lower(j)
                    if (!side.isFinite()) return null
                    val term = r * side
                    most += term
                    magnitude += abs(term)
                    citedSides[j] = if (r > 0.0) 2 else 1
                    continue
                }
                var r = 0.0
                view.forEachInColumn(j) { row, a -> r += oriented[row] * a }
                val error = view.combinationError(j, oriented, arithmetic)
                if (r == 0.0 && error == 0.0) continue
                if (!r.isFinite() || !error.isFinite()) return null
                if (abs(r) > error) {
                    val side = if (r > 0.0) view.upper(j) else view.lower(j)
                    if (!side.isFinite()) return null
                    val term = r * side
                    most += term
                    mostError += error * abs(side)
                    magnitude += abs(term)
                    citedSides[j] = if (r > 0.0) 2 else 1
                } else {
                    val low = view.lower(j)
                    val high = view.upper(j)
                    if (!low.isFinite() || !high.isFinite()) return null
                    val reach = (abs(r) + error) * max(abs(low), abs(high))
                    if (!reach.isFinite()) return null
                    mostError += reach
                    magnitude += reach
                    citedSides[j] = 3
                }
            }
            val sumRounding = (view.numVars + view.m + 4) * UNIT_ROUNDOFF * magnitude +
                (view.m + 2.0 * view.numVars) * Double.MIN_VALUE
            if (!most.isFinite() || !magnitude.isFinite() || !mostError.isFinite()) return null
            if (activity - most <= evidenceTolerance * magnitude + mostError + sumRounding) return null
            if (cancellation()) return null
            return FloatFarkasCertificate(model, citedRowList.toIntArray(), citedSides)
        }
    }
}

// Numerical counterpart of `certifyLpFarkas`: in binary64, ρ·rhs > Σⱼ max(ρ·Aⱼ·zⱼ) by `floatEvidenceTolerance`
// times the terms' size. An open side the ray meets is priced at the bound another row implies, and that row is
// folded in so the column cancels in binary64. The rounded ray is rechecked against the box alone in binary64 with
// rounding error charged. When that fails, the empty ray refutes without a citable combination, provided `ray` itself
// still refutes once the rounding of its column sums is charged.
@Suppress("ReturnCount")
internal fun floatFarkasRay(
    model: LpModel,
    ray: DoubleArray,
    cancellation: ExecutionControl = ExecutionControl.Never,
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    onScanWork: ((Long) -> Unit)? = null,
): LongArray? {
    if (ray.size != model.m || !model.finiteExactInput(cancellation)) return null
    val evidenceTolerance = floatEvidenceTolerance(feasibilityTolerance)
    val rowWork = model.m.toLong()
    onScanWork?.invoke(rowWork)
    val normalized = normalizedRay(ray)
    if (normalized == null || cancellation()) return null
    val view = FloatEvidenceModel(model)
    onScanWork?.invoke(rowWork)
    val rows = lazy {
        model.reportFarkasScan(onScanWork)
        RowView(view)
    }
    model.reportFarkasScan(onScanWork)
    val sign = farkasSign(view, normalized, rows, evidenceTolerance = evidenceTolerance)
    if (sign == null || cancellation()) return null
    onScanWork?.invoke(rowWork)
    val oriented = DoubleArray(ray.size) { sign * normalized[it] }
    model.reportFarkasScan(onScanWork)
    val open = openColumns(view)
    model.reportFarkasScan(onScanWork)
    foldOpenColumns(view, oriented, rows, open, tuning.maxExactFarkasFolds, cancellation, onScanWork)
    if (cancellation()) return null
    onScanWork?.invoke(2L * rowWork)
    val folded = roundDuals(model, oriented, tuning.defaultDualScaleBits)?.mult
    if (cancellation()) return null
    val citable = folded != null && refutesInBox(model, view, folded, evidenceTolerance, onScanWork)
    if (cancellation()) return null
    if (citable) return folded
    repeat(CHARGED_CHECK_SCANS) { model.reportFarkasScan(onScanWork) }
    val refutes = refutesUnderRounding(view, normalized, rows, evidenceTolerance = evidenceTolerance)
    return if (refutes && !cancellation()) LongArray(0) else null
}

// Whether `ray` refutes `model` under the margin of `floatFarkasRay`, decided in binary64 alone. No later check on an
// integral ray follows, so the rounding of each column's combination counts against the refutation: a small term lost
// between two large ones would otherwise pass for a cancelled column.
internal fun floatRayRefutes(
    model: LpModel,
    ray: DoubleArray,
    cancellation: ExecutionControl = ExecutionControl.Never,
    rowSlack: DoubleArray? = null,
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
): Boolean {
    if (ray.size != model.m || !model.finiteExactInput(cancellation)) return false
    if (rowSlack != null && rowSlack.size != model.m) return false
    val evidenceTolerance = floatEvidenceTolerance(feasibilityTolerance)
    val normalized = normalizedRay(ray) ?: return false
    val view = FloatEvidenceModel(model)
    val rows = lazy { RowView(view) }
    return refutesUnderRounding(view, normalized, rows, rowSlack, evidenceTolerance) && !cancellation()
}

private fun refutesUnderRounding(
    view: FloatEvidenceModel,
    normalized: DoubleArray,
    rows: Lazy<RowView>,
    rowSlack: DoubleArray? = null,
    evidenceTolerance: Double = floatEvidenceTolerance(),
): Boolean {
    val rounding = ExactDoubleArithmetic()
    return farkasSign(view, normalized, rows, rounding, rowSlack, evidenceTolerance) != null ||
        farkasSign(view, wholeMultiples(normalized), rows, rounding, rowSlack, evidenceTolerance) != null
}

// `ray` over its smallest multiplier, with the ones that come out next to a whole number rounded to it. A multiplier
// such as 1e-7 on a row scaled by 1e7 leaves a residue on a column that cancels, and an open column forgives none;
// whole multipliers cancel it exactly.
private fun wholeMultiples(ray: DoubleArray): DoubleArray {
    var smallest = Double.POSITIVE_INFINITY
    for (value in ray) if (abs(value) > RAY_NOISE) smallest = minOf(smallest, abs(value))
    return DoubleArray(ray.size) { i ->
        val scaled = ray[i] / smallest
        val whole = round(scaled)
        when {
            abs(ray[i]) <= RAY_NOISE -> 0.0
            abs(scaled - whole) <= WHOLE_MULTIPLE_TOLERANCE * abs(scaled) -> whole
            else -> scaled
        }
    }
}

// `ray` scaled to a largest magnitude of one; null when it is zero or not finite.
private fun normalizedRay(ray: DoubleArray): DoubleArray? {
    var largest = 0.0
    for (value in ray) {
        if (!value.isFinite()) return null
        largest = max(largest, abs(value))
    }
    return if (largest == 0.0) null else DoubleArray(ray.size) { ray[it] / largest }
}

private fun LpModel.farkasScanWork(): Long =
    (doubleView?.colPtr ?: csc.colPtr)[n].toLong() + numVars + m

// `refutesUnderRounding` prices up to two rays, and each reads every column for its sum and again for its error.
private const val CHARGED_CHECK_SCANS: Int = 4

// Row initialization, pricing, open-column collection, floating fold passes, the final box check and the charged check.
internal fun LpModel.farkasWorkBound(
    maxFarkasFolds: Int = LpEngineTuning.DEFAULT.maxExactFarkasFolds,
): Long = (5L + CHARGED_CHECK_SCANS + maxFarkasFolds) * (farkasScanWork() + m)

private fun LpModel.reportFarkasScan(onScanWork: ((Long) -> Unit)?) {
    onScanWork?.invoke(farkasScanWork())
}

// Columns with an open side, slacks first: folding a structural column back into a cancelled slack's row would undo it.
private fun openColumns(view: FloatEvidenceModel): IntArray {
    val open = IntArrayList()
    for (j in (view.n until view.numVars) + (0 until view.n)) {
        if (!view.lower(j).isFinite() || !view.upper(j).isFinite()) open.add(j)
    }
    return open.toIntArray()
}

// Each column the oriented ray meets on an open side takes the row implying that side into the ray with the weight
// that cancels the column in binary64, pricing the side at the implied bound through rows a clause cites.
private fun foldOpenColumns(
    view: FloatEvidenceModel,
    ray: DoubleArray,
    rows: Lazy<RowView>,
    open: IntArray,
    maxPasses: Int = 1,
    cancellation: ExecutionControl = ExecutionControl.Never,
    onScanWork: ((Long) -> Unit)? = null,
) {
    val passes = maxPasses.coerceAtLeast(1)
    repeat(passes) { pass ->
        if (cancellation()) return
        if (pass > 0) view.model.reportFarkasScan(onScanWork)
        var changed = false
        for (j in open) {
            var r = 0.0
            if (j >= view.n) r = ray[j - view.n] else view.forEachInColumn(j) { row, a -> r += ray[row] * a }
            if (r == 0.0 || (if (r > 0.0) view.upper(j) else view.lower(j)).isFinite()) continue
            val implied = rows.value.impliedBy(j, lowSide = r < 0.0) ?: continue
            val delta = r / implied.coefficient
            if (!delta.isFinite() || delta == 0.0) continue
            ray[implied.row] -= delta
            changed = true
        }
        if (!changed) return
    }
}

// Whether the integral `ray` refutes the box with the Farkas margin in binary64 alone, charging each column sum's
// rounding error. A column whose sign binary64 cannot decide rejects if either side is open and charges both finite
// sides otherwise.
@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
internal fun refutesInBox(
    model: LpModel,
    view: FloatEvidenceModel,
    ray: LongArray,
    evidenceTolerance: Double = floatEvidenceTolerance(),
    onScanWork: ((Long) -> Unit)? = null,
): Boolean {
    model.reportFarkasScan(onScanWork)
    val weights = DoubleArray(view.m) { ray[it].toDouble() }
    var exactWeights = true
    var activity = 0.0
    var magnitude = 0.0
    for (i in 0 until view.m) {
        if (ray[i] == Long.MIN_VALUE || abs(ray[i]) > MAX_EXACT_INTEGER) exactWeights = false
        val rhs = view.rhs(i)
        val term = weights[i] * rhs
        if (!term.isFinite()) return false
        activity += term
        magnitude += abs(term)
    }
    if (!activity.isFinite() || !magnitude.isFinite()) return false
    val arithmetic = ExactDoubleArithmetic()
    var most = 0.0
    var mostError = 0.0
    for (j in 0 until view.numVars) {
        var r = 0.0
        var size = 0.0
        var terms = 1
        var supported = false
        if (j >= view.n) {
            val weight = ray[j - view.n]
            if (weight == 0L) continue
            r = weights[j - view.n]
            size = abs(r)
            supported = true
        } else {
            view.forEachInColumn(j) { row, a ->
                val weight = ray[row]
                if (weight == 0L) return@forEachInColumn
                val term = weights[row] * a
                r += term
                size += abs(term)
                supported = true
                terms++
            }
        }
        if (!supported) continue
        if (!r.isFinite() || !size.isFinite()) return false
        val error = if (j >= view.n) {
            val weight = ray[j - view.n]
            if (weight != Long.MIN_VALUE && abs(weight) <= MAX_EXACT_INTEGER) 0.0 else UNIT_ROUNDOFF * size
        } else if (exactWeights) {
            view.combinationError(j, weights, arithmetic)
        } else {
            (terms + 4) * UNIT_ROUNDOFF * size + terms * Double.MIN_VALUE
        }
        if (!error.isFinite()) return false
        if (r == 0.0 && error == 0.0) continue
        if (abs(r) > error) {
            val side = if (r > 0.0) view.upper(j) else view.lower(j)
            if (!side.isFinite()) return false
            val term = r * side
            if (!term.isFinite()) return false
            most += term
            mostError += error * abs(side)
            magnitude += abs(term)
        } else {
            val low = view.lower(j)
            val high = view.upper(j)
            if (!low.isFinite() || !high.isFinite()) return false
            val reach = (abs(r) + error) * max(abs(low), abs(high))
            if (!reach.isFinite()) return false
            mostError += reach
            magnitude += reach
        }
    }
    val sumRounding = (view.numVars + view.m + 4) * UNIT_ROUNDOFF * magnitude +
        (view.m + 2.0 * view.numVars) * Double.MIN_VALUE
    return most.isFinite() && magnitude.isFinite() && mostError.isFinite() &&
        activity - most > evidenceTolerance * magnitude + mostError + sumRounding
}

// Precomputed numerical ray weights and view shared across every column check of one infeasibility clause.
internal class FloatRayColumnLookup(private val model: LpModel, private val ray: LongArray) {
    private val view = FloatEvidenceModel(model)
    private val weights = DoubleArray(model.m) { ray[it].toDouble() }
    private val exactWeights: Boolean = ray.all { it != Long.MIN_VALUE && abs(it) <= MAX_EXACT_INTEGER }
    private val arithmetic = ExactDoubleArithmetic()

    // Bound sides cited for `column` in binary64: 0 = zero, 1 = lower, 2 = upper,
    // 3 = both finite sides (undecided within rounding), -1 = invalid/non-finite.
    @Suppress("ReturnCount")
    fun sides(column: Int): Int {
        if (ray.size != model.m || column !in 0 until model.numVars) return -1
        var r = 0.0
        var size = 0.0
        var terms = 1
        var supported = false
        if (column >= model.n) {
            val weight = ray[column - model.n]
            if (weight == 0L) return 0
            r = weights[column - model.n]
            size = abs(r)
            supported = true
        } else {
            view.forEachInColumn(column) { row, a ->
                val weight = ray[row]
                if (weight == 0L) return@forEachInColumn
                val term = weights[row] * a
                r += term
                size += abs(term)
                supported = true
                terms++
            }
        }
        if (!supported) return 0
        if (!r.isFinite() || !size.isFinite()) return -1
        val error = if (column >= model.n) {
            val weight = ray[column - model.n]
            if (weight != Long.MIN_VALUE && abs(weight) <= MAX_EXACT_INTEGER) 0.0 else UNIT_ROUNDOFF * size
        } else if (exactWeights) {
            view.combinationError(column, weights, arithmetic)
        } else {
            (terms + 4) * UNIT_ROUNDOFF * size + terms * Double.MIN_VALUE
        }
        if (!error.isFinite()) return -1
        if (r == 0.0 && error == 0.0) return 0
        return if (abs(r) > error) {
            if (r > 0.0) 2 else 1
        } else {
            3
        }
    }
}

// +1 when ρ·rhs exceeds every ρ·A·z in the box by the margin, -1 when it falls below every one, else null; open sides
// take their implied bounds from `rows`. With `rounding`, the error a combination can carry is charged at the sides it
// reaches, and a column whose sign it hides needs both.
@Suppress("ReturnCount", "CyclomaticComplexMethod")
private fun farkasSign(
    view: FloatEvidenceModel,
    ray: DoubleArray,
    rows: Lazy<RowView>,
    rounding: ExactDoubleArithmetic? = null,
    rowSlack: DoubleArray? = null,
    evidenceTolerance: Double = floatEvidenceTolerance(),
): Int? {
    var activity = 0.0
    var magnitude = 0.0
    var slackMargin = 0.0
    for (i in 0 until view.m) {
        activity += ray[i] * view.rhs(i)
        magnitude += abs(ray[i] * view.rhs(i))
        if (rowSlack != null && ray[i] != 0.0 && rowSlack[i] > 0.0) {
            val slack = rowSlack[i]
            if (!slack.isFinite()) return null
            slackMargin += abs(ray[i]) * slack
            if (!slackMargin.isFinite()) return null
        }
    }
    var most = 0.0
    var least = 0.0
    // The margin covers the relative rounding of these sums; a product below the smallest double leaves it nothing.
    val underflow = if (rounding == null) 0.0 else (view.m + 2.0 * view.numVars) * Double.MIN_VALUE
    var mostError = underflow
    var leastError = underflow
    for (j in 0 until view.numVars) {
        var r = 0.0
        if (j >= view.n) r = ray[j - view.n] else view.forEachInColumn(j) { row, a -> r += ray[row] * a }
        val error = if (rounding == null || j >= view.n) 0.0 else view.combinationError(j, ray, rounding)
        if (r == 0.0 && error == 0.0) continue
        var lower = view.lower(j)
        var upper = view.upper(j)
        if (rowSlack == null && (!lower.isFinite() || !upper.isFinite())) {
            val (low, high) = rows.value.impliedBounds(j)
            lower = low
            upper = high
        }
        if (rounding != null) {
            // A side below the smallest double reads as zero.
            mostError += abs(r) * Double.MIN_VALUE
            leastError += abs(r) * Double.MIN_VALUE
        }
        if (abs(r) <= error) {
            val reach = error * max(abs(lower), abs(upper))
            if (!reach.isFinite()) return null
            mostError += reach
            leastError += reach
            if (r == 0.0) continue
        } else if (error > 0.0) {
            mostError += error * abs(if (r > 0.0) upper else lower)
            leastError += error * abs(if (r > 0.0) lower else upper)
        }
        val high = r * (if (r > 0.0) upper else lower)
        val low = r * (if (r > 0.0) lower else upper)
        most += high
        least += low
        magnitude += max(if (high.isFinite()) abs(high) else 0.0, if (low.isFinite()) abs(low) else 0.0)
    }
    val margin = evidenceTolerance * magnitude + slackMargin
    return when {
        most.isFinite() && activity - most > margin + mostError -> 1
        least.isFinite() && least - activity > margin + leastError -> -1
        else -> null
    }
}

private val EMPTY_INTEGRAL_ROWS = IntArray(0)

private fun exactFloatInteger(value: Double): Boolean =
    value.isFinite() && abs(value) < INTEGRAL_DOUBLE_LIMIT && value == round(value)

// Certifies that `value / scale` equals an exact integer with zero binary64 rounding error, or returns NaN.
private fun exactScaledInteger(value: Double, scale: Double, arith: ExactDoubleArithmetic): Double {
    if (!value.isFinite() || !(scale > 0.0) || !scale.isFinite()) return Double.NaN
    if (scale == 1.0) return if (exactFloatInteger(value)) value else Double.NaN
    val q = round(value / scale)
    if (!exactFloatInteger(q)) return Double.NaN
    arith.reset()
    val prod = arith.product(q, scale)
    return if (!arith.rounded && prod == value) q else Double.NaN
}

// Certifies that `(c - (objCost / aObj) * a) / scale` equals an exact integer with zero binary64 rounding error.
@Suppress("ReturnCount")
private fun exactEqualityScaledInteger(
    c: Double,
    a: Double,
    objCost: Double,
    aObj: Double,
    scale: Double,
    arith: ExactDoubleArithmetic,
): Double {
    if (a == 0.0) return exactScaledInteger(c, scale, arith)
    val scaled = (c - (objCost / aObj) * a) / scale
    val intCost = round(scaled)
    if (!exactFloatInteger(intCost)) return Double.NaN
    if (aObj == 1.0 || aObj == -1.0) {
        val m = if (aObj == 1.0) objCost else -objCost
        arith.reset()
        val lhs = arith.sum(c, -arith.product(m, a))
        val rhs = arith.product(intCost, scale)
        return if (!arith.rounded && lhs == rhs) intCost else Double.NaN
    }
    val m = objCost / aObj
    arith.reset()
    if (arith.product(m, aObj) == objCost && !arith.rounded) {
        val lhs = arith.sum(c, -arith.product(m, a))
        val rhs = arith.product(intCost, scale)
        if (!arith.rounded && lhs == rhs) return intCost
    }
    arith.reset()
    val lhs = arith.sum(arith.product(c, aObj), -arith.product(objCost, a))
    val rhs = arith.product(arith.product(intCost, scale), aObj)
    return if (!arith.rounded && lhs == rhs) intCost else Double.NaN
}

// Certifies that `(constant + (objCost / aObj) * (rhs - fixed)) / scale` is exact in binary64, or returns NaN.
@Suppress("LongParameterList", "ReturnCount")
private fun exactEqualityBase(
    constant: Double,
    objCost: Double,
    aObj: Double,
    rhs: Double,
    fixed: Double,
    scale: Double,
    arith: ExactDoubleArithmetic,
): Double {
    arith.reset()
    val rhsDiff = arith.sum(rhs, -fixed)
    if (arith.rounded) return Double.NaN
    val m = objCost / aObj
    val base = (constant + m * rhsDiff) / scale
    if (!base.isFinite() || abs(base) >= INTEGRAL_DOUBLE_LIMIT) return Double.NaN
    if (aObj == 1.0 || aObj == -1.0) {
        val exactM = if (aObj == 1.0) objCost else -objCost
        arith.reset()
        val lhs = arith.sum(constant, arith.product(exactM, rhsDiff))
        val rhsCheck = arith.product(base, scale)
        return if (!arith.rounded && lhs == rhsCheck) base else Double.NaN
    }
    arith.reset()
    if (arith.product(m, aObj) == objCost && !arith.rounded) {
        val lhs = arith.sum(constant, arith.product(m, rhsDiff))
        val rhsCheck = arith.product(base, scale)
        if (!arith.rounded && lhs == rhsCheck) return base
    }
    arith.reset()
    val lhs = arith.sum(arith.product(constant, aObj), arith.product(objCost, rhsDiff))
    val rhsCheck = arith.product(arith.product(base, scale), aObj)
    return if (!arith.rounded && lhs == rhsCheck) base else Double.NaN
}

// Empty array when the objective is directly integer-valued, the defining equality row when a single continuous
// objective column eliminates into an integral expression, or null otherwise.
@Suppress("ReturnCount")
private fun floatIntegralObjectiveRows(
    view: FloatEvidenceModel,
    cancellation: ExecutionControl = ExecutionControl.Never,
): IntArray? {
    if (view.hasLongOnlyData()) {
        val model = view.model
        for (j in 0 until view.numVars) {
            if (model.cost[j] != 0L && (j >= view.n || model.colContinuous[j])) return null
        }
        return EMPTY_INTEGRAL_ROWS
    }
    val scale = view.scale
    val constant = view.constant
    val external = view.externalConstant
    if (!(scale > 0.0) || !scale.isFinite() || !constant.isFinite() || !external.isFinite()) return null
    if (abs(external) >= INTEGRAL_DOUBLE_LIMIT) return null
    for (j in view.n until view.numVars) if (view.cost(j) != 0.0) return null
    var continuous = -1
    for (j in 0 until view.n) {
        if (view.cost(j) == 0.0 || view.integral(j)) continue
        if (continuous >= 0) return null
        continuous = j
    }
    val extFrac = external - round(external)
    if (continuous < 0) return directIntegralObjective(view, scale, constant, extFrac)
    return equalityIntegralObjective(view, continuous, scale, constant, extFrac, cancellation)
}

@Suppress("ReturnCount")
private fun directIntegralObjective(
    view: FloatEvidenceModel,
    scale: Double,
    constant: Double,
    extFrac: Double,
): IntArray? {
    val arith = ExactDoubleArithmetic()
    val base = constant / scale
    if (!base.isFinite() || abs(base) >= INTEGRAL_DOUBLE_LIMIT) return null
    if (scale != 1.0 && (arith.product(base, scale) != constant || arith.rounded)) return null
    val baseFrac = base - round(base)
    val constArith = ExactDoubleArithmetic()
    var constSum = constArith.sum(baseFrac, extFrac)
    for (j in 0 until view.n) {
        val c = view.cost(j)
        if (c == 0.0) continue
        val intCost = exactScaledInteger(c, scale, arith)
        if (intCost.isNaN()) return null
        val origin = view.origin(j)
        if (origin == 0.0) continue
        if (!origin.isFinite() || abs(origin) >= INTEGRAL_DOUBLE_LIMIT) return null
        val originFrac = origin - round(origin)
        if (originFrac != 0.0) {
            constSum = constArith.sum(constSum, -constArith.product(intCost, originFrac))
        }
    }
    return if (!constArith.rounded && exactFloatInteger(constSum)) EMPTY_INTEGRAL_ROWS else null
}

@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
private fun equalityIntegralObjective(
    view: FloatEvidenceModel,
    objective: Int,
    scale: Double,
    constant: Double,
    extFrac: Double,
    cancellation: ExecutionControl,
): IntArray? {
    val stride = PollStride()
    val objCost = view.cost(objective)
    var count = 0
    view.forEachInColumn(objective) { row, a ->
        if (a != 0.0) {
            val fixed = view.globalEqualitySlack(row)
            if (fixed != null && fixed.isFinite()) count++
        }
    }
    if (count == 0) return null
    val rows = IntArray(count)
    val aObjs = DoubleArray(count)
    val fixedSlacks = DoubleArray(count)
    val rowToCandidate = IntArray(view.m) { -1 }
    var filled = 0
    view.forEachInColumn(objective) { row, a ->
        if (a != 0.0) {
            val fixed = view.globalEqualitySlack(row)
            if (fixed != null && fixed.isFinite()) {
                rows[filled] = row
                aObjs[filled] = a
                fixedSlacks[filled] = fixed
                rowToCandidate[row] = filled
                filled++
            }
        }
    }
    val arith = ExactDoubleArithmetic()
    val valid = BooleanArray(count) { true }
    val constSum = DoubleArray(count)
    val constRounded = BooleanArray(count)
    var active = 0
    for (k in 0 until count) {
        if (stride.due(1L) && cancellation()) return null
        val rhs = view.rhs(rows[k])
        val fixed = fixedSlacks[k]
        val mExact = exactFloatInteger(objCost) && (aObjs[k] == 1.0 || aObjs[k] == -1.0)
        if (!rhs.isFinite()) {
            valid[k] = false
            continue
        }
        if (scale == 1.0 && mExact && exactFloatInteger(constant) &&
            exactFloatInteger(rhs) && exactFloatInteger(fixed)
        ) {
            constSum[k] = extFrac
            constRounded[k] = false
        } else {
            val base = exactEqualityBase(constant, objCost, aObjs[k], rhs, fixed, scale, arith)
            if (base.isNaN()) {
                valid[k] = false
                continue
            }
            val baseFrac = base - round(base)
            arith.reset()
            constSum[k] = arith.sum(baseFrac, extFrac)
            constRounded[k] = arith.rounded
        }
        active++
    }
    if (active == 0) return null
    val coeffs = DoubleArray(count)
    val coeffsRounded = BooleanArray(count)
    val touchedStamp = IntArray(count)
    val touched = IntArrayList()
    var stamp = 0
    fun checkCandidate(k: Int, c: Double, integral: Boolean, origin: Double) {
        if (!valid[k]) return
        if (coeffsRounded[k]) {
            valid[k] = false
            active--
            return
        }
        val a = coeffs[k]
        if (a == 0.0 && c == 0.0) return
        if (!integral) {
            valid[k] = false
            active--
            return
        }
        val intCost = exactEqualityScaledInteger(c, a, objCost, aObjs[k], scale, arith)
        if (intCost.isNaN()) {
            valid[k] = false
            active--
            return
        }
        if (intCost != 0.0 && origin != 0.0) {
            if (!origin.isFinite() || abs(origin) >= INTEGRAL_DOUBLE_LIMIT) {
                valid[k] = false
                active--
                return
            }
            val originFrac = origin - round(origin)
            if (originFrac != 0.0 && !constRounded[k]) {
                arith.reset()
                constSum[k] = arith.sum(constSum[k], -arith.product(intCost, originFrac))
                if (arith.rounded) constRounded[k] = true
            }
        }
    }
    for (j in 0 until view.n) {
        if (j == objective) continue
        if (stride.due(1L) && cancellation()) return null
        stamp++
        touched.clear()
        view.forEachInColumn(j) { row, a ->
            val k = rowToCandidate[row]
            if (k >= 0 && valid[k]) {
                if (touchedStamp[k] != stamp) {
                    touchedStamp[k] = stamp
                    touched.add(k)
                    coeffs[k] = a
                    coeffsRounded[k] = !a.isFinite()
                } else if (!coeffsRounded[k]) {
                    arith.reset()
                    coeffs[k] = arith.sum(coeffs[k], a)
                    if (arith.rounded) coeffsRounded[k] = true
                }
            }
        }
        val c = view.cost(j)
        val integral = view.integral(j)
        val origin = view.origin(j)
        if (c == 0.0) {
            for (idx in 0 until touched.size) {
                if (stride.due(1L) && cancellation()) return null
                checkCandidate(touched[idx], 0.0, integral, origin)
            }
        } else {
            for (k in 0 until count) {
                if (stride.due(1L) && cancellation()) return null
                checkCandidate(k, c, integral, origin)
            }
        }
        for (idx in 0 until touched.size) {
            val k = touched[idx]
            coeffs[k] = 0.0
            coeffsRounded[k] = false
        }
        if (active == 0) return null
    }
    for (k in 0 until count) {
        if (valid[k] && !constRounded[k] && exactFloatInteger(constSum[k])) return intArrayOf(rows[k])
    }
    return null
}

// For `LpSolveContext.numericalDeductions`: whether `direction` improves the objective without leaving the box or any
// active model row. It moves no structural or slack column toward a finite bound, and c·d is negative beyond the
// rounding of its binary64 sum.
@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
internal fun floatRecedes(model: LpModel, direction: DoubleArray): Boolean {
    if (direction.size != model.n) return false
    val view = FloatEvidenceModel(model)
    var objSlope = 0.0
    var objMag = 0.0
    var objTerms = 0
    val m = model.m
    val rowSlope = DoubleArray(m)
    val rowMag = DoubleArray(m)
    val rowNonzero = IntArray(m)
    val rowLastSign = IntArray(m)
    val rowUnderflow = BooleanArray(m)
    var valid = true
    for (j in 0 until model.n) {
        val step = direction[j]
        if (!step.isFinite()) return false
        if (step == 0.0) continue
        if (if (step < 0.0) model.hasFiniteLower(j) else model.hasFiniteUpper(j)) return false
        val cost = view.cost(j)
        if (!cost.isFinite()) return false
        val objTerm = cost * step
        if (!objTerm.isFinite()) return false
        if (cost != 0.0) {
            objSlope += objTerm
            objMag += abs(objTerm)
            objTerms++
        }
        view.forEachInColumn(j) { row, a ->
            if (!valid) return@forEachInColumn
            if (!a.isFinite()) {
                valid = false
                return@forEachInColumn
            }
            if (a == 0.0) return@forEachInColumn
            val term = a * step
            if (!term.isFinite()) {
                valid = false
                return@forEachInColumn
            }
            rowSlope[row] += term
            rowMag[row] += abs(term)
            rowNonzero[row]++
            rowLastSign[row] = if ((a > 0.0) == (step > 0.0)) 1 else -1
            if (abs(term) < MIN_NORMAL) rowUnderflow[row] = true
        }
        if (!valid) return false
    }
    var objExtraError = 0.0
    for (i in 0 until m) {
        if (model.exactState?.rows?.row(i)?.active == false) continue
        val slack = model.n + i
        val hasLower = model.hasFiniteLower(slack)
        val hasUpper = model.hasFiniteUpper(slack)
        val slackCost = view.cost(slack)
        if (!slackCost.isFinite()) return false
        if (!hasLower && !hasUpper && slackCost == 0.0) continue
        val s = rowSlope[i]
        val mag = rowMag[i]
        if (!s.isFinite() || !mag.isFinite()) return false
        val nonzero = rowNonzero[i]
        val rowErr = (nonzero + 4) * UNIT_ROUNDOFF * mag
        if (!rowErr.isFinite()) return false
        if (hasLower || hasUpper) {
            val sign = when {
                nonzero == 0 -> 0
                nonzero == 1 -> rowLastSign[i]
                rowUnderflow[i] -> return false
                model.rowStrict[i] -> if (abs(s) > rowErr) sign(s).toInt() else return false
                else -> if (abs(s) <= rowErr) 0 else sign(s).toInt()
            }
            // Row is A·z + s = rhs, so ds/dt = -(A·d): finite lower needs A·d <= 0, finite upper needs A·d >= 0.
            if (hasLower && sign > 0) return false
            if (hasUpper && sign < 0) return false
        }
        if (slackCost != 0.0 && nonzero > 0) {
            if (rowUnderflow[i]) return false
            val slackTerm = -slackCost * s
            if (!slackTerm.isFinite()) return false
            objSlope += slackTerm
            objMag += abs(slackTerm)
            objExtraError += abs(slackCost) * rowErr
            objTerms++
        }
    }
    if (!objSlope.isFinite() || !objMag.isFinite() || !objExtraError.isFinite()) return false
    val objErr = (objTerms + 4) * UNIT_ROUNDOFF * objMag + objTerms * Double.MIN_VALUE + objExtraError
    return objErr.isFinite() && objSlope < -objErr
}
