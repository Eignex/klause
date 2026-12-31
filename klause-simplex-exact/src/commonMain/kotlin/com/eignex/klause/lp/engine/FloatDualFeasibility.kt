package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.times
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.sign

// Exact duals enter the float sums as their nearest doubles, each within an ulp.
private const val EXACT_DUAL_ROUNDING: Int = 2

@InternalKlauseApi
enum class FloatDualVerdict {
    ACCEPTED,

    // Some reduced cost is wrong-signed beyond doubt under the duals checked.
    WRONG_SIGNED,
    REFUSED,
}

// Every wrong-signed reduced cost, basic columns included, improves the objective by at most its magnitude plus noise
// times its column's range; the total must stay within `tolerance` of the objective's size. `offset` is the minimized
// objective's constant held outside `model`, in source units. A column with no opposite bound spans the range its
// rows imply; a wrong sign beyond rounding on a column still unbounded rejects, however small.
@InternalKlauseApi
fun floatDualFeasible(model: LpModel, result: FloatLpResult, offset: Double = 0.0): Boolean =
    floatDualVerdict(model, result, offset) == FloatDualVerdict.ACCEPTED

// With `exactDuals` the bound is taken for those duals instead of `result`'s. The Lagrangian bound holds for any
// duals, so exact duals change only which reduced costs are decided exactly:
// their doubles lie within an ulp of them, which two more units of rounding cover, and inside the band the exact
// value decides. Every column, basic included, is priced over its box or implied range so a residual on an
// unbounded basic column cannot hide an unbounded objective.
@Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
@InternalKlauseApi
fun floatDualVerdict(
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

// The value row `i`'s nonbasic slack rests on, `stated` from an exact bound or else `rounded` from the column's lower
// or upper side. Null when that side is missing.
private inline fun <T : Any> nonbasicSlack(
    exact: FloatEvidenceModel,
    result: FloatLpResult,
    i: Int,
    zero: T,
    stated: (ExactLpNumber) -> T,
    rounded: (column: Int, upper: Boolean) -> T,
): T? {
    val column = exact.n + i
    val upper = when (result.basis.status[column]) {
        VarStatus.AT_LOWER -> false
        VarStatus.AT_UPPER -> true
        else -> return zero
    }
    val bounds = exact.model.exactState?.model?.column(column)?.bounds
    if (bounds != null) return (if (upper) bounds.upper else bounds.lower)?.let { stated(it.number) }
    val side = if (upper) exact.upper(column) else exact.lower(column)
    return if (side.isFinite()) rounded(column, upper) else null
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
        val slack = nonbasicSlack(exact, result, i, BigFraction.ZERO, { it.value }) { column, upper ->
            if (upper) exact.model.exactUpper(column) else exact.model.exactLower(column)
        } ?: return null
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
        val slack = nonbasicSlack(exact, result, i, 0.0, { it.approximation }) { column, upper ->
            if (upper) exact.upper(column) else exact.lower(column)
        } ?: return null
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
        !resting -> reduced.abs()
        status == VarStatus.AT_LOWER -> reduced.negated()
        else -> reduced
    }
    return if (wrong.signum() <= 0) 0.0 else magnitudeAbove(wrong)
}
