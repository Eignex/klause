package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLong
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.max
import kotlin.math.round
import kotlin.math.sign

// Numerical counterpart of `certifyLpFarkas`: in binary64, ρ·rhs > Σⱼ max(ρ·Aⱼ·zⱼ) by `floatEvidenceTolerance`
// times the terms' size. An open side the ray meets is priced at the bound another row implies, and that row is
// folded in so the column cancels in binary64. The rounded ray is rechecked against the box alone in binary64 with
// rounding error charged. When that fails, the empty ray refutes without a citable combination, provided `ray` itself
// still refutes once the rounding of its column sums is charged. With `citeOnly` the caller already takes the LP as
// infeasible, so that last check is skipped and null says only that nothing can be cited.
@Suppress("ReturnCount", "LongParameterList")
@InternalKlauseApi
fun floatFarkasRay(
    model: LpModel,
    ray: DoubleArray,
    cancellation: ExecutionControl = ExecutionControl.Never,
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    citeOnly: Boolean = false,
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
    val sign = farkasSign(view, normalized, rows, evidenceTolerance = evidenceTolerance, forgiveNoise = true)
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
        ?.let { settleOpenColumns(view, it, rows, open, tuning.maxExactFarkasFolds, cancellation, onScanWork) }
    if (cancellation()) return null
    val citable = folded != null && refutesInBox(model, view, folded, evidenceTolerance, onScanWork)
    if (cancellation()) return null
    if (citable) return folded
    if (citeOnly) return null
    repeat(CHARGED_CHECK_SCANS) { model.reportFarkasScan(onScanWork) }
    val refutes = refutesUnderRounding(view, normalized, rows, evidenceTolerance = evidenceTolerance)
    return if (refutes && !cancellation()) LongArray(0) else null
}

// Whether `ray` refutes `model` under the margin of `floatFarkasRay`, decided in binary64 alone. No later check on an
// integral ray follows, so the rounding of each column's combination counts against the refutation: a small term lost
// between two large ones would otherwise pass for a cancelled column.
@InternalKlauseApi
fun floatRayRefutes(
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

// Row initialization, pricing, open-column collection, the fold passes before and after rounding, the final box check
// and the charged check.
internal fun LpModel.farkasWorkBound(
    maxFarkasFolds: Int = LpEngineTuning.DEFAULT.maxExactFarkasFolds,
): Long = (5L + CHARGED_CHECK_SCANS + 2L * maxFarkasFolds) * (farkasScanWork() + m)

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
            val r = view.combination(j, ray)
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

// Rounding the multipliers leaves a residue on an open column that cancelled before. A column with one open side need
// not cancel: whole units of the row implying that side move its combination across zero, where the column's other
// side prices it. A column open on both sides is moved only when the units cancel it exactly. The caller's box check
// decides whether the result still refutes. Null when a multiplier leaves the range of whole doubles.
@Suppress("LongParameterList")
private fun settleOpenColumns(
    view: FloatEvidenceModel,
    ray: LongArray,
    rows: Lazy<RowView>,
    open: IntArray,
    maxPasses: Int,
    cancellation: ExecutionControl,
    onScanWork: ((Long) -> Unit)?,
): LongArray? {
    val weights = DoubleArray(ray.size) { ray[it].toDouble() }
    val arithmetic = ExactDoubleArithmetic()
    for (pass in 0 until maxPasses.coerceAtLeast(1)) {
        if (cancellation()) return null
        view.model.reportFarkasScan(onScanWork)
        var changed = false
        for (j in open) {
            val r = view.combination(j, weights)
            val error = if (j >= view.n) 0.0 else view.combinationError(j, weights, arithmetic)
            val sides = maximizingSides(r, error)
            val needsLower = sides and 1 != 0 && !view.lower(j).isFinite()
            val needsUpper = sides and 2 != 0 && !view.upper(j).isFinite()
            if (needsLower == needsUpper) continue
            val implied = rows.value.impliedBy(j, lowSide = needsLower) ?: continue
            val excess = abs(r) + error
            val units = ceil(excess / abs(implied.coefficient))
            val crosses = if (needsLower) view.upper(j).isFinite() else view.lower(j).isFinite()
            if (!crosses && (error > 0.0 || units * abs(implied.coefficient) != excess)) continue
            val moved = weights[implied.row] - (if (needsLower) -units else units) * sign(implied.coefficient)
            if (abs(moved) >= MAX_EXACT_INTEGER_DOUBLE || !moved.isFinite()) return null
            weights[implied.row] = moved
            changed = true
        }
        if (!changed) break
    }
    return LongArray(weights.size) { weights[it].toLong() }
}

private const val UNPRICED: Int = -1

// The box sides that maximize a column whose combination is `r`, off by at most `error`: bit 0 the lower, bit 1 the
// upper, both when rounding hides the sign.
private fun maximizingSides(r: Double, error: Double): Int = when {
    r == 0.0 && error == 0.0 -> 0
    abs(r) <= error -> 3
    r > 0.0 -> 2
    else -> 1
}

// ρ·rhs against Σⱼ max(ρ·Aⱼ·zⱼ) over the box alone, in binary64 with each combination's rounding error charged.
private class FarkasBox(private val view: FloatEvidenceModel) {
    private var activity = 0.0
    private var magnitude = 0.0
    private var most = 0.0
    private var mostError = 0.0

    // False when the row's term is not finite.
    fun addRow(row: Int, weight: Double): Boolean {
        val term = weight * view.rhs(row)
        activity += term
        magnitude += abs(term)
        return term.isFinite()
    }

    // The `maximizingSides` column `j` is priced at, or `UNPRICED` when one of them is open or a value is not finite.
    @Suppress("ReturnCount")
    fun addColumn(j: Int, r: Double, error: Double): Int {
        if (!r.isFinite() || !error.isFinite()) return UNPRICED
        val sides = maximizingSides(r, error)
        if (sides == 0) return sides
        if (sides == 3) {
            val low = view.lower(j)
            val high = view.upper(j)
            if (!low.isFinite() || !high.isFinite()) return UNPRICED
            val reach = (abs(r) + error) * max(abs(low), abs(high))
            if (!reach.isFinite()) return UNPRICED
            mostError += reach
            magnitude += reach
            return sides
        }
        val side = if (r > 0.0) view.upper(j) else view.lower(j)
        val term = r * side
        if (!side.isFinite() || !term.isFinite()) return UNPRICED
        most += term
        mostError += error * abs(side)
        magnitude += abs(term)
        return sides
    }

    fun refuted(evidenceTolerance: Double): Boolean {
        val sumRounding = (view.numVars + view.m + 4) * UNIT_ROUNDOFF * magnitude +
            (view.m + 2.0 * view.numVars) * Double.MIN_VALUE
        return activity.isFinite() && most.isFinite() && magnitude.isFinite() && mostError.isFinite() &&
            activity - most > evidenceTolerance * magnitude + mostError + sumRounding
    }
}

// Whether the integral `ray` refutes the box with the Farkas margin in binary64 alone, charging each column sum's
// rounding error. A column whose sign binary64 cannot decide rejects if either side is open and charges both finite
// sides otherwise.
@Suppress("ReturnCount")
@InternalKlauseApi
fun refutesInBox(
    model: LpModel,
    view: FloatEvidenceModel,
    ray: LongArray,
    evidenceTolerance: Double = floatEvidenceTolerance(),
    onScanWork: ((Long) -> Unit)? = null,
): Boolean {
    model.reportFarkasScan(onScanWork)
    val columns = FloatRayColumnLookup(model, ray, view)
    val box = FarkasBox(view)
    for (i in 0 until view.m) if (!box.addRow(i, ray[i].toDouble())) return false
    for (j in 0 until view.numVars) {
        if (!columns.combine(j) || box.addColumn(j, columns.value, columns.error) == UNPRICED) return false
    }
    return box.refuted(evidenceTolerance)
}

// Precomputed numerical ray weights and view shared across every column check of one integral ray.
@InternalKlauseApi
class FloatRayColumnLookup(
    private val model: LpModel,
    private val ray: LongArray,
    private val view: FloatEvidenceModel = FloatEvidenceModel(model),
) {
    private val weights = DoubleArray(model.m) { ray[it].toDouble() }
    private val exactWeights: Boolean = ray.all { it in DOUBLE_EXACT_RANGE }
    private val arithmetic = ExactDoubleArithmetic()

    var value = 0.0
        private set
    var error = 0.0
        private set

    // Sets `value` to the column's combination and `error` to the rounding it can carry; false when not finite.
    fun combine(column: Int): Boolean {
        value = 0.0
        error = 0.0
        if (column >= model.n) {
            val row = column - model.n
            value = weights[row]
            if (ray[row] !in DOUBLE_EXACT_RANGE) error = UNIT_ROUNDOFF * abs(value)
            return true
        }
        var sum = 0.0
        var size = 0.0
        var terms = 1
        view.forEachInColumn(column) { row, a ->
            if (ray[row] == 0L) return@forEachInColumn
            val term = weights[row] * a
            sum += term
            size += abs(term)
            terms++
        }
        if (terms == 1) return true
        if (!sum.isFinite() || !size.isFinite()) return false
        value = sum
        error = if (exactWeights) {
            view.combinationError(column, weights, arithmetic)
        } else {
            (terms + 4) * UNIT_ROUNDOFF * size + terms * Double.MIN_VALUE
        }
        return error.isFinite()
    }

    // Bound sides cited for `column` in binary64: 0 = zero, 1 = lower, 2 = upper,
    // 3 = both finite sides (undecided within rounding), -1 = invalid/non-finite.
    fun sides(column: Int): Int =
        if (ray.size != model.m || column !in 0 until model.numVars || !combine(column)) UNPRICED
        else maximizingSides(value, error)

    private companion object {
        val DOUBLE_EXACT_RANGE = -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER
    }
}

// +1 when ρ·rhs exceeds every ρ·A·z in the box by the margin, -1 when it falls below every one, else null; open sides
// take their implied bounds from `rows`. With `rounding`, the error a combination can carry is charged at the sides it
// reaches, and a column whose sign it hides needs both. `forgiveNoise` skips an open column whose combination is basis
// solve noise next to its terms, for a caller that checks the ray again.
@Suppress("ReturnCount", "CyclomaticComplexMethod")
private fun farkasSign(
    view: FloatEvidenceModel,
    ray: DoubleArray,
    rows: Lazy<RowView>,
    rounding: ExactDoubleArithmetic? = null,
    rowSlack: DoubleArray? = null,
    evidenceTolerance: Double = floatEvidenceTolerance(),
    forgiveNoise: Boolean = false,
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
        val r = view.combination(j, ray)
        val error = if (rounding == null || j >= view.n) 0.0 else view.combinationError(j, ray, rounding)
        if (r == 0.0 && error == 0.0) continue
        var lower = view.lower(j)
        var upper = view.upper(j)
        if (rowSlack == null && (!lower.isFinite() || !upper.isFinite())) {
            val (low, high) = rows.value.impliedBounds(j)
            lower = low
            upper = high
            val stillOpen = !lower.isFinite() || !upper.isFinite()
            if (forgiveNoise && stillOpen && abs(r) <= DUAL_NOISE * view.combinationSize(j, ray)) continue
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
