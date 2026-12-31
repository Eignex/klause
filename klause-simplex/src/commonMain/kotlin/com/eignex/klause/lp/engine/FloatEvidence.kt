package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.MIN_NORMAL
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.numeric.isExactDouble
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.times
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.sign

// Rows as equalities Σ a(i, j)·z(j) + s(i) = b(i) with their activity extremes, implying a column's range from the
// other columns' bounds. Implied bounds include the rounding of their operands, so cancellation cannot understate a
// range.
@InternalKlauseApi
class RowView(private val exact: FloatEvidenceModel, keepMembers: Boolean = true) {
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
        val rowNeeded = if (!keepMembers) {
            BooleanArray(exact.m).also { needed ->
                for (i in 0 until exact.m) {
                    if (!lower[exact.n + i].isFinite() || !upper[exact.n + i].isFinite()) needed[i] = true
                }
                for (j in 0 until exact.n) {
                    if (!lower[j].isFinite() || !upper[j].isFinite()) {
                        exact.forEachInColumn(j) { row, _ -> needed[row] = true }
                    }
                }
            }
        } else {
            null
        }
        for (i in 0 until exact.m) {
            if (rowNeeded == null || rowNeeded[i]) add(i, exact.n + i, 1.0)
        }
        for (j in 0 until exact.n) {
            exact.forEachInColumn(j) { row, a ->
                if (rowNeeded == null || rowNeeded[row]) add(row, j, a)
            }
        }
    }

    @InternalKlauseApi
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

private const val CITED_ALL: Int = -2

// An unrounded source projection has the same numeric data as its exact working model. Rounded bounds or shifts
// require importing authority before solving; their projected feasible regions can differ.
@InternalKlauseApi
fun LpModel.floatProjectionAuthoritative(): Boolean {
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

@InternalKlauseApi
class FloatChildSide(val column: Int, val upper: Boolean, val side: Double)

@InternalKlauseApi
class FloatEvidenceModel(val model: LpModel, private val child: FloatChildSide? = null) {
    @PublishedApi
    internal val source = model.exactState?.model

    @PublishedApi
    internal val dv = model.doubleView
    val n: Int get() = model.n
    val m: Int get() = model.m
    val numVars: Int get() = model.numVars
    val scale: Double get() = source?.objective?.scale?.approximation ?: 1.0
    val constant: Double get() = source?.objective?.constant?.approximation ?: model.objConstantD
    val externalConstant: Double get() = source?.objective?.externalConstant?.approximation ?: 0.0

    fun cost(column: Int): Double = dv?.costD(column)
        ?: source?.objective?.cost(column)?.approximation
        ?: model.costD(column)
    fun rhs(row: Int): Double = dv?.rhs?.get(row) ?: source?.rhs(row)?.approximation ?: model.rhsD(row)
    fun origin(column: Int): Double = if (dv != null && column < dv.loShift.size) {
        dv.loShift[column]
    } else {
        source?.column(column)?.origin?.approximation ?: model.loShiftD(column)
    }
    fun fixed(column: Int): Boolean = model.fixed(column)
    fun integral(column: Int): Boolean =
        column < n && (source?.column(column)?.integral ?: !model.colContinuous[column])
    fun hasLongOnlyData(): Boolean = source == null && dv == null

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
        val view = dv
        if (view != null) {
            val start = view.colPtr[column]
            val end = view.colPtr[column + 1]
            val exact = source
            val rowIdx = view.rowIdx
            val colVal = view.colVal
            for (k in start until end) {
                val value = colVal[k]
                // `LpMatrixProjection` clamps non-finite exact coefficients to `±Double.MAX_VALUE`.
                val coeff = if (exact != null && (value == Double.MAX_VALUE || value == -Double.MAX_VALUE)) {
                    exact.columnEntries(column)[k - start].number.approximation
                } else {
                    value
                }
                action(rowIdx[k], coeff)
            }
        } else if (source != null) {
            for (entry in source.columnEntries(column)) action(entry.row, entry.number.approximation)
        } else {
            model.forEachInColumnD(column, action)
        }
    }

    fun combination(column: Int, ray: DoubleArray): Double {
        if (column >= n) return ray[column - n]
        var sum = 0.0
        forEachInColumn(column) { row, a -> sum += ray[row] * a }
        return sum
    }

    // The terms a column's combination under `ray` sums, by magnitude. A row's own column has none to cancel and counts
    // against the largest multiplier of a normalized ray.
    fun combinationSize(column: Int, ray: DoubleArray): Double {
        if (column >= n) return 1.0
        var size = 0.0
        forEachInColumn(column) { row, a -> size += abs(ray[row] * a) }
        return size
    }

    // Each entry on a row of nonzero weight, with that weight and whether the coefficient's double is its exact value.
    private inline fun forEachWeighted(column: Int, weights: DoubleArray, action: (Double, Double, Boolean) -> Unit) {
        if (source != null) {
            for (entry in source.columnEntries(column)) {
                val weight = weights[entry.row]
                if (weight != 0.0) action(weight, entry.number.approximation, entry.number.isExactDouble())
            }
        } else if (model.doubleView == null) {
            model.forEachInColumn(column) { row, a ->
                if (weights[row] != 0.0) action(weights[row], a.toDouble(), a.isExactDouble())
            }
        } else {
            model.forEachInColumnD(column) { row, a -> if (weights[row] != 0.0) action(weights[row], a, a.isFinite()) }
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
        forEachWeighted(column, ray) { weight, coefficient, exact ->
            represented = represented && exact
            val term = arithmetic.product(weight, coefficient)
            sum = arithmetic.sum(sum, term)
            size += abs(term)
            terms++
        }
        if (represented && !arithmetic.rounded) return 0.0
        return (terms + 4) * UNIT_ROUNDOFF * size + terms * Double.MIN_VALUE
    }

    // Accept zero residual on an unsupported open side only when every participating input and operation preserves it
    // exactly in binary64.
    @Suppress("ReturnCount")
    fun residualIsZeroWithoutRounding(
        column: Int,
        duals: DoubleArray,
        arithmetic: ExactDoubleArithmetic,
        objectiveScale: Double = 1.0,
    ): Boolean {
        arithmetic.reset()
        if (source == null && model.doubleView?.inexactCoefficients == true) return false
        val costRepresented = when {
            source != null -> source.objective.cost(column).isExactDouble()
            model.doubleView == null -> model.cost[column].isExactDouble()
            else -> model.costD(column).isFinite()
        }
        if (!costRepresented) return false
        var residual = arithmetic.product(cost(column), objectiveScale)
        if (arithmetic.rounded) return false
        if (column >= n) {
            residual = arithmetic.sum(residual, -duals[column - n])
        } else {
            forEachWeighted(column, duals) { dual, coefficient, represented ->
                if (!represented) return false
                residual = arithmetic.sum(residual, -arithmetic.product(dual, coefficient))
                if (arithmetic.rounded) return false
            }
        }
        return residual == 0.0 && !arithmetic.rounded
    }
}

private fun ExactLpNumber.isExactDouble(): Boolean = ieeeBits != null || exactLong()?.isExactDouble() == true

// For `LpSolveContext.numericalDeductions`: whether `direction` improves the objective without leaving the box or any
// active model row. It moves no structural or slack column toward a finite bound, and c·d is negative beyond the
// rounding of its binary64 sum.
@Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
@InternalKlauseApi
fun floatRecedes(model: LpModel, direction: DoubleArray): Boolean {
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
