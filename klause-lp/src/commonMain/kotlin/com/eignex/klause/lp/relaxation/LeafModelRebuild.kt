package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.LpBuilder
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.MeasuredReal
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs

// Substitutes fixed discrete columns out of a leaf LP so inactive big-M coefficients no longer distort row scaling
// when re-solving a refused numerical leaf optimum under a tighter simplex tolerance.
@InternalKlauseApi
fun buildReducedFloatLeafModel(
    model: LpModel,
    cancellation: ExecutionControl,
): ReducedFloatLeafModel? {
    if (model.n == 0 || model.m == 0 || cancellation()) return null
    val change = FixedColumnRemoval(model)
    val builder = model.rebuildLeaf(change, cancellation) ?: return null
    val kept = change.sourceColumns
    return ReducedFloatLeafModel(
        builder.build(Sense.MINIMIZE), kept.toIntArray(), change.fixedValues, model.n - kept.size,
        change.omittedObjectiveOffset(),
    )
}

// Pulls the non-equality sides that bind at [primal] inward, or returns null when none moves.
@Suppress("LongParameterList")
@InternalKlauseApi
fun buildInwardTightenedLeafModel(
    model: LpModel,
    primal: DoubleArray,
    tightTol: Double,
    feasibilityTolerance: Double,
    toleranceStep: Boolean,
    cancellation: ExecutionControl,
): LpModel? {
    if (model.n == 0 || primal.size < model.n || cancellation()) return null
    for (j in 0 until model.n) {
        if (!primal[j].isFinite()) return null
    }
    val change = InwardTightening(model, primal, tightTol, feasibilityTolerance, toleranceStep)
    val builder = model.rebuildLeaf(change, cancellation) ?: return null
    return if (change.tightened && !cancellation()) builder.build(Sense.MINIMIZE) else null
}

@InternalKlauseApi
class ReducedFloatLeafModel(
    val model: LpModel,
    val sourceColumns: IntArray,
    val fixedValues: DoubleArray,
    val droppedCount: Int,
    val objectiveOffset: MeasuredReal,
)

// The bounds of a column or the sides of a row, null where open.
private class LeafSides(val lower: Double?, val upper: Double?) {
    val span: Double get() = if (lower == null || upper == null) Double.POSITIVE_INFINITY else upper - lower

    val isValid: Boolean
        get() = lower?.isFinite() != false && upper?.isFinite() != false &&
            (lower == null || upper == null || lower <= upper)
}

// What a rebuild changes in a leaf LP. It sees every column, then every nonzero term, then every row.
private interface LeafChange {
    fun keeps(column: Int): Boolean
    fun bounds(column: Int, declared: LeafSides): LeafSides

    // False when the term leaves the rebuilt rows undecided.
    fun visitTerm(column: Int, row: Int, coefficient: Double): Boolean

    // The row side at the finite slack bound [slack], not finite when binary64 cannot give it.
    fun side(row: Int, slack: Double): Double
    fun inequality(row: Int, terms: Int, sides: LeafSides): LeafSides
}

private class LeafRows(val start: IntArray, val columns: IntArray, val values: DoubleArray)

// Null when cancelled, when no column is left, or when a value of the rebuilt model is not finite.
private fun LpModel.rebuildLeaf(change: LeafChange, cancellation: ExecutionControl): LpBuilder? {
    val builder = LpBuilder()
    val columns = addLeafColumns(change, builder, cancellation) ?: return null
    val rows = collectLeafRows(change, columns, cancellation) ?: return null
    return builder.takeIf { addLeafRows(change, rows, builder, cancellation) }
}

// The rebuilt column of each column, -1 for a dropped one.
private fun LpModel.addLeafColumns(
    change: LeafChange,
    builder: LpBuilder,
    cancellation: ExecutionControl,
): IntArray? {
    val columns = IntArray(n) { -1 }
    var kept = 0
    for (j in 0 until n) {
        if (cancellation.stoppedAfter()) return null
        if (!change.keeps(j)) continue
        val declared = LeafSides(
            if (hasFiniteLower(j)) lowerD(j) else null,
            if (hasFiniteUpper(j)) upperD(j) else null,
        )
        val cost = costD(j)
        if (!declared.isValid || !cost.isFinite()) return null
        val bounds = change.bounds(j, declared)
        columns[j] = builder.addRealVar(lower = bounds.lower, upper = bounds.upper, cost = cost)
        kept++
    }
    return columns.takeIf { kept > 0 }
}

private fun LpModel.collectLeafRows(
    change: LeafChange,
    columns: IntArray,
    cancellation: ExecutionControl,
): LeafRows? {
    val start = IntArray(m + 1)
    for (j in 0 until n) {
        if (cancellation.stoppedAfter()) return null
        val kept = columns[j] >= 0
        forEachInColumnD(j) { row, coefficient ->
            if (coefficient != 0.0) {
                if (kept) {
                    if (!coefficient.isFinite()) return null
                    start[row + 1]++
                }
                if (!change.visitTerm(j, row, coefficient)) return null
            }
        }
    }
    for (i in 0 until m) start[i + 1] += start[i]
    val cursor = start.copyOf()
    val rows = LeafRows(start, IntArray(start[m]), DoubleArray(start[m]))
    for (j in 0 until n) {
        val column = columns[j]
        if (column < 0) continue
        if (cancellation.stoppedAfter()) return null
        forEachInColumnD(j) { row, coefficient ->
            if (coefficient != 0.0) {
                val slot = cursor[row]++
                rows.columns[slot] = column
                rows.values[slot] = coefficient
            }
        }
    }
    return rows
}

private fun LpModel.addLeafRows(
    change: LeafChange,
    rows: LeafRows,
    builder: LpBuilder,
    cancellation: ExecutionControl,
): Boolean {
    for (i in 0 until m) {
        val start = rows.start[i]
        val end = rows.start[i + 1]
        if (cancellation.stoppedAfter(1L + (end - start))) return false
        if (start == end) continue
        val slack = LeafSides(
            if (hasFiniteLower(n + i)) lowerD(n + i) else null,
            if (hasFiniteUpper(n + i)) upperD(n + i) else null,
        )
        if (slack.lower == null && slack.upper == null) continue
        if (!slack.isValid) return false
        val sides = LeafSides(slack.upper?.let { change.side(i, it) }, slack.lower?.let { change.side(i, it) })
        if (!sides.isValid) return false
        builder.addLeafRow(
            rows.columns.copyOfRange(start, end), rows.values.copyOfRange(start, end),
            sides, equality = slack.span == 0.0,
        ) { change.inequality(i, end - start, sides) }
    }
    return true
}

private inline fun LpBuilder.addLeafRow(
    columns: IntArray,
    values: DoubleArray,
    sides: LeafSides,
    equality: Boolean,
    inequality: () -> LeafSides,
) {
    if (equality) {
        addRealRow(columns, values, Relation.EQ, checkNotNull(sides.upper))
        return
    }
    val changed = inequality()
    val lower = changed.lower
    val upper = changed.upper
    when {
        lower == null -> addRealRow(columns, values, Relation.LE, checkNotNull(upper))
        upper == null -> addRealRow(columns, values, Relation.GE, lower)
        else -> addRealRange(columns, values, lower, upper, preserveFloatSides = false)
    }
}

private class FixedColumnRemoval(private val model: LpModel) : LeafChange {
    val fixedValues = DoubleArray(model.n)
    val sourceColumns = IntArrayList()
    private val dropped = BooleanArray(model.n)
    private val fixedShift = arrayOfNulls<MeasuredReal.Sum>(model.m)

    override fun keeps(column: Int): Boolean {
        if (!model.colContinuous[column] && model.fixed(column) && model.loShiftD(column) == 0.0) {
            val value = model.lowerD(column)
            if (value.isFinite()) {
                dropped[column] = true
                fixedValues[column] = value
                return false
            }
        }
        sourceColumns.add(column)
        return true
    }

    override fun bounds(column: Int, declared: LeafSides): LeafSides = declared

    override fun visitTerm(column: Int, row: Int, coefficient: Double): Boolean {
        val value = fixedValues[column]
        if (value != 0.0) {
            val sum = fixedShift[row] ?: MeasuredReal.Sum().also { fixedShift[row] = it }
            sum.addProduct(coefficient, MeasuredReal.exact(value))
        }
        return true
    }

    override fun side(row: Int, slack: Double): Double {
        val rhs = model.rhsD(row)
        if (!rhs.isFinite()) return Double.NaN
        val exact = MeasuredReal.exact(rhs)
        val remaining = fixedShift[row]?.let { exact - it.total() } ?: exact
        return if (remaining.isDecided) (remaining - MeasuredReal.exact(slack)).value else Double.NaN
    }

    override fun inequality(row: Int, terms: Int, sides: LeafSides): LeafSides = sides

    fun omittedObjectiveOffset(): MeasuredReal {
        val sum = MeasuredReal.Sum().add(MeasuredReal.exact(model.objConstantD))
        for (j in 0 until model.n) {
            if (!dropped[j]) continue
            val cost = model.costD(j)
            if (!cost.isFinite()) return MeasuredReal.UNDECIDED
            if (cost != 0.0 && fixedValues[j] != 0.0) sum.addProduct(cost, MeasuredReal.exact(fixedValues[j]))
        }
        return sum.total()
    }
}

private class InwardTightening(
    private val model: LpModel,
    private val primal: DoubleArray,
    private val tightTol: Double,
    private val feasibilityTolerance: Double,
    private val toleranceStep: Boolean,
) : LeafChange {
    var tightened = false
        private set
    private val activity = DoubleArray(model.m)
    private val magnitude = DoubleArray(model.m)
    private val minAbsCoeff = DoubleArray(model.m) { Double.POSITIVE_INFINITY }
    private val maxAbsCoeff = DoubleArray(model.m)

    override fun keeps(column: Int): Boolean = true

    override fun bounds(column: Int, declared: LeafSides): LeafSides =
        if (declared.span == 0.0) declared else pulledInward(
            declared, primal[column],
            activeTolerance = { leafInwardActiveTolerance(tightTol, abs(it)) },
            margin = { leafInwardBoundMargin(tightTol, feasibilityTolerance, it, toleranceStep) },
        )

    override fun visitTerm(column: Int, row: Int, coefficient: Double): Boolean {
        val absCoeff = abs(coefficient)
        if (absCoeff < minAbsCoeff[row]) minAbsCoeff[row] = absCoeff
        if (absCoeff > maxAbsCoeff[row]) maxAbsCoeff[row] = absCoeff
        val term = coefficient * primal[column]
        activity[row] += term
        magnitude[row] += abs(term)
        return term.isFinite()
    }

    override fun side(row: Int, slack: Double): Double =
        if (activity[row].isFinite() && magnitude[row].isFinite()) model.rhsD(row) - slack else Double.NaN

    override fun inequality(row: Int, terms: Int, sides: LeafSides): LeafSides {
        val reach = maxOf(magnitude[row], abs(sides.lower ?: 0.0), abs(sides.upper ?: 0.0))
        val scale = maxOf(minAbsCoeff[row], minOf(maxAbsCoeff[row], reach))
        val activeTolerance = leafInwardActiveTolerance(tightTol, reach, scale)
        val margin = leafInwardRowMargin(tightTol, feasibilityTolerance, reach, terms, toleranceStep, scale)
        return pulledInward(sides, activity[row], { activeTolerance }, { margin })
    }

    // Moves each side within its active tolerance of [value], by at most a fixed share of the span between them.
    private inline fun pulledInward(
        sides: LeafSides,
        value: Double,
        activeTolerance: (Double) -> Double,
        margin: (Double) -> Double,
    ): LeafSides {
        val span = sides.span
        val cap = if (span.isFinite()) span * LEAF_INWARD_RANGE_CAP_FRACTION else Double.POSITIVE_INFINITY
        var lower = sides.lower
        var upper = sides.upper
        if (lower != null && value - lower <= activeTolerance(lower)) {
            val next = lower + minOf(margin(lower), cap)
            if (next.isFinite() && next > lower && (upper == null || next <= upper)) {
                lower = next
                tightened = true
            }
        }
        if (upper != null && upper - value <= activeTolerance(upper)) {
            val next = upper - minOf(margin(upper), cap)
            if (next.isFinite() && next < upper && (lower == null || next >= lower)) {
                upper = next
                tightened = true
            }
        }
        return LeafSides(lower, upper)
    }
}
