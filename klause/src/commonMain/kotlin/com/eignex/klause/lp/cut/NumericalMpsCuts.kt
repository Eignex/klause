package com.eignex.klause.lp.cut

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongHashSet
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round
import kotlin.math.sqrt

internal class NumericalMpsCutSource(val model: LinearSourceProblem, columns: IntArray) {
    val columns = columns.copyOf()
}

// A directed enclosure is used on the premises before rounding the integral activity. The only LP
// deduction made from the emitted row is a numerical objective bound in the receiving search.
private data class Enclosure(val lower: Double, val upper: Double) {
    operator fun plus(other: Enclosure): Enclosure = when {
        lower == 0.0 && upper == 0.0 -> other
        other.lower == 0.0 && other.upper == 0.0 -> this
        lower.isFinite() && lower == upper && other.lower == other.upper && lower == -other.lower -> ZERO
        else -> Enclosure((lower + other.lower).nextDown(), (upper + other.upper).nextUp())
    }

    fun scaled(value: Double): Enclosure {
        if (value == 1.0) return this
        if (value == 0.0) return ZERO
        val a = lower * value
        val b = upper * value
        return Enclosure(minOf(a, b).nextDown(), maxOf(a, b).nextUp())
    }

    fun dividedBy(value: Double): Enclosure = when {
        this == ZERO || value == 1.0 -> this
        lower == upper && abs(lower) == value -> point(lower / value)
        else -> Enclosure((lower / value).nextDown(), (upper / value).nextUp())
    }

    fun maximumOver(low: Double, high: Double): Double {
        val atLower = if (lower < 0.0) (lower * low).nextUp() else 0.0
        val atUpper = if (upper > 0.0) (upper * high).nextUp() else 0.0
        return maxOf(atLower, atUpper)
    }

    companion object {
        val ZERO = Enclosure(0.0, 0.0)
        fun point(value: Double) = Enclosure(value, value)
    }
}

internal class NumericalMpsCuts(private val source: NumericalMpsCutSource) {
    private class Side(
        val id: Int,
        val columns: IntArray,
        val coefficients: DoubleArray,
        val rhs: Double,
        val hasInteger: Boolean,
    ) {
        fun at(point: DoubleArray): Double = columns.indices.sumOf { coefficients[it] * point[columns[it]] }
    }

    private class Column(val integral: Boolean, val lower: Double, val upper: Double)
    private class Prepared(val columns: List<Column>, val sides: List<Side>, val objective: DoubleArray) {
        val objectiveNorm = sqrt(objective.sumOf { it * it })
    }
    private class WeightedSide(val side: Side, val weight: Double)
    private enum class ContinuousShift { KEEP_RESIDUALS, NEAREST_BOUND, PROJECT_RESIDUALS }

    internal class Selected(
        val sources: IntArray,
        val weights: DoubleArray,
        val columns: IntArray,
        val coefficients: DoubleArray,
        val rhs: Double,
        val score: Double,
    )

    private var prepared: Prepared? = null

    // Both mirrored columns can be reduced by their minimum. Every row and the objective keep the
    // same value, and one part reaches zero. The source endpoints bound the remaining part.
    fun representativeUpper(relaxation: LpRelaxation, model: ExactLpModel, stop: ExecutionControl): DoubleArray? {
        val input = prepared ?: prepare(stop) ?: return null
        val realCount = 1 + (relaxation.colRealId.maxOrNull() ?: -1)
        val positive = IntArray(realCount) { -1 }
        val negative = IntArray(realCount) { -1 }
        for (index in relaxation.colRealId.indices) {
            stop.charge(1L)
            if (stop()) return null
            val real = relaxation.colRealId[index]
            if (real >= 0) (if (relaxation.colRealSign[index] > 0) positive else negative)[real] = index
        }
        val upper = DoubleArray(model.n) { Double.POSITIVE_INFINITY }
        for (index in source.columns.indices) {
            stop.charge(1L)
            if (stop()) return null
            val reference = source.columns[index]
            if (!Term.isReal(reference)) continue
            val real = Term.realVar(reference)
            if (real !in positive.indices) continue
            val plus = positive[real]
            val minus = negative[real]
            val band = input.columns[index]
            if (plus < 0 || minus < 0 || !(band.upper.isFinite() || band.lower.isFinite()) ||
                !mirrorPair(model, plus, minus, stop)
            ) continue
            if (band.upper.isFinite()) upper[plus] = maxOf(0.0, band.upper)
            if (band.lower.isFinite()) upper[minus] = maxOf(0.0, -band.lower)
        }
        return upper.takeIf { !stop() && it.any(Double::isFinite) }
    }

    private fun mirrorPair(model: ExactLpModel, plus: Int, minus: Int, stop: ExecutionControl): Boolean {
        val left = model.column(plus)
        val right = model.column(minus)
        if (!left.origin.value.isZero || !right.origin.value.isZero || left.bounds.lower?.number?.value?.isZero != true ||
            right.bounds.lower?.number?.value?.isZero != true ||
            model.objective.cost(plus).value != model.objective.cost(minus).value.negated()
        ) return false
        val first = model.columnEntries(plus)
        val second = model.columnEntries(minus)
        stop.charge(first.size.toLong() + second.size)
        return !stop() && first.size == second.size && first.indices.all {
            first[it].row == second[it].row && first[it].number.value == second[it].number.value.negated()
        }
    }

    @Suppress("ReturnCount")
    private fun prepare(stop: ExecutionControl): Prepared? {
        val model = source.model
        val policy = requireNotNull(model.semantics.effective.feasibilityTolerance)
        val slack = Enclosure.point(policy.absolute.toDouble().nextUp())
        val scale = model.toleranceRowScale(stop) ?: return null
        val columns = model.variableValues.map {
            stop.charge(1L)
            if (stop()) return null
            Column(it.integer,
                it.lower?.let { value -> (value.toDouble().nextDown() - slack.upper).nextDown() }
                    ?: Double.NEGATIVE_INFINITY,
                it.upper?.let { value -> (value.toDouble().nextUp() + slack.upper).nextUp() }
                    ?: Double.POSITIVE_INFINITY)
        }
        val objective = DoubleArray(columns.size)
        model.objective?.let { sourceObjective ->
            val sign = if (sourceObjective.sense == ObjectiveSense.MAXIMIZE) -1.0 else 1.0
            for (term in sourceObjective.termValues) {
                stop.charge(1L)
                if (stop()) return null
                objective[term.column] += sign * term.coefficient.toDouble()
            }
        }
        val sides = ArrayList<Side>()
        for ((index, row) in model.rowValues.withIndex()) {
            stop.charge(1L + row.termValues.size)
            if (stop()) return null
            if (row.indicator != null || row.termValues.isEmpty()) continue
            val widened = slack.scaled(pow2(-scale.exponent(index))).upper
            fun addSide(bound: SemanticRational?, sign: Double, side: Int) {
                val rhs = bound?.let { ((sign * it.toDouble()).nextUp() + widened).nextUp() } ?: return
                if (!rhs.isFinite()) return
                val indices = IntArray(row.termValues.size) { row.termValues[it].column }
                val coefficients = DoubleArray(indices.size) { sign * row.termValues[it].coefficient.toDouble() }
                if (coefficients.any { !it.isFinite() }) return
                sides.add(Side(index * 2 + side, indices, coefficients, rhs, indices.any { columns[it].integral }))
            }
            addSide(row.upper, 1.0, 0)
            addSide(row.lower, -1.0, 1)
        }
        return Prepared(columns, sides, objective).also { prepared = it }
    }

    @Suppress("ReturnCount", "CyclomaticComplexMethod", "LongMethod")
    fun select(
        relaxation: LpRelaxation,
        primal: DoubleArray,
        stop: ExecutionControl,
        observe: (String, Long) -> Unit,
    ): Selected? {
        val input = prepared ?: prepare(stop) ?: return null
        val modelColumns = source.columns
        val positions = IntArray(modelColumns.size) { -1 }
        val secondPositions = IntArray(modelColumns.size) { -1 }
        val originalReals = IntArray(relaxation.colRealId.filter { it >= 0 }.maxOrNull()?.plus(1) ?: 0) { -1 }
        for (index in modelColumns.indices) {
            val reference = modelColumns[index]
            if (reference == UNMAPPED_TERM) continue
            if (Term.isInt(reference)) {
                positions[index] = relaxation.intColOf.getOrNull(Term.intVar(reference)) ?: -1
            } else {
                val real = Term.realVar(reference)
                if (real in originalReals.indices) originalReals[real] = index
            }
        }
        for (col in relaxation.colRealId.indices) {
            val real = relaxation.colRealId[col]
            if (real < 0) continue
            val index = originalReals[real]
            if (index < 0) continue
            if (positions[index] < 0) positions[index] = col else secondPositions[index] = col
        }
        val point = DoubleArray(positions.size) { index ->
            val col = positions[index]
            if (col < 0) Double.NaN else {
                val second = secondPositions[index]
                primal[col] * relaxation.colRealSign[col] +
                    if (second < 0) 0.0 else primal[second] * relaxation.colRealSign[second]
            }
        }
        var best: Selected? = null
        var singleAttempts = 0L
        var pairAttempts = 0L
        var projectionAttempts = 0L
        var separating = 0L
        fun finish(outcome: String): Selected? {
            observe("SINGLE_ATTEMPTS", singleAttempts)
            observe("PAIR_ATTEMPTS", pairAttempts)
            observe("SINGLE_RESIDUAL_ATTEMPTS", projectionAttempts)
            observe("SEPARATING", separating)
            observe(outcome, 1L)
            return best
        }
        fun consider(first: WeightedSide, second: WeightedSide?, cancelColumn: Int) {
            if (second == null) singleAttempts++ else pairAttempts++
            fun proposal(shift: ContinuousShift, retained: Int = -1) {
                val candidate = round(input, first, second, cancelColumn, shift, retained,
                    point, positions, secondPositions, relaxation, stop) ?: return
                separating++
                val previous = best
                if (previous == null || candidate.sources.size > previous.sources.size ||
                    (candidate.sources.size == previous.sources.size && candidate.score > previous.score)
                ) best = candidate
            }
            proposal(ContinuousShift.KEEP_RESIDUALS)
            proposal(ContinuousShift.NEAREST_BOUND)
            if (second == null) return
            val retained = IntHashSet()
            for (side in listOf(first.side, second.side)) {
                for (column in side.columns) {
                    val band = input.columns[column]
                    if (column == cancelColumn || band.integral || !band.lower.isFinite() ||
                        !band.upper.isFinite() || !retained.add(column)
                    ) continue
                    if (stop()) return
                    projectionAttempts++
                    proposal(ContinuousShift.PROJECT_RESIDUALS, column)
                }
            }
        }
        // Prefer near-active rows in the incidence lists. A loose original side can still separate
        // after combination and rounding, so it remains eligible under the scan budget.
        val usable = ArrayList<Pair<Side, Double>>()
        for (row in input.sides) {
            stop.charge(1L + row.columns.size)
            if (stop()) return finish("SCAN_LIMIT")
            val activity = row.at(point)
            if (!activity.isFinite()) continue
            val size = maxOf(1.0, abs(row.rhs), abs(activity))
            usable.add(row to ((row.rhs - activity) / size))
            if (row.hasInteger) consider(WeightedSide(row, 1.0), null, -1)
        }
        usable.sortBy { (_, slack) -> slack }
        val positive = Array(input.columns.size) { IntArrayList() }
        val negative = Array(input.columns.size) { IntArrayList() }
        for ((index, scored) in usable.withIndex()) {
            val row = scored.first
            for (k in row.columns.indices) {
                stop.charge(1L)
                if (stop()) return finish("SCAN_LIMIT")
                val column = row.columns[k]
                if (!input.columns[column].integral) {
                    (if (row.coefficients[k] > 0.0) positive[column] else negative[column]).add(index)
                }
            }
        }
        val tried = LongHashSet()
        for (column in positive.indices) {
            for (i in 0 until positive[column].size) for (j in 0 until negative[column].size) {
                stop.charge(1L)
                if (stop()) return finish("SCAN_LIMIT")
                val a = usable[positive[column][i]].first
                val b = usable[negative[column][j]].first
                if (a.id / 2 == b.id / 2 || !(a.hasInteger || b.hasInteger)) continue
                val key = (a.id.toLong() shl 32) or b.id.toLong()
                if (!tried.add(key)) continue
                if (a.columns.count { it == column } != 1 || b.columns.count { it == column } != 1) continue
                val left = -b.coefficients[b.columns.indexOf(column)]
                val right = a.coefficients[a.columns.indexOf(column)]
                if (!(left > 0.0 && right > 0.0)) continue
                // The two products have identical binary64 operands in opposite order and sign.
                consider(WeightedSide(a, left), WeightedSide(b, right), column)
            }
        }
        return finish(if (best == null) "NO_SEPARATING_CUT" else "CANDIDATE")
    }

    @Suppress("ReturnCount", "LongMethod", "LongParameterList")
    private fun round(
        input: Prepared,
        first: WeightedSide,
        second: WeightedSide?,
        cancelColumn: Int,
        shift: ContinuousShift,
        retained: Int,
        point: DoubleArray,
        positions: IntArray,
        secondPositions: IntArray,
        relaxation: LpRelaxation,
        stop: ExecutionControl,
    ): Selected? {
        stop.charge(1L + first.side.columns.size + (second?.side?.columns?.size ?: 0))
        if (stop()) return null
        val terms = LinkedHashMap<Int, Enclosure>()
        fun add(row: Side, w: Double) {
            for (k in row.columns.indices) {
                val column = row.columns[k]
                if (column == cancelColumn) continue
                val value = Enclosure.point(row.coefficients[k]).scaled(w)
                terms[column] = (terms[column] ?: Enclosure.ZERO) + value
            }
        }
        add(first.side, first.weight)
        if (second != null) add(second.side, second.weight)
        val integerMagnitudes = terms.asSequence().filter { (column, _) -> input.columns[column].integral }
            .map { (_, value) -> abs(value.lower / 2.0 + value.upper / 2.0) }
            .filter { it > 0.0 && it.isFinite() }.toList()
        val largest = integerMagnitudes.maxOrNull() ?: return null
        val unit = integerMagnitudes.filter { it >= largest * UNIT_SCALE_FLOOR }.minOrNull() ?: return null
        val firstRhs = Enclosure.point(first.side.rhs).scaled(first.weight)
        val combinedRhs = if (second == null) firstRhs else
            firstRhs + Enclosure.point(second.side.rhs).scaled(second.weight)
        var rhs = combinedRhs.dividedBy(unit).upper
        val coefficients = LinkedHashMap<Int, Double>()
        val residual = ArrayList<Triple<Int, Double, Double>>()
        for ((index, combined) in terms) {
            val column = input.columns[index]
            val coeff = combined.dividedBy(unit)
            if (coeff == Enclosure.ZERO) continue
            if (column.integral) {
                val integer = round(coeff.lower / 2.0 + coeff.upper / 2.0)
                if (!integer.isFinite() || abs(integer) >= EXACT_INTEGER_LIMIT) return null
                if (coeff.lower != integer || coeff.upper != integer) {
                    val correction = Enclosure((integer - coeff.upper).nextDown(), (integer - coeff.lower).nextUp())
                    rhs = (rhs + correction.maximumOver(column.lower, column.upper)).nextUp()
                }
                if (integer != 0.0) coefficients[index] = integer
            } else {
                val negative = coeff.lower / 2.0 + coeff.upper / 2.0 <= 0.0
                val useLower = when {
                    !column.lower.isFinite() -> false
                    !column.upper.isFinite() -> true
                    shift == ContinuousShift.KEEP_RESIDUALS -> negative
                    shift == ContinuousShift.PROJECT_RESIDUALS -> if (index == retained) negative else !negative
                    else -> abs(point[index] - column.lower) <= abs(point[index] - column.upper)
                }
                val side = if (useLower) column.lower else column.upper
                if (!side.isFinite()) return null
                rhs = (rhs - coeff.scaled(side).lower).nextUp()
                // The shifted coordinate is nonnegative at a lower side and nonpositive at an upper side.
                val slope = if (useLower) minOf(0.0, coeff.lower) else maxOf(0.0, coeff.upper)
                if (slope != 0.0) residual.add(Triple(index, slope, side))
            }
        }
        if (coefficients.isEmpty() || !rhs.isFinite() || abs(rhs) >= EXACT_INTEGER_LIMIT) return null
        val integerRhs = floor(rhs)
        val delta = (integerRhs + 1.0 - rhs).nextDown()
        if (!(delta > 1e-8 && delta < 1.0 - 1e-8)) return null
        rhs = integerRhs
        for ((index, slope, side) in residual) {
            // With s >= 0, q integral and q - s <= k + f imply q - s/(1-f) <= k.
            val grown = if (slope < 0.0) (slope / delta).nextDown() else (slope / delta).nextUp()
            coefficients[index] = grown
            rhs = (rhs + (grown * side).nextUp()).nextUp()
        }
        val activity = coefficients.entries.sumOf { (index, coefficient) -> coefficient * point[index] }
        val norm = sqrt(coefficients.values.sumOf { it * it })
        val efficacy = (activity - rhs) / norm
        if (!rhs.isFinite() || !efficacy.isFinite() || efficacy < CutPool.MIN_EFFICACY) return null
        val alignment = -coefficients.entries.sumOf { (index, coefficient) -> coefficient * input.objective[index] } /
            (norm * input.objectiveNorm)
        val score = efficacy + (alignment.takeIf { it.isFinite() }?.coerceIn(0.0, 1.0) ?: 0.0)
        val mapped = LinkedHashMap<Int, Double>()
        for ((source, coefficient) in coefficients) {
            val first = positions[source]
            if (first < 0) return null
            mapped[first] = coefficient * relaxation.colRealSign[first]
            val second = secondPositions[source]
            if (second >= 0) mapped[second] = coefficient * relaxation.colRealSign[second]
        }
        val ids = if (second == null) intArrayOf(first.side.id) else intArrayOf(first.side.id, second.side.id)
        val weights = if (second == null) doubleArrayOf(first.weight) else doubleArrayOf(first.weight, second.weight)
        return Selected(ids, weights, mapped.keys.toIntArray(), mapped.values.toDoubleArray(), rhs, score)
    }

    companion object {
        const val UNMAPPED_TERM = -1
        private const val EXACT_INTEGER_LIMIT = 4_503_599_627_370_496.0
        private const val UNIT_SCALE_FLOOR = 1e-10
        private fun pow2(exponent: Int): Double = when {
            exponent > 1023 -> Double.POSITIVE_INFINITY
            exponent >= -1022 -> Double.fromBits((exponent + 1023L) shl 52)
            exponent >= -1074 -> Double.fromBits(1L shl (exponent + 1074))
            else -> Double.MIN_VALUE
        }
    }
}
