package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times

internal fun LinearSourceProblem.withRelativeToleranceOnIntegers(stop: ExecutionControl): LinearSourceProblem? {
    if (stop()) return null
    val policy = requireNotNull(semantics.effective.feasibilityTolerance)
    val scale = toleranceRowScale(stop) ?: return null
    val absolute = policy.absolute.fraction()
    val relative = policy.relative.fraction()
    val projection = RelativeIntegerRows(this, relative, stop)
    if (!projection.prepareBounds(absolute)) return null
    for ((index, row) in rowValues.withIndex()) {
        if (!projection.add(row, scale.absoluteSlack(absolute, scale.exponent(index)))) return null
    }
    return projection.finish()
}

private class RelativeIntegerRows(
    private val source: LinearSourceProblem,
    private val relative: BigFraction,
    private val stop: ExecutionControl,
) {
    private val columns = source.variableValues.toMutableList()
    private val names = columns.mapTo(HashSet()) { it.name }
    private val ranges = ArrayList<Range>(columns.size)
    private val rows = ArrayList<LinearSourceRow>(source.rowValues.size)
    private val magnitudes = HashMap<Int, Int>()
    private var changed = false

    fun prepareBounds(absolute: BigFraction): Boolean {
        for ((id, variable) in source.variableValues.withIndex()) {
            if (stopped()) return false
            fun widened(side: SemanticRational?, upper: Boolean): BigFraction? = side?.fraction()?.let {
                val slack = larger(absolute, relative * it.magnitude())
                val value = if (upper) it + slack else it - slack
                if (!variable.integer) value else if (upper) value.floor() else value.ceil()
            }
            val binary = id in source.binaryColumns
            val widenedLower = widened(variable.lower, upper = false)
            val widenedUpper = widened(variable.upper, upper = true)
            val lower = if (binary) widenedLower?.takeIf { it > BigFraction.ZERO } ?: BigFraction.ZERO else widenedLower
            val upper = if (binary) widenedUpper?.takeIf { it < BigFraction.ONE } ?: BigFraction.ONE else widenedUpper
            ranges += Range(lower, upper)
            if (variable.integer) {
                val replacement = variable.copy(
                    lower = preserveSide(variable.lower, lower, upper = false) ?: lower?.semantic(),
                    upper = preserveSide(variable.upper, upper, upper = true) ?: upper?.semantic(),
                )
                if (replacement != variable) changed = true
                columns[id] = replacement
            }
        }
        return true
    }

    private fun preserveSide(
        original: SemanticRational?,
        widened: BigFraction?,
        upper: Boolean,
    ): SemanticRational? {
        val nominal = original?.fraction() ?: return null
        val point = if (upper) nominal.floor() else nominal.ceil()
        return if (widened == point) original else widened?.semantic()
    }

    fun add(row: LinearSourceRow, absolute: BigFraction): Boolean {
        val activity = LinkedHashMap<Int, BigFraction>()
        val weights = LinkedHashMap<Int, BigFraction>()
        for (term in row.termValues) {
            if (stopped()) return false
            val value = term.coefficient.fraction()
            if (value.isZero) continue
            val column = term.column
            activity.add(column, value)
            weights.add(column, value.magnitude())
        }
        if (activity.keys.any { !columns[it].integer }) {
            rows += row
            return true
        }
        if (weights.keys.any { !columns[it].integer }) {
            changed = true
            addContinuousActivity(row, activity.terms())
            return true
        }
        val limits = magnitudeRange(weights) ?: return false
        val grid = denominator(activity.values) ?: return false
        val lower = row.lower?.fraction()
        val upper = row.upper?.fraction()
        if (listOfNotNull(lower?.negated(), upper).all { keepsThreshold(it, absolute, limits, grid) }) {
            rows += row
            return true
        }
        changed = true
        val weighted = lazy { magnitude(weights) }
        val terms = activity.terms()
        if (lower != null &&
            !addSide(lower.negated(), absolute, limits, grid, terms.negated(), row.indicator, weighted)
        ) return false
        if (upper != null && !addSide(upper, absolute, limits, grid, terms, row.indicator, weighted)) return false
        return true
    }

    // Whether the largest attainable slack still rounds `activity <= bound` to its nominal threshold.
    private fun keepsThreshold(bound: BigFraction, absolute: BigFraction, limits: Range, grid: BigInt): Boolean {
        val largest = limits.upper?.let { larger(larger(absolute, relative * bound.magnitude()), it) } ?: return false
        return (bound + largest).floorOnGrid(grid) == bound.floorOnGrid(grid)
    }

    private fun addSide(
        bound: BigFraction,
        absolute: BigFraction,
        limits: Range,
        grid: BigInt,
        activity: List<LinearSourceTerm>,
        guard: LinearSourceIndicator?,
        weighted: Lazy<Magnitude?>,
    ): Boolean {
        val fixedSlack = larger(absolute, relative * bound.magnitude())
        val fixed = (bound + fixedSlack).floorOnGrid(grid)
        if (activity.isEmpty() && fixed.signum() >= 0) return true
        val lowest = (bound + larger(fixedSlack, requireNotNull(limits.lower))).floorOnGrid(grid)
        val highest = limits.upper?.let { (bound + larger(fixedSlack, it)).floorOnGrid(grid) }
        // One lattice side suffices when every attainable slack rounds to the same threshold.
        if (lowest == highest) {
            addUpper(activity, BigFraction.of(lowest, grid), guard)
            return true
        }
        val magnitude = weighted.value ?: return false
        val relativeTerms = activity + magnitude.terms.negated()
        val relativeBound = bound + magnitude.constant
        if (activity.isEmpty() || requireNotNull(limits.lower) >= fixedSlack) {
            addUpper(relativeTerms, relativeBound, guard)
            return true
        }
        highest?.let { addUpper(activity, BigFraction.of(it, grid), guard) }
        val branch = mode(guard)
        val fixedMode = LinearSourceIndicator(branch, whenOne = false)
        val relativeMode = LinearSourceIndicator(branch, whenOne = true)
        addUpper(activity, BigFraction.of(fixed, grid), fixedMode)
        // The relative branch is selected only when the fixed side fails, giving each point one extension.
        addLower(activity, BigFraction.of(fixed + BIG_ONE, grid), relativeMode)
        addUpper(relativeTerms, relativeBound, relativeMode)
        return true
    }

    // Cancelled real terms can still contribute to relative magnitude. Keep their nominal comparison
    // in the numerical lane rather than exposing it as an exact integer premise after coalescing.
    private fun addContinuousActivity(row: LinearSourceRow, activity: List<LinearSourceTerm>) {
        val coordinate = addColumn(integer = false, null, null)
        val terms = unit(coordinate)
        val zero = SemanticRational.ZERO
        rows += LinearSourceRow(activity + terms.negated(), zero, zero)
        row.lower?.let { addLower(terms, it.fraction(), row.indicator) }
        row.upper?.let { addUpper(terms, it.fraction(), row.indicator) }
    }

    private fun mode(guard: LinearSourceIndicator?): Int {
        val choice = addColumn(integer = true, BigFraction.ZERO, BigFraction.ofLong(if (guard == null) 1L else 2L))
        if (guard != null) {
            // State two is reserved for an inactive source indicator, including nonbinary trigger domains.
            rows += LinearSourceRow(unit(choice), upper = SemanticRational.ONE, indicator = guard)
            val enabled = if (guard.whenOne) SemanticRational.ONE else SemanticRational.ZERO
            for (relative in listOf(false, true)) {
                rows += LinearSourceRow(unit(guard.column), enabled, enabled, LinearSourceIndicator(choice, relative))
            }
        }
        return choice
    }

    private fun magnitudeRange(weights: Map<Int, BigFraction>): Range? {
        var minimum = BigFraction.ZERO
        var maximum: BigFraction? = BigFraction.ZERO
        for ((column, weight) in weights) {
            if (stopped()) return null
            val range = ranges[column]
            val scaledWeight = weight * relative
            minimum += scaledWeight * range.minimumMagnitude()
            val upper = range.maximumMagnitude()
            maximum = if (upper == null) null else maximum?.plus(scaledWeight * upper)
        }
        return Range(minimum, maximum)
    }

    private fun magnitude(weights: Map<Int, BigFraction>): Magnitude? {
        val terms = ArrayList<LinearSourceTerm>(weights.size)
        var constant = BigFraction.ZERO
        for ((column, weight) in weights) {
            if (stopped()) return null
            val range = ranges[column]
            val scaledWeight = weight * relative
            val fixed = range.lower?.takeIf { it == range.upper }
            if (fixed != null) {
                constant += scaledWeight * fixed.magnitude()
                continue
            }
            val coefficient = when {
                range.lower?.signum()?.let { it >= 0 } == true -> scaledWeight
                range.upper?.signum()?.let { it <= 0 } == true -> scaledWeight.negated()
                else -> {
                    val magnitude = magnitudes.getOrPut(column) { addNegativeMagnitude(column, range) }
                    terms += LinearSourceTerm(magnitude, scaledWeight.negated().semantic())
                    continue
                }
            }
            terms += LinearSourceTerm(column, coefficient.semantic())
        }
        return Magnitude(terms, constant)
    }

    private fun addNegativeMagnitude(column: Int, range: Range): Int {
        // The negative magnitude is representable even when the operand is Long.MIN_VALUE.
        val magnitude = addColumn(integer = true, range.maximumMagnitude()?.negated(), BigFraction.ZERO)
        val sign = addColumn(integer = true, BigFraction.ZERO, BigFraction.ONE)
        val nonnegative = LinearSourceIndicator(sign, whenOne = true)
        val negative = LinearSourceIndicator(sign, whenOne = false)
        addLower(unit(column), BigFraction.ZERO, nonnegative)
        addUpper(unit(column), BigFraction.MINUS_ONE, negative)
        val zero = SemanticRational.ZERO
        val nonnegativeMagnitude = unit(magnitude) + unit(column)
        val negativeMagnitude = unit(magnitude) + unit(column).negated()
        addUpper(nonnegativeMagnitude, BigFraction.ZERO, null)
        addUpper(negativeMagnitude, BigFraction.ZERO, null)
        rows += LinearSourceRow(nonnegativeMagnitude, lower = zero, indicator = nonnegative)
        rows += LinearSourceRow(negativeMagnitude, lower = zero, indicator = negative)
        return magnitude
    }

    private fun addColumn(integer: Boolean, lower: BigFraction?, upper: BigFraction?): Int {
        val index = columns.size
        var name = "__klause_relative_$index"
        while (!names.add(name)) name += "_"
        columns += LinearSourceVariable(name, integer, lower?.semantic(), upper?.semantic())
        return index
    }

    private fun addUpper(terms: List<LinearSourceTerm>, bound: BigFraction, guard: LinearSourceIndicator?) {
        rows += LinearSourceRow(terms, upper = bound.semantic(), indicator = guard)
    }

    private fun addLower(terms: List<LinearSourceTerm>, bound: BigFraction, guard: LinearSourceIndicator?) {
        rows += LinearSourceRow(terms, lower = bound.semantic(), indicator = guard)
    }

    private fun denominator(values: Collection<BigFraction>): BigInt? {
        var denominator = BIG_ONE
        for (value in values) {
            if (stopped()) return null
            denominator = denominator / denominator.gcd(value.den) * value.den
        }
        return denominator
    }

    private fun stopped(): Boolean {
        stop.charge(1L)
        return stop()
    }

    fun finish(): LinearSourceProblem? = when {
        stop() -> null
        changed -> LinearSourceProblem(columns, rows, source.objective, source.semantics,
            source.binaryColumns, source.extensions)
        else -> source
    }

    private class Range(val lower: BigFraction?, val upper: BigFraction?) {
        fun minimumMagnitude(): BigFraction = when {
            lower != null && lower.signum() > 0 -> lower
            upper != null && upper.signum() < 0 -> upper.negated()
            else -> BigFraction.ZERO
        }

        fun maximumMagnitude(): BigFraction? =
            if (lower == null || upper == null) null else larger(lower.magnitude(), upper.magnitude())
    }

    private class Magnitude(val terms: List<LinearSourceTerm>, val constant: BigFraction)
}

private fun MutableMap<Int, BigFraction>.add(column: Int, value: BigFraction) {
    val sum = (get(column) ?: BigFraction.ZERO) + value
    if (sum.isZero) remove(column) else put(column, sum)
}

private fun Map<Int, BigFraction>.terms(): List<LinearSourceTerm> =
    map { (column, value) -> LinearSourceTerm(column, value.semantic()) }

private fun unit(column: Int) = listOf(LinearSourceTerm(column, SemanticRational.ONE))

private fun List<LinearSourceTerm>.negated(): List<LinearSourceTerm> =
    map { it.copy(coefficient = it.coefficient.fraction().negated().semantic()) }

private fun BigFraction.floorOnGrid(grid: BigInt): BigInt = (this * BigFraction.of(grid, BIG_ONE)).floorInteger()

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this

private fun larger(left: BigFraction, right: BigFraction): BigFraction = if (left >= right) left else right

private fun BigFraction.semantic(): SemanticRational = SemanticRational.fromFraction(this)

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
