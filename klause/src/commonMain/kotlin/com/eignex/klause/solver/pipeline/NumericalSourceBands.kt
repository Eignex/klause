package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

// Spatial bounds cover the source's feasibility bands. Generated links are added after this projection.
internal fun LinearSourceProblem.numericalSourceBands(
    originalRows: LinearSourceProblem,
    stop: ExecutionControl,
): LinearSourceProblem? {
    val policy = requireNotNull(semantics.effective.feasibilityTolerance)
    val rowScale = originalRows.toleranceRowScale(stop) ?: return null
    val absolute = policy.absolute.fraction()
    val bands = NumericalSourceBands(this, absolute, policy.relative.fraction(), stop)
    if (!bands.prepareDeclarations()) return null
    for ((id, row) in rowValues.withIndex()) {
        val floor = if (id < originalRows.rowValues.size) rowScale.absoluteSlack(absolute, rowScale.exponent(id))
        else absolute
        if (!bands.add(row, floor)) return null
    }
    return bands.finish()
}

internal fun LinearSourceProblem.countNeedsSourceBands(tolerance: SourceTolerance?, stop: ExecutionControl): Boolean? {
    if (tolerance == null || tolerance.isExact || tolerance.relative >= SemanticRational.ONE) return false
    return extensions.any { extension ->
        stop.charge(1L)
        if (stop()) return null
        extension is LinearSourceExtension.NonzeroCount
    }
}

internal fun numericalSourceWitnessRows(
    rows: List<ExactRationalInequality>,
    realColumns: Int,
    stop: ExecutionControl,
): List<ExactRationalInequality>? {
    val closedSides = HashSet<NormalizedWitnessSide>()
    val normalized = rows.map { row ->
        stop.charge(1L + row.columns.size)
        if (stop()) return null
        if (row.columns.firstOrNull()?.let { it < realColumns } != true) return@map null
        // Denominator clearing can make a unit of common margin smaller than roundoff in the source row.
        val scale = row.coefficients.fold(row.rhs.magnitude()) { largest, coefficient ->
            val magnitude = coefficient.magnitude()
            if (magnitude > largest) magnitude else largest
        }.reciprocal()
        NormalizedWitnessSide(row.columns.toList(), row.coefficients.map { it * scale }, row.rhs * scale).also {
            if (!row.strict) closedSides += it
        }
    }
    return rows.mapIndexed { index, row ->
        stop.charge(1L + row.columns.size)
        if (stop()) return null
        val side = normalized[index] ?: return@mapIndexed row
        if (!row.strict && side.opposite() in closedSides) row
        else ExactRationalInequality(row.columns, side.coefficients, side.rhs, strict = true)
    }
}

private data class NormalizedWitnessSide(
    val columns: List<Int>,
    val coefficients: List<BigFraction>,
    val rhs: BigFraction,
) {
    fun opposite() = NormalizedWitnessSide(columns, coefficients.map(BigFraction::negated), rhs.negated())
}

private fun LinearSourceVariable.numericalDeclarationBand(
    absolute: BigFraction,
    relative: BigFraction,
    binary: Boolean,
): LinearSourceVariable {
    fun slack(bound: BigFraction): BigFraction {
        val scaled = relative * bound.magnitude()
        return if (absolute >= scaled) absolute else scaled
    }
    val lo = lower?.fraction()?.let { (it - slack(it)).semantic() }
    val hi = upper?.fraction()?.let { (it + slack(it)).semantic() }
    return if (binary) {
        copy(lower = maxOf(lo ?: SemanticRational.ZERO, SemanticRational.ZERO),
            upper = minOf(hi ?: SemanticRational.ONE, SemanticRational.ONE))
    } else copy(lower = lo, upper = hi)
}

private class NumericalSourceBands(
    private val source: LinearSourceProblem,
    private val absolute: BigFraction,
    private val relative: BigFraction,
    private val stop: ExecutionControl,
) {
    private val columns = ArrayList<LinearSourceVariable>(source.variableValues.size)
    private val names = HashSet<String>()
    private val rows = ArrayList<LinearSourceRow>(source.rowValues.size)
    private val magnitudes = HashMap<Int, LinearSourceTerm>()

    fun prepareDeclarations(): Boolean {
        for ((id, variable) in source.variableValues.withIndex()) {
            stop.charge(1L)
            if (stop()) return false
            columns += variable.numericalDeclarationBand(absolute, relative, id in source.binaryColumns)
            names += variable.name
        }
        return true
    }

    fun add(row: LinearSourceRow, floor: BigFraction): Boolean {
        stop.charge(1L + row.termValues.size)
        if (stop()) return false
        if (row.lower == null && row.upper == null) return true
        if (relative.isZero || row.termValues.isEmpty()) {
            val lower = row.lower?.fraction()?.let { (it - fixedSlack(it, floor)).semantic() }
            val upper = row.upper?.fraction()?.let { (it + fixedSlack(it, floor)).semantic() }
            rows += LinearSourceRow(row.termValues, lower, upper, row.indicator)
            return true
        }
        val weighted = row.termValues.mapNotNull { term ->
            stop.charge(1L)
            if (stop()) return false
            val weight = term.coefficient.fraction().magnitude() * relative
            if (weight.isZero) return@mapNotNull null
            val magnitude = magnitudes.getOrPut(term.column) { magnitude(term.column) }
            LinearSourceTerm(magnitude.column, (magnitude.coefficient.fraction() * weight).negated().semantic())
        }
        row.lower?.let {
            addUpper(row.termValues.map(::negate), it.fraction().negated(), floor, weighted, row.indicator)
        }
        row.upper?.let { addUpper(row.termValues, it.fraction(), floor, weighted, row.indicator) }
        return !stop()
    }

    private fun addUpper(
        terms: List<LinearSourceTerm>,
        bound: BigFraction,
        floor: BigFraction,
        weighted: List<LinearSourceTerm>,
        indicator: LinearSourceIndicator?,
    ) {
        val fixed = (bound + fixedSlack(bound, floor)).semantic()
        if (weighted.isEmpty()) {
            rows += LinearSourceRow(terms, upper = fixed, indicator = indicator)
            return
        }
        val choice = addToleranceChoice(indicator, ::integerChoice, rows::add)
        rows += LinearSourceRow(terms, upper = fixed, indicator = LinearSourceIndicator(choice, whenOne = false))
        val relativeMode = LinearSourceIndicator(choice, whenOne = true)
        // The fixed side already admits every point below this boundary.
        rows += LinearSourceRow(terms, lower = fixed, indicator = relativeMode)
        rows += LinearSourceRow(terms + weighted, upper = bound.semantic(), indicator = relativeMode)
    }

    private fun magnitude(id: Int): LinearSourceTerm {
        val source = columns[id]
        if (source.lower?.let { it >= SemanticRational.ZERO } == true) return unitTerm(id)
        if (source.upper?.let { it <= SemanticRational.ZERO } == true) return negate(unitTerm(id))
        val magnitude = newColumn(integer = false, SemanticRational.ZERO, upper = null)
        val sign = integerChoice(1L)
        val result = unitTerm(magnitude)
        val argument = unitTerm(id)
        val zero = SemanticRational.ZERO
        rows += LinearSourceRow(listOf(result, negate(argument)), zero, zero, LinearSourceIndicator(sign, true))
        rows += LinearSourceRow(listOf(result, argument), zero, zero, LinearSourceIndicator(sign, false))
        return result
    }

    private fun integerChoice(upper: Long): Int = newColumn(integer = true, SemanticRational.ZERO,
        SemanticRational.ofLong(upper))

    private fun newColumn(integer: Boolean, lower: SemanticRational, upper: SemanticRational?): Int {
        val index = columns.size
        var name = "_sourceBand$index"
        while (!names.add(name)) name += "_"
        columns += LinearSourceVariable(name, integer, lower, upper)
        return index
    }

    private fun fixedSlack(bound: BigFraction, floor: BigFraction): BigFraction {
        val scaled = relative * bound.magnitude()
        return if (floor >= scaled) floor else scaled
    }

    fun finish(): LinearSourceProblem? = if (stop()) null else LinearSourceProblem(
        columns, rows, source.objective, source.semantics, source.binaryColumns, source.extensions,
    )
}

internal fun addToleranceChoice(
    guard: LinearSourceIndicator?,
    newChoice: (Long) -> Int,
    addRow: (LinearSourceRow) -> Unit,
): Int {
    val choice = newChoice(if (guard == null) 1L else 2L)
    if (guard != null) {
        // State two is reserved for an inactive source indicator, including nonbinary trigger domains.
        addRow(LinearSourceRow(listOf(unitTerm(choice)), upper = SemanticRational.ONE, indicator = guard))
        val enabled = if (guard.whenOne) SemanticRational.ONE else SemanticRational.ZERO
        for (relative in listOf(false, true)) {
            addRow(LinearSourceRow(listOf(unitTerm(guard.column)), enabled, enabled,
                LinearSourceIndicator(choice, relative)))
        }
    }
    return choice
}

private fun unitTerm(column: Int) = LinearSourceTerm(column, SemanticRational.ONE)

private fun negate(term: LinearSourceTerm) = term.copy(coefficient = term.coefficient.fraction().negated().semantic())

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this

private fun BigFraction.semantic(): SemanticRational = SemanticRational.fromFraction(this)

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
