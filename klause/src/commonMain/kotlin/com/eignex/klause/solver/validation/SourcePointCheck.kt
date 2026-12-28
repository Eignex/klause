package com.eignex.klause.solver.validation

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.ir.holds
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class SourceCheckEnded(val verdict: LinearSourceCheck) : Exception()

// One walk over a source point: its lifted graph, declarations, rows and extensions. A subclass supplies the
// arithmetic, orders the stages and reports the point. Every value a walk reads is a `V` of that one arithmetic, so a
// check is exact or measured throughout.
internal abstract class SourcePointCheck<V : Any>(
    protected val source: LinearSourceProblem,
    // The original coordinates, followed by the lifted ones. The graph defines only those the caller leaves out.
    protected val coordinates: ArrayList<V>,
    protected val stop: ExecutionControl,
    protected val quadratic: QuadraticSourceProblem?,
) {
    protected abstract val zero: V
    protected abstract val absolute: V

    fun check(): LinearSourceCheck = try {
        decide()
    } catch (ended: SourceCheckEnded) {
        ended.verdict
    }

    protected abstract fun decide(): LinearSourceCheck

    protected abstract fun visit()

    protected fun visited(): Boolean {
        visit()
        return false
    }

    protected abstract fun reject(): Nothing

    protected fun decline(): Nothing = throw SourceCheckEnded(LinearSourceCheck.Declined)

    protected abstract fun product(left: V, right: V): V
    protected abstract fun affine(terms: List<LinearSourceTerm>, constant: SemanticRational): V

    // Rejects a zero value.
    protected abstract fun reciprocal(value: V): V

    protected abstract fun irrational(definition: QuadraticSourceDefinition.Irrational): V

    protected abstract fun extremum(values: List<V>, maximum: Boolean): V

    // The sign of `value`, or null when the arithmetic leaves it open.
    protected abstract fun sign(value: V): Int?

    // A side of a comparison, which reads no slack.
    protected abstract fun comparand(value: LinearSourcePredicate.Affine): V

    protected abstract fun distinct(node: LinearSourcePredicate.Distinct): Boolean?

    // Whether a value that reads no slack is exactly one, or exactly zero.
    protected abstract fun matches(value: V, one: Boolean): Boolean

    protected abstract fun isDeclaredInteger(id: Int, binary: Boolean): Boolean

    protected class RowMeasurement<V>(
        val activity: V,
        val magnitude: V,
        // Largest of the positive and negative evaluated term sums, supplied when an equilibrated row widens
        // (`exponent < 0`) so its absolute slack stays bounded by the row's evaluated magnitude.
        val partScale: V? = null,
    )

    // The activity of a row, the sum of its term magnitudes, and optionally `max(posact, negact)`.
    protected abstract fun measure(row: LinearSourceRow, needParts: Boolean): RowMeasurement<V>

    // The absolute tolerance in source units on a row of equilibrated exponent `exponent`.
    protected abstract fun rowSlack(exponent: Int): V

    // Records the miss of a band and answers whether it exceeds the absolute tolerance; rejects one beyond its slack.
    protected abstract fun checkBand(
        value: V,
        lower: SemanticRational?,
        upper: SemanticRational?,
        magnitude: V,
        floor: V,
        partScale: V? = null,
    ): Boolean

    protected abstract fun checkExtension(extension: LinearSourceExtension)

    protected fun evaluateGraph() {
        for (definition in quadratic?.definitions.orEmpty()) {
            if (definition.result >= source.variableValues.size) break
            if (definition.result < coordinates.size) continue
            visit()
            check(definition.result == coordinates.size)
            coordinates += evaluate(definition)
        }
    }

    protected open fun evaluate(definition: QuadraticSourceDefinition): V = when (definition) {
        is QuadraticSourceDefinition.Product -> product(coordinates[definition.left], coordinates[definition.right])
        is QuadraticSourceDefinition.Affine -> affine(definition.terms, definition.constant)
        is QuadraticSourceDefinition.Reciprocal -> reciprocal(coordinates[definition.argument])
        is QuadraticSourceDefinition.Selection ->
            coordinates[if (holds(definition.condition)) definition.whenTrue else definition.whenFalse]
        is QuadraticSourceDefinition.Extremum ->
            extremum(definition.operands.map { coordinates[it] }, definition.maximum)
        is QuadraticSourceDefinition.Irrational -> irrational(definition)
    }

    protected fun holds(extension: LinearSourceExtension.Logical): Boolean = extension.predicateValue(
        stopped = ::visited,
        comparison = { node, _ -> sign(comparand(node.difference))?.let(node.relation::holds) },
        distinct = { node, _ -> distinct(node) },
    ) ?: decline()

    protected fun checkDeclarations(variables: List<LinearSourceVariable>) {
        for ((id, variable) in variables.withIndex()) {
            visit()
            if (variable.integer && !isDeclaredInteger(id, id in source.binaryColumns)) reject()
            checkBand(coordinates[id], variable.lower, variable.upper, zero, absolute)
        }
    }

    // The exponents of the rows whose miss exceeds the absolute tolerance. A null scale leaves every row as written.
    protected fun checkRows(scale: ToleranceRowScale?): Map<Int, Int> {
        val scaledRows = LinkedHashMap<Int, Int>()
        for ((id, row) in source.rowValues.withIndex()) {
            visit()
            if (row.indicator?.let { matches(coordinates[it.column], it.whenOne) } == false) continue
            val exponent = scale?.exponent(id) ?: 0
            val measured = measure(row, needParts = exponent < 0)
            if (checkBand(measured.activity, row.lower, row.upper, measured.magnitude, rowSlack(exponent),
                    measured.partScale)
            ) {
                scaledRows[id] = exponent
            }
        }
        return scaledRows
    }

    protected fun checkExtensions() {
        for (extension in source.extensions) {
            visit()
            checkExtension(extension)
        }
    }
}

// The walk of an arithmetic that states a residual as one of its own values, which its misses and slacks share.
internal abstract class ResidualPointCheck<V : Any>(
    source: LinearSourceProblem,
    coordinates: ArrayList<V>,
    stop: ExecutionControl,
    quadratic: QuadraticSourceProblem?,
) : SourcePointCheck<V>(source, coordinates, stop, quadratic) {
    private val order = Comparator<V> { left, right -> compare(left, right) }
    private var visits = 0

    protected abstract val one: V
    protected abstract val relative: V
    protected abstract val readsRelative: Boolean

    protected abstract fun constant(value: BigFraction): V
    protected abstract fun constant(value: SemanticRational): V
    protected abstract fun compare(left: V, right: V): Int
    protected abstract fun negate(value: V): V
    protected abstract fun magnitudeOf(value: V): V
    protected abstract fun add(left: V, right: V): V
    protected abstract fun subtract(left: V, right: V): V
    protected abstract fun multiply(left: V, right: V): V
    protected abstract fun sum(values: List<V>): V

    // The positive part of `miss` when `slack` covers it, or null when it does not.
    protected abstract fun covered(miss: V, slack: V): V?

    protected abstract fun record(missed: V)

    // The miss of an extension the point satisfies within its slack; rejects the point otherwise.
    fun extensionMiss(extension: LinearSourceExtension): V = violation(extension) ?: reject()

    final override fun checkExtension(extension: LinearSourceExtension) = record(extensionMiss(extension))

    final override fun visit() {
        stop.charge(1L)
        if (++visits % SOURCE_POINT_POLL_BATCH == 0 && stop()) decline()
    }

    final override fun reject(): Nothing =
        throw SourceCheckEnded(if (stop()) LinearSourceCheck.Declined else LinearSourceCheck.Rejected)

    protected fun larger(left: V, right: V): V = if (compare(left, right) >= 0) left else right

    protected fun smaller(left: V, right: V): V = if (compare(left, right) <= 0) left else right

    // A widened equilibrated row (`exponent < 0`, supplying `partScale`) caps its absolute slack at
    // `absolute * max(1, |bound|, max(posact, negact))` so zeroed large-coefficient terms never widen the row beyond
    // its evaluated magnitude.
    protected open fun effectiveFloor(bound: V, floor: V, partScale: V?): V {
        if (partScale == null) return floor
        val evaluatedScale = larger(one, larger(magnitudeOf(bound), partScale))
        return smaller(floor, multiply(absolute, evaluatedScale))
    }

    // The amount `value` lies outside its band, or null when the slack does not cover it.
    protected fun bandMiss(value: V, lower: V?, upper: V?, magnitude: V, floor: V, partScale: V? = null): V? {
        val low = lower?.let {
            covered(subtract(it, value), slack(it, magnitude, effectiveFloor(it, floor, partScale))) ?: return null
        }
        val high = upper?.let {
            covered(subtract(value, it), slack(it, magnitude, effectiveFloor(it, floor, partScale))) ?: return null
        }
        return larger(low ?: zero, high ?: zero)
    }

    protected fun slack(bound: V, magnitude: V, floor: V): V =
        if (!readsRelative) floor else larger(floor, multiply(relative, larger(magnitudeOf(bound), magnitude)))

    // The miss of `result = expected`, read as a row over both values.
    protected fun residual(result: V, expected: V): V? = covered(
        magnitudeOf(subtract(result, expected)),
        slack(zero, add(magnitudeOf(result), magnitudeOf(expected)), absolute),
    )

    private fun violation(extension: LinearSourceExtension): V? = when (extension) {
        is LinearSourceExtension.Logical -> if (holds(extension)) zero else null
        is LinearSourceExtension.OrderedSet -> {
            val miss = extension.requiredZeroSlack(zero, order, { magnitudeOf(coordinates[it]) },
                ::visited) ?: decline()
            covered(miss, absolute)
        }
        is LinearSourceExtension.SemiRange -> {
            val value = coordinates[extension.column]
            val lower = extension.lower?.let { constant(it) }
            val upper = extension.upper?.let { constant(it) }
            smallest(listOfNotNull(
                bandMiss(value, lower, upper, zero, absolute), covered(magnitudeOf(value), absolute),
            ))
        }
        is LinearSourceExtension.Complementarity -> complementarity(extension)
        is LinearSourceExtension.Extremum -> {
            val values = ArrayList<V>(extension.operands.size + 1)
            for (operand in extension.operands) {
                visit()
                val value = coordinates[operand.column]
                values += if (operand.negated) negate(value) else value
            }
            extension.constant?.let { values += constant(it) }
            residual(coordinates[extension.result], extremum(values, extension.maximum))
        }
        is LinearSourceExtension.AbsoluteSum -> {
            val magnitudes = extension.operands.map { column ->
                visit()
                magnitudeOf(coordinates[column])
            }
            residual(coordinates[extension.result], sum(magnitudes))
        }
        is LinearSourceExtension.NonzeroCount -> {
            val count = extension.operands.count { column ->
                visit()
                !matches(coordinates[column], one = false)
            }
            residual(coordinates[extension.result], constant(BigFraction.ofLong(count.toLong())))
        }
        is LinearSourceExtension.Piecewise -> piecewise(extension)
        is LinearSourceExtension.BooleanFold -> {
            val decisive = extension.operands.any { column ->
                visit()
                matches(coordinates[column], one = false) == extension.conjunction
            }
            if (matches(coordinates[extension.result], one = decisive != extension.conjunction)) zero else null
        }
    }

    private fun complementarity(extension: LinearSourceExtension.Complementarity): V? {
        val value = coordinates[extension.column]
        val activity = coordinates[extension.body]
        val relativeCoversAll = compare(relative, constant(BigFraction.ONE)) >= 0
        fun branch(bound: V, endpoint: V, wrongSign: V): V? {
            val atBound = covered(endpoint, slack(bound, zero, absolute)) ?: return null
            val signed = if (relativeCoversAll) larger(wrongSign, zero)
            else covered(wrongSign, absolute) ?: return null
            return larger(atBound, signed)
        }
        val lower = extension.lower?.let { constant(it) }
        val upper = extension.upper?.let { constant(it) }
        return smallest(listOfNotNull(
            branch(zero, zero, magnitudeOf(activity)),
            lower?.let { branch(it, subtract(value, it), negate(activity)) },
            upper?.let { branch(it, subtract(it, value), activity) },
        ))
    }

    private fun piecewise(extension: LinearSourceExtension.Piecewise): V? {
        val input = coordinates[extension.input]
        val result = coordinates[extension.result]
        return smallest(extension.segments.mapNotNull { segment ->
            visit()
            val lower = segment.lower?.let { constant(it) }
            val upper = segment.upper?.let { constant(it) }
            val outside = bandMiss(input, lower, upper, zero, absolute) ?: return@mapNotNull null
            val expected = add(multiply(constant(segment.slope), input), constant(segment.offset))
            residual(result, expected)?.let { larger(it, outside) }
        })
    }

    private fun smallest(values: List<V>): V? = values.minWithOrNull(order)
}
