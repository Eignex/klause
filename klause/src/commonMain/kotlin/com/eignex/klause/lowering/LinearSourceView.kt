package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.arithmetic.LinearIntervalIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal class LinearSourceView(
    val source: LinearSourceProblem,
    val model: Problem,
    val objective: LinearObjectiveSpec?,
    val columns: IntArray,
    val sourceIntegerCoordinates: List<Int>,
    val sourceRealCoordinates: List<Int>,
    val exact: Boolean,
    val constraintsExact: Boolean,
    val objectiveScale: BigFraction,
    val constraintFactorCount: Int,
    val exponentialCoordinates: List<QuadraticSourceDefinition.Exponential> = emptyList(),
    val circularCoordinates: List<QuadraticSourceDefinition.Circular> = emptyList(),
    val atan2Coordinates: List<QuadraticSourceDefinition.Atan2> = emptyList(),
)

// [negativeZeroBound] reports whether a zero bound of source column `index` was written as binary64 -0.0; its
// sign is applied before the model takes ownership of the bound arrays.
internal fun lowerLinearSource(
    source: LinearSourceProblem,
    settings: ProblemSettings,
    numerical: Boolean,
    stop: ExecutionControl,
    allowIntegralRealBounds: Boolean = true,
    projectedRealBounds: Map<Int, FloatInterval> = emptyMap(),
    hardExtensions: List<LinearSourceExtension> = emptyList(),
    negativeZeroBound: ((index: Int, upper: Boolean) -> Boolean)? = null,
): LinearSourceView? {
    if (stop()) return null
    val integralBounds = if (allowIntegralRealBounds) {
        source.integralRealBounds(stop) ?: return null
    } else arrayOfNulls(source.variableValues.size)
    val sourceExtensions = source.extensionsWithFixedZeroCounts(stop) ?: return null
    val extensions = if (hardExtensions.isEmpty()) sourceExtensions else sourceExtensions + hardExtensions
    val floating = numerical && extensions.isEmpty() && source.variableValues.none { it.integer } &&
        integralBounds.all { it == null } &&
        source.canProjectToDouble(stop)
    if (stop()) return null
    var integers = 0
    var reals = 0
    val columns = IntArray(source.variableValues.size)
    val sourceIntegers = ArrayList<Int>()
    val sourceReals = ArrayList<Int>()
    for (index in columns.indices) {
        stop.charge(1L)
        if (stop()) return null
        val variable = source.variableValues[index]
        columns[index] = if (variable.integer || integralBounds[index] != null) {
            Term.ofIntVar(integers++)
        } else Term.ofRealVar(reals++)
        if (variable.integer) sourceIntegers += Term.intVar(columns[index]) else sourceReals += columns[index]
    }
    var nextSelector = integers
    var nextExtensionReal = reals
    var booleans = 0
    var nextExtensionBoolean = 0
    val extensionTolerance = source.extensions.takeIf { it.isNotEmpty() }?.let {
        LinearExtensionTolerance(source.semantics.effective.feasibilityTolerance)
    }
    val hardTolerance = hardExtensions.takeIf { it.isNotEmpty() }?.let { LinearExtensionTolerance(null) }
    fun toleranceAt(index: Int): LinearExtensionTolerance =
        checkNotNull(if (index < source.extensions.size) extensionTolerance else hardTolerance)
    for ((index, extension) in extensions.withIndex()) {
        stop.charge(1L)
        if (stop()) return null
        val tolerance = toleranceAt(index)
        integers += extension.selectors(tolerance)
        reals += extension.auxiliaryReals(tolerance)
        booleans += extension.auxiliaryBooleans(tolerance)
    }
    val lower = LongArray(integers)
    val upper = LongArray(integers) { if (it >= nextSelector) 1L else 0L }
    val openLower = Bits(integers)
    val openUpper = Bits(integers)
    val realLower = DoubleArray(reals) { Double.NEGATIVE_INFINITY }
    val realUpper = DoubleArray(reals) { Double.POSITIVE_INFINITY }
    val factors = ArrayList<Factor>()
    var exact = true
    fun projected(value: BigFraction): Double {
        val result = value.toDouble()
        if (BigFraction.ofDouble(result) != value) exact = false
        return result
    }
    fun row(terms: List<LinearSourceTerm>, relation: LinearOp, bound: BigFraction): LinearRow {
        val refs = IntArray(terms.size) { columns[terms[it].column] }
        if (!floating || terms.isEmpty()) {
            return ExactLinear.of(refs, terms.map { it.coefficient.fraction() }, relation, bound)
        }
        return Linear(
            intArrayOf(),
            doubleArrayOf(),
            IntArray(refs.size) { Term.realVar(refs[it]) },
            DoubleArray(terms.size) { projected(terms[it].coefficient.fraction()) },
            relation,
            projected(bound),
        )
    }
    for ((index, variable) in source.variableValues.withIndex()) {
        stop.charge(1L)
        if (stop()) return null
        val reference = columns[index]
        if (floating) {
            val id = Term.realVar(reference)
            variable.lower?.let { realLower[id] = projected(it.fraction()) }
            variable.upper?.let { realUpper[id] = projected(it.fraction()) }
            if (realLower[id] > realUpper[id]) {
                factors += row(
                    listOf(LinearSourceTerm(index, SemanticRational.ONE)),
                    LinearOp.LE,
                    requireNotNull(variable.upper).fraction(),
                ) as Factor
                realUpper[id] = realLower[id]
            }
        } else {
            val terms = listOf(LinearSourceTerm(index, SemanticRational.ONE))
            variable.lower?.let { factors += row(terms, LinearOp.GE, it.fraction()) as Factor }
            variable.upper?.let { factors += row(terms, LinearOp.LE, it.fraction()) as Factor }
            if (Term.isInt(reference)) {
                val id = Term.intVar(reference)
                val derived = integralBounds[index]
                val lo = (derived?.first?.num ?: variable.lower?.fraction()?.ceilInteger())?.takeIf { it.fitsLong() }
                val hi = (derived?.second?.num ?: variable.upper?.fraction()?.negated()?.ceilInteger()?.let { -it })
                    ?.takeIf { it.fitsLong() }
                if (lo == null) openLower.set(id) else lower[id] = lo.toLongExact()
                if (hi == null) openUpper.set(id) else upper[id] = hi.toLongExact()
                if (lo != null && hi != null && lower[id] > upper[id]) upper[id] = lower[id]
            }
        }
    }
    for (original in source.rowValues) {
        stop.charge(original.termValues.size.toLong() + 1L)
        if (stop()) return null
        fun add(bound: BigFraction, relation: LinearOp) {
            val comparison = row(original.termValues, relation, bound)
            val guard = original.indicator
            factors += if (guard == null) comparison as Factor else {
                LinearIndicator(Term.intVar(columns[guard.column]), guard.whenOne, comparison as ExactLinear)
            }
        }
        if (original.lower != null && original.lower == original.upper) {
            add(original.lower.fraction(), LinearOp.EQ)
        } else if (original.lower != null && original.upper != null) {
            val terms = original.termValues
            val interval = if (floating && terms.isNotEmpty()) Linear.realInterval(
                emptyIntArray(),
                emptyDoubleArray(),
                IntArray(terms.size) { Term.realVar(columns[terms[it].column]) },
                DoubleArray(terms.size) { projected(terms[it].coefficient.fraction()) },
                projected(original.lower.fraction()),
                projected(original.upper.fraction()),
            ) else ExactLinearInterval.of(
                IntArray(terms.size) { columns[terms[it].column] },
                terms.map { it.coefficient.fraction() },
                original.lower.fraction(),
                original.upper.fraction(),
            )
            val guard = original.indicator
            factors += if (guard == null) interval else {
                LinearIntervalIndicator(
                    Term.intVar(columns[guard.column]), guard.whenOne, interval as ExactLinearInterval,
                )
            }
        } else {
            original.lower?.let { add(it.fraction(), LinearOp.GE) }
            original.upper?.let { add(it.fraction(), LinearOp.LE) }
        }
    }
    for ((index, extension) in extensions.withIndex()) {
        if (!extension.lower(columns, factors, { nextSelector++ }, { nextExtensionReal++ }, { nextExtensionBoolean++ },
                toleranceAt(index), stop)
        ) return null
        if (source.semantics.relaxesFeasibility && index < source.extensions.size) exact = false
    }
    check(nextSelector == integers && nextExtensionReal == reals && nextExtensionBoolean == booleans)
    val constraintsExact = exact
    val constraintFactorCount = factors.size
    var objectiveScale = BigFraction.ONE
    val objective = source.objective?.let { original ->
        val integral = MutableList(integers) { BigFraction.ZERO }
        var onlyIntegers = true
        for (term in original.termValues) {
            stop.charge(1L)
            if (stop()) return null
            val reference = columns[term.column]
            if (Term.isReal(reference)) {
                onlyIntegers = false
            } else integral[Term.intVar(reference)] += term.coefficient.fraction()
        }
        var multiplier = BIG_ONE
        if (onlyIntegers) {
            for (value in integral + original.constant.fraction()) {
                stop.charge(1L)
                if (stop()) return null
                multiplier = (multiplier / multiplier.gcd(value.den)) * value.den
                if (!multiplier.fitsLong()) break
            }
        }
        val scale = BigFraction.of(multiplier, BIG_ONE)
        val scaled = if (onlyIntegers && multiplier.fitsLong()) integral.map { it * scale } else null
        val constant = original.constant.fraction() * scale
        if (scaled != null && constant.fitsObjectiveLong() && scaled.all { it.fitsObjectiveLong() }) {
            objectiveScale = scale
            LinearObjectiveSpec(
                intCoefficients = LongArray(integers) { scaled[it].num.toLongExact() },
                constant = constant.num.toLongExact(),
            )
        } else {
            val auxiliary = reals++
            val refs = IntArray(original.termValues.size + 1) { index ->
                if (index == original.termValues.size) {
                    Term.ofRealVar(auxiliary)
                } else {
                    columns[original.termValues[index].column]
                }
            }
            val coefficients = original.termValues.map { it.coefficient.fraction() } + BigFraction.MINUS_ONE
            factors += if (floating) {
                Linear(
                    intArrayOf(),
                    doubleArrayOf(),
                    IntArray(refs.size) { Term.realVar(refs[it]) },
                    DoubleArray(coefficients.size) { projected(coefficients[it]) },
                    LinearOp.EQ,
                    projected(original.constant.fraction().negated()),
                )
            } else {
                ExactLinear.of(refs, coefficients, LinearOp.EQ, original.constant.fraction().negated())
            }
            LinearObjectiveSpec(realCoefficients = DoubleArray(reals) { if (it == auxiliary) 1.0 else 0.0 })
        }
    }
    if (stop()) return null
    val modelLower = DoubleArray(reals) { if (it < realLower.size) realLower[it] else Double.NEGATIVE_INFINITY }
    val modelUpper = DoubleArray(reals) { if (it < realUpper.size) realUpper[it] else Double.POSITIVE_INFINITY }
    for ((index, bound) in projectedRealBounds) {
        stop.charge(1L)
        if (stop()) return null
        val reference = columns[index]
        check(Term.isReal(reference))
        val id = Term.realVar(reference)
        modelLower[id] = maxOf(modelLower[id], bound.lo)
        modelUpper[id] = minOf(modelUpper[id], bound.hi)
    }
    if (negativeZeroBound != null) for ((index, reference) in columns.withIndex()) {
        if (!Term.isReal(reference)) continue
        val id = Term.realVar(reference)
        if (modelLower[id] == 0.0 && negativeZeroBound(index, false)) modelLower[id] = -0.0
        if (modelUpper[id] == 0.0 && negativeZeroBound(index, true)) modelUpper[id] = -0.0
    }
    val model = Problem(
        settings = settings,
        semantics = source.semantics,
        numBoolVars = booleans,
        intBounds = IntBounds.fromModelBounds(lower, upper, openLower, openUpper),
        factors = factors.toTypedArray(),
        numRealVars = reals,
        realLower = modelLower,
        realUpper = modelUpper,
    )
    return LinearSourceView(
        source, model, objective, columns, sourceIntegers, sourceReals, exact, constraintsExact, objectiveScale,
        constraintFactorCount,
    ).takeUnless { stop() }
}

private fun BigFraction.fitsObjectiveLong(): Boolean =
    den == BIG_ONE && num.fitsLong() && num.toLongExact() != Long.MIN_VALUE

private fun LinearSourceProblem.canProjectToDouble(stop: ExecutionControl): Boolean {
    fun supported(value: SemanticRational?): Boolean {
        stop.charge(1L)
        if (stop()) return false
        if (value == null) return true
        val fraction = value.fraction()
        val projected = fraction.toDouble()
        return projected.isFinite() && (fraction.isZero || projected != 0.0)
    }
    return variableValues.all { supported(it.lower) && supported(it.upper) } &&
        rowValues.all { row ->
            supported(row.lower) && supported(row.upper) &&
                row.termValues.all { supported(it.coefficient) }
        } &&
        (objective?.let { objective ->
            supported(objective.constant) && objective.termValues.all { supported(it.coefficient) }
        } != false)
}

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
