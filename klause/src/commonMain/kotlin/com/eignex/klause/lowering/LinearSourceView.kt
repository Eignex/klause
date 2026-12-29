package com.eignex.klause.lowering

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.NormalizedExactRow
import com.eignex.klause.factor.arithmetic.buildExactIntervalRow
import com.eignex.klause.factor.arithmetic.buildExactLinear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.lcm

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
    val elementaryCoordinates: List<QuadraticSourceDefinition.Elementary> = emptyList(),
    val sourceRowByFactor: IntArray = emptyIntArray(),
    val sourceRowScaleByFactor: Array<BigInt> = emptyArray(),
) {
    fun sourceRowIndex(factorIndex: Int): Int =
        if (factorIndex in sourceRowByFactor.indices) sourceRowByFactor[factorIndex] else -1

    fun sourceRowScale(factorIndex: Int): BigInt =
        if (factorIndex in sourceRowScaleByFactor.indices) sourceRowScaleByFactor[factorIndex] else BIG_ONE
}

// `negativeZeroBound` reports whether a zero bound of source column `index` was written as binary64 -0.0; its
// sign is applied before the model takes ownership of the bound arrays.
internal fun lowerLinearSource(
    source: LinearSourceProblem,
    settings: ProblemSettings,
    numerical: Boolean,
    stop: ExecutionControl,
    allowIntegralRealBounds: Boolean = true,
    projectedRealBounds: Map<Int, FloatInterval> = emptyMap(),
    hardExtensions: List<LinearSourceExtension> = emptyList(),
    allowBooleanIndicators: Boolean = true,
    sourceRowCount: Int = source.rowValues.size,
    directRealBounds: Boolean = false,
    signDeclarations: LinearSourceProblem = source,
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
    val indicatorColumns = BooleanArray(source.variableValues.size)
    for (original in source.rowValues) {
        original.indicator?.let { indicatorColumns[it.column] = true }
    }
    val feasibility = source.semantics.effective.feasibilityTolerance
    val binaryTolerance = feasibility == null ||
        (feasibility.absolute < SemanticRational.ONE && feasibility.relative < SemanticRational.ONE)
    fun isBooleanIndicator(index: Int): Boolean {
        if (!allowBooleanIndicators || !indicatorColumns[index]) return false
        val variable = source.variableValues[index]
        if (!variable.integer) return false
        if (index in source.binaryColumns) return true
        if (!binaryTolerance) return false
        val lo = variable.lower?.fraction()?.ceilInteger() ?: return false
        val hi = variable.upper?.fraction()?.floorInteger() ?: return false
        return lo == BIG_ZERO && hi == BIG_ONE
    }
    var booleans = 0
    var integers = 0
    var reals = 0
    val columns = IntArray(source.variableValues.size)
    val sourceIntegers = ArrayList<Int>()
    val sourceReals = ArrayList<Int>()
    for (index in columns.indices) {
        if (stop.stoppedAfter()) return null
        val variable = source.variableValues[index]
        columns[index] = when {
            isBooleanIndicator(index) -> Term.ofLit(Lit.make(booleans++, true))
            variable.integer || integralBounds[index] != null -> Term.ofIntVar(integers++)
            else -> Term.ofRealVar(reals++)
        }
        if (variable.integer) sourceIntegers += columns[index] else sourceReals += columns[index]
    }
    fun guardChannelKind(column: Int, whenOne: Boolean): GuardChannelKind {
        if (!binaryTolerance) return GuardChannelKind.BOTH
        val variable = source.variableValues[column]
        val trigger = if (whenOne) BigFraction.ONE else BigFraction.ZERO
        if (variable.lower != null && variable.lower.fraction() >= trigger) return GuardChannelKind.UPPER_ONLY
        if (variable.upper != null && variable.upper.fraction() <= trigger) return GuardChannelKind.LOWER_ONLY
        return GuardChannelKind.BOTH
    }
    val nonBinaryGuards = LinkedHashMap<Pair<Int, Boolean>, GuardChannelKind>()
    for (original in source.rowValues) {
        val guard = original.indicator ?: continue
        if (!Term.isBool(columns[guard.column])) {
            nonBinaryGuards.getOrPut(guard.column to guard.whenOne) { guardChannelKind(guard.column, guard.whenOne) }
        }
    }
    var nextChannelBoolean = booleans
    booleans += nonBinaryGuards.values.sumOf { if (it == GuardChannelKind.BOTH) 3 else 1 }
    val extensionBoolStart = booleans
    var nextExtensionBoolean = booleans
    var nextExtensionReal = reals
    val extensionTolerance = source.extensions.takeIf { it.isNotEmpty() }?.let {
        LinearExtensionTolerance(source.semantics.effective.feasibilityTolerance)
    }
    val hardTolerance = hardExtensions.takeIf { it.isNotEmpty() }?.let { LinearExtensionTolerance(null) }
    fun toleranceAt(index: Int): LinearExtensionTolerance =
        checkNotNull(if (index < source.extensions.size) extensionTolerance else hardTolerance)
    val absoluteSigns = arrayOfNulls<IntArray>(extensions.size)
    for ((index, extension) in extensions.withIndex()) {
        if (stop.stoppedAfter()) return null
        val tolerance = toleranceAt(index)
        val choices = if (extension is LinearSourceExtension.AbsoluteSum) {
            val signs = extension.signs(signDeclarations, tolerance, stop) ?: return null
            absoluteSigns[index] = signs
            signs.count { it == 0 }
        } else 0
        reals += extension.auxiliaryReals(tolerance, choices)
        booleans += extension.auxiliaryBooleans(tolerance, choices)
    }
    val lower = LongArray(integers)
    val upper = LongArray(integers)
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
    fun projected(value: SemanticRational): Double {
        val fast = value.exactDoubleOrNaN
        if (!fast.isNaN()) return fast
        return projected(value.fraction())
    }
    fun boundRow(index: Int, relation: LinearOp, bound: SemanticRational): Linear =
        Linear.exact(intArrayOf(columns[index]), listOf(BigFraction.ONE), relation, bound.fraction())
    fun realRow(variables: IntArray, coefficients: DoubleArray, relation: LinearOp, bound: Double): Linear =
        Linear(emptyIntArray(), emptyDoubleArray(), variables, coefficients, relation, bound)
    for ((index, variable) in source.variableValues.withIndex()) {
        if (stop.stoppedAfter()) return null
        val reference = columns[index]
        if (Term.isBool(reference)) {
            fun excludes(value: SemanticRational): Boolean =
                (variable.lower != null && variable.lower > value) || (variable.upper != null && variable.upper < value)
            val lit = Term.lit(reference)
            if (excludes(SemanticRational.ZERO)) factors += Clause(intArrayOf(lit))
            if (excludes(SemanticRational.ONE)) factors += Clause(intArrayOf(Lit.negate(lit)))
            continue
        }
        if (floating) {
            val id = Term.realVar(reference)
            variable.lower?.let { realLower[id] = projected(it) }
            variable.upper?.let { realUpper[id] = projected(it) }
            if (realLower[id] > realUpper[id]) {
                factors += realRow(intArrayOf(id), doubleArrayOf(1.0), LinearOp.LE, realUpper[id])
                realUpper[id] = realLower[id]
            }
        } else if ((numerical || directRealBounds) && Term.isReal(reference)) {
            val lo = variable.lower
            val hi = variable.upper
            val least = lo?.toDouble() ?: Double.NEGATIVE_INFINITY
            val most = hi?.toDouble() ?: Double.POSITIVE_INFINITY
            if (lo?.projectsExactlyToDouble() != false && hi?.projectsExactlyToDouble() != false && least <= most) {
                val id = Term.realVar(reference)
                realLower[id] = least
                realUpper[id] = most
            } else {
                lo?.let { factors += boundRow(index, LinearOp.GE, it) }
                hi?.let { factors += boundRow(index, LinearOp.LE, it) }
            }
        } else {
            variable.lower?.let { factors += boundRow(index, LinearOp.GE, it) }
            variable.upper?.let { factors += boundRow(index, LinearOp.LE, it) }
            if (Term.isInt(reference)) {
                val id = Term.intVar(reference)
                val derived = integralBounds[index]
                val lo = if (derived != null) {
                    derived.first.numeratorLongOrNull()
                } else {
                    variable.lower?.fraction()?.ceilLongOrNull()
                }
                val hi = if (derived != null) {
                    derived.second.numeratorLongOrNull()
                } else {
                    variable.upper?.fraction()?.floorLongOrNull()
                }
                if (lo == null) openLower.set(id) else lower[id] = lo
                if (hi == null) openUpper.set(id) else upper[id] = hi
                if (lo != null && hi != null && lower[id] > upper[id]) upper[id] = lower[id]
            }
        }
    }
    val nonBinaryGuardLits = HashMap<Pair<Int, Boolean>, Int>(nonBinaryGuards.size)
    fun guardLiteral(guard: LinearSourceIndicator): Int {
        val reference = columns[guard.column]
        if (Term.isBool(reference)) return Lit.make(Lit.variable(Term.lit(reference)), guard.whenOne)
        return nonBinaryGuardLits.getOrPut(guard.column to guard.whenOne) {
            val intId = Term.intVar(reference)
            val trigger = if (guard.whenOne) 1L else 0L
            when (val kind = nonBinaryGuards.getValue(guard.column to guard.whenOne)) {
                GuardChannelKind.UPPER_ONLY, GuardChannelKind.LOWER_ONLY -> {
                    val lit = Lit.make(nextChannelBoolean++, true)
                    val op = if (kind == GuardChannelKind.UPPER_ONLY) LinearOp.LE else LinearOp.GE
                    factors += Linear.reified(lit, longArrayOf(1L), intArrayOf(intId), op, trigger)
                    lit
                }
                GuardChannelKind.BOTH -> {
                    val bLo = nextChannelBoolean++
                    val bHi = nextChannelBoolean++
                    val b = nextChannelBoolean++
                    val litLo = Lit.make(bLo, true)
                    val litHi = Lit.make(bHi, true)
                    val lit = Lit.make(b, true)
                    factors += Linear.reified(litLo, longArrayOf(1L), intArrayOf(intId), LinearOp.LE, trigger - 1L)
                    factors += Linear.reified(litHi, longArrayOf(1L), intArrayOf(intId), LinearOp.GE, trigger + 1L)
                    factors += Clause(intArrayOf(Lit.make(bLo, false), Lit.make(b, false)))
                    factors += Clause(intArrayOf(Lit.make(bHi, false), Lit.make(b, false)))
                    factors += Clause(intArrayOf(litLo, litHi, lit))
                    lit
                }
            }
        }
    }
    val sourceRowMap = MutableIntIntMap()
    val sourceRowScaleMap = MutableIntObjectMap<BigInt>()
    for ((rowId, original) in source.rowValues.withIndex()) {
        if (stop.stoppedAfter(original.termCount.toLong() + 1L)) return null
        val doubleCols = original.doubleColumns
        val doubleCoeffs = original.doubleCoeffs
        val useDoubleRow = floating && doubleCols != null && doubleCoeffs != null && doubleCols.isNotEmpty()
        fun emitSourceFactor(factor: Factor, denominatorScale: BigInt = BIG_ONE) {
            val factorIndex = factors.size
            factors += factor
            if (rowId < sourceRowCount) {
                sourceRowMap.put(factorIndex, rowId)
                if (denominatorScale != BIG_ONE) sourceRowScaleMap.put(factorIndex, denominatorScale)
            }
        }
        val exactRow = original.indicator != null || !floating || (!useDoubleRow && original.termValues.isEmpty())
        fun emitExact(build: (IntArray, List<BigFraction>, Linear.Reification, Int) -> NormalizedExactRow) {
            val terms = original.termValues
            val guard = original.indicator
            val normalized = build(
                IntArray(terms.size) { columns[terms[it].column] },
                terms.map { it.coefficient.fraction() },
                if (guard == null) Linear.Reification.NONE else Linear.Reification.IMPLIED,
                if (guard == null) Lit.NONE else guardLiteral(guard),
            )
            emitSourceFactor(Linear.fromNormalized(normalized), normalized.denominatorScale)
        }
        fun emitReal(build: (IntArray, DoubleArray) -> Linear) {
            val terms = if (useDoubleRow) emptyList<LinearSourceTerm>() else original.termValues
            val cols = if (useDoubleRow) checkNotNull(doubleCols) else IntArray(terms.size) { terms[it].column }
            val coeffs = if (useDoubleRow) checkNotNull(doubleCoeffs).copyOf()
            else DoubleArray(terms.size) { projected(terms[it].coefficient) }
            emitSourceFactor(build(IntArray(cols.size) { Term.realVar(columns[cols[it]]) }, coeffs))
        }
        fun add(bound: SemanticRational, relation: LinearOp) = if (exactRow) {
            emitExact { refs, coefficients, reification, activatorLit ->
                buildExactLinear(
                    refs, coefficients, relation, bound.fraction(), strict = false,
                    reification = reification, activatorLit = activatorLit,
                )
            }
        } else {
            emitReal { variables, coefficients -> realRow(variables, coefficients, relation, projected(bound)) }
        }
        if (original.lower != null && original.lower == original.upper) {
            add(original.lower, LinearOp.EQ)
        } else if (original.lower != null && original.upper != null) {
            val lo = original.lower
            val hi = original.upper
            if (exactRow) {
                emitExact { refs, coefficients, reification, activatorLit ->
                    buildExactIntervalRow(
                        refs, coefficients, lo.fraction(), hi.fraction(),
                        lowerStrict = false, upperStrict = false, sourceDivisors = null,
                        reification = reification, activatorLit = activatorLit, excluded = false,
                    )
                }
            } else {
                emitReal { variables, coefficients ->
                    Linear.realInterval(
                        emptyIntArray(), emptyDoubleArray(), variables, coefficients, projected(lo), projected(hi),
                    )
                }
            }
        } else {
            original.lower?.let { add(it, LinearOp.GE) }
            original.upper?.let { add(it, LinearOp.LE) }
        }
    }
    for ((index, extension) in extensions.withIndex()) {
        if (!extension.lower(source, columns, absoluteSigns[index], factors, { nextExtensionReal++ },
                { nextExtensionBoolean++ }, toleranceAt(index), stop)
        ) return null
        if (source.semantics.relaxesFeasibility && index < source.extensions.size) exact = false
    }
    check(nextChannelBoolean == extensionBoolStart && nextExtensionReal == reals && nextExtensionBoolean == booleans)
    val constraintsExact = exact
    val constraintFactorCount = factors.size
    var objectiveScale = BigFraction.ONE
    val objective = source.objective?.let { original ->
        val objCols = original.doubleColumns
        val objCoeffs = original.doubleCoeffs
        if (floating && objCols != null && objCoeffs != null && objCols.isNotEmpty()) {
            if (stop.stoppedAfter(objCols.size.toLong())) return null
            val auxiliary = reals++
            val realVars = IntArray(objCols.size + 1) { index ->
                if (index == objCols.size) auxiliary else Term.realVar(columns[objCols[index]])
            }
            val realCoeffs = DoubleArray(objCoeffs.size + 1) { index ->
                if (index == objCoeffs.size) -1.0 else objCoeffs[index]
            }
            val rhs = if (original.constant.isExactDouble) {
                -original.constant.exactDoubleOrNaN
            } else {
                projected(original.constant.fraction().negated())
            }
            factors += realRow(realVars, realCoeffs, LinearOp.EQ, rhs)
            LinearObjectiveSpec(realCoefficients = DoubleArray(reals) { if (it == auxiliary) 1.0 else 0.0 })
        } else {
            val integral = MutableList(integers) { BigFraction.ZERO }
            val boolIntegral = MutableList(booleans) { BigFraction.ZERO }
            var onlyDiscrete = true
            for (term in original.termValues) {
                if (stop.stoppedAfter()) return null
                val reference = columns[term.column]
                when {
                    Term.isReal(reference) -> onlyDiscrete = false
                    Term.isBool(reference) ->
                        boolIntegral[Lit.variable(Term.lit(reference))] += term.coefficient.fraction()
                    else -> integral[Term.intVar(reference)] += term.coefficient.fraction()
                }
            }
            var multiplier = BIG_ONE
            if (onlyDiscrete) {
                for (value in integral + boolIntegral + original.constant.fraction()) {
                    if (stop.stoppedAfter()) return null
                    multiplier = multiplier.lcm(value.den)
                    if (!multiplier.fitsLong()) break
                }
            }
            val scale = BigFraction.ofInteger(multiplier)
            val scaledInts = if (onlyDiscrete && multiplier.fitsLong()) integral.map { it * scale } else null
            val scaledBools = if (onlyDiscrete && multiplier.fitsLong()) boolIntegral.map { it * scale } else null
            val constant = original.constant.fraction() * scale
            if (scaledInts != null && scaledBools != null && constant.fitsObjectiveLong() &&
                scaledInts.all { it.fitsObjectiveLong() } && scaledBools.all { it.fitsObjectiveLong() }
            ) {
                objectiveScale = scale
                val boolWeights = LongArray(booleans) { checkNotNull(scaledBools[it].toLongExactOrNull()) }
                LinearObjectiveSpec(
                    boolWeights = if (boolWeights.any { it != 0L }) boolWeights else emptyLongArray(),
                    intCoefficients = LongArray(integers) { checkNotNull(scaledInts[it].toLongExactOrNull()) },
                    constant = checkNotNull(constant.toLongExactOrNull()),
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
                    realRow(
                        IntArray(refs.size) { Term.realVar(refs[it]) },
                        DoubleArray(coefficients.size) { projected(coefficients[it]) },
                        LinearOp.EQ,
                        projected(original.constant.fraction().negated()),
                    )
                } else {
                    Linear.exact(refs, coefficients, LinearOp.EQ, original.constant.fraction().negated())
                }
                LinearObjectiveSpec(realCoefficients = DoubleArray(reals) { if (it == auxiliary) 1.0 else 0.0 })
            }
        }
    }
    if (stop()) return null
    val modelLower = DoubleArray(reals) { if (it < realLower.size) realLower[it] else Double.NEGATIVE_INFINITY }
    val modelUpper = DoubleArray(reals) { if (it < realUpper.size) realUpper[it] else Double.POSITIVE_INFINITY }
    for ((index, bound) in projectedRealBounds) {
        if (stop.stoppedAfter()) return null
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
    val sourceRowByFactor = IntArray(constraintFactorCount) { sourceRowMap.getOrDefault(it, -1) }
    val sourceRowScaleByFactor = if (sourceRowScaleMap.isEmpty()) {
        emptyArray()
    } else {
        Array(constraintFactorCount) { sourceRowScaleMap[it] ?: BIG_ONE }
    }
    return LinearSourceView(
        source, model, objective, columns, sourceIntegers, sourceReals, exact, constraintsExact, objectiveScale,
        constraintFactorCount, sourceRowByFactor = sourceRowByFactor, sourceRowScaleByFactor = sourceRowScaleByFactor,
    ).takeUnless { stop() }
}

private enum class GuardChannelKind { UPPER_ONLY, LOWER_ONLY, BOTH }

private fun BigFraction.fitsObjectiveLong(): Boolean {
    val value = toLongExactOrNull() ?: return false
    return value != Long.MIN_VALUE
}

private fun LinearSourceProblem.canProjectToDouble(stop: ExecutionControl): Boolean {
    fun supported(value: SemanticRational?): Boolean {
        if (stop.stoppedAfter()) return false
        if (value == null || value.isExactDouble) return true
        val fraction = value.fraction()
        val projected = fraction.toDouble()
        return projected.isFinite() && (fraction.isZero || projected != 0.0)
    }
    for (variable in variableValues) {
        if (!supported(variable.lower) || !supported(variable.upper)) return false
    }
    for (row in rowValues) {
        if (!supported(row.lower) || !supported(row.upper)) return false
        val cols = row.doubleColumns
        if (cols != null) {
            if (cols.isNotEmpty() && stop.stoppedAfter(cols.size.toLong())) return false
        } else {
            for (term in row.termValues) {
                if (!supported(term.coefficient)) return false
            }
        }
    }
    val obj = objective ?: return true
    if (!supported(obj.constant)) return false
    val objCols = obj.doubleColumns
    if (objCols != null) {
        if (objCols.isNotEmpty() && stop.stoppedAfter(objCols.size.toLong())) return false
        return true
    }
    return obj.termValues.all { supported(it.coefficient) }
}
