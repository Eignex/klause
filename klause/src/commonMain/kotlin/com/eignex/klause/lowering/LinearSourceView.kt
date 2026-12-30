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
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.Term
import com.eignex.klause.util.EXPONENT_BIAS
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.SIGNIFICAND_BITS
import com.eignex.klause.util.SIGNIFICAND_MASK
import com.eignex.klause.util.powerOfTwo
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.lcm
import com.eignex.util.numbers.shl
import kotlin.math.abs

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
    val fixedConstantAuxIndex: Int = -1,
    val fixedConstantAuxValue: Double = 0.0,
) {
    fun sourceRowIndex(factorIndex: Int): Int =
        if (factorIndex in sourceRowByFactor.indices) sourceRowByFactor[factorIndex] else -1

    fun sourceRowScale(factorIndex: Int): BigInt =
        if (factorIndex in sourceRowScaleByFactor.indices) sourceRowScaleByFactor[factorIndex] else BIG_ONE

    // Working reals come first in [direction], then the integers; a Boolean column never moves.
    fun sourceDirection(direction: List<BigFraction>, reals: Int): List<BigFraction> =
        columns.map { reference ->
            when {
                Term.isBool(reference) -> BigFraction.ZERO
                Term.isReal(reference) -> direction[Term.realVar(reference)]
                else -> direction[reals + Term.intVar(reference)]
            }
        }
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
        if (original.lower == null && original.upper == null) continue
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
        if (original.lower == null && original.upper == null) continue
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
    val loweredObjective = source.objective?.let { original ->
        lowerLinearObjective(
            original, columns, booleans, integers, reals, floating, numerical, directRealBounds,
            factors, constraintFactorCount, ::projected, stop,
        ) ?: return null
    }
    val objective = loweredObjective?.spec
    val objectiveScale = loweredObjective?.scale ?: BigFraction.ONE
    if (loweredObjective != null) reals = loweredObjective.nextReals
    if (stop()) return null
    val modelLower = DoubleArray(reals) { if (it < realLower.size) realLower[it] else Double.NEGATIVE_INFINITY }
    val modelUpper = DoubleArray(reals) { if (it < realUpper.size) realUpper[it] else Double.POSITIVE_INFINITY }
    if (loweredObjective != null && loweredObjective.fixedConstantAuxIndex >= 0) {
        modelLower[loweredObjective.fixedConstantAuxIndex] = loweredObjective.fixedConstantAuxValue
        modelUpper[loweredObjective.fixedConstantAuxIndex] = loweredObjective.fixedConstantAuxValue
    }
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
        fixedConstantAuxIndex = loweredObjective?.fixedConstantAuxIndex ?: -1,
        fixedConstantAuxValue = loweredObjective?.fixedConstantAuxValue ?: 0.0,
    ).takeUnless { stop() }
}

private enum class GuardChannelKind { UPPER_ONLY, LOWER_ONLY, BOTH }

private class LoweredLinearObjective(
    val spec: LinearObjectiveSpec,
    val scale: BigFraction,
    val nextReals: Int,
    val fixedConstantAuxIndex: Int = -1,
    val fixedConstantAuxValue: Double = 0.0,
)

private fun lowerLinearObjective(
    original: LinearSourceObjective,
    columns: IntArray,
    booleans: Int,
    integers: Int,
    reals: Int,
    floating: Boolean,
    numerical: Boolean,
    directRealBounds: Boolean,
    factors: MutableList<Factor>,
    constraintFactorCount: Int,
    projected: (BigFraction) -> Double,
    stop: ExecutionControl,
): LoweredLinearObjective? = if (floating) {
    lowerFloatingObjective(original, columns, reals, projected, stop)
} else {
    lowerExactOrMixedObjective(
        original, columns, booleans, integers, reals, numerical || directRealBounds,
        factors, constraintFactorCount, stop,
    )
}

// Pure continuous numerical LP/MPS: keep separable costs directly on real columns rather than adding an objective
// equality row that would couple independent constraint blocks. A non-integer constant uses a fixed auxiliary column
// with zero constraint rows.
private fun lowerFloatingObjective(
    original: LinearSourceObjective,
    columns: IntArray,
    reals: Int,
    projected: (BigFraction) -> Double,
    stop: ExecutionControl,
): LoweredLinearObjective? {
    val realCoeffs = DoubleArray(reals)
    val objCols = original.doubleColumns
    val objCoeffs = original.doubleCoeffs
    if (objCols != null && objCoeffs != null) {
        if (stop.stoppedAfter(objCols.size.toLong())) return null
        val seen = BooleanArray(reals)
        var duplicates: MutableIntObjectMap<BigFraction>? = null
        for (i in objCols.indices) {
            val c = objCoeffs[i]
            if (c == 0.0) continue
            val r = Term.realVar(columns[objCols[i]])
            if (!seen[r]) {
                seen[r] = true
                realCoeffs[r] = c
            } else {
                val map = duplicates ?: MutableIntObjectMap<BigFraction>().also { duplicates = it }
                val prev = map[r] ?: checkNotNull(BigFraction.ofDouble(realCoeffs[r]))
                map.put(r, prev + checkNotNull(BigFraction.ofDouble(c)))
            }
        }
        duplicates?.forEach { r, sum -> realCoeffs[r] = projected(sum) }
    } else {
        val sums = arrayOfNulls<BigFraction>(reals)
        for (term in original.termValues) {
            if (stop.stoppedAfter()) return null
            val r = Term.realVar(columns[term.column])
            val c = term.coefficient.fraction()
            sums[r] = sums[r]?.let { it + c } ?: c
        }
        for (r in sums.indices) {
            val sum = sums[r] ?: continue
            if (!sum.isZero) realCoeffs[r] = projected(sum)
        }
    }
    val anyReal = realCoeffs.any { it != 0.0 }
    val constFrac = original.constant.fraction()
    val constLong = constFrac.toObjectiveLongOrNull()
    if (constLong != null) {
        val spec = LinearObjectiveSpec(
            realCoefficients = if (anyReal) realCoeffs else emptyDoubleArray(),
            constant = constLong,
        )
        return LoweredLinearObjective(spec, BigFraction.ONE, reals)
    }
    val constDouble = if (original.constant.isExactDouble) {
        original.constant.exactDoubleOrNaN
    } else {
        projected(constFrac)
    }
    val expanded = realCoeffs.copyOf(reals + 1)
    expanded[reals] = 1.0
    return LoweredLinearObjective(
        LinearObjectiveSpec(realCoefficients = expanded),
        BigFraction.ONE,
        nextReals = reals + 1,
        fixedConstantAuxIndex = reals,
        fixedConstantAuxValue = constDouble,
    )
}

private fun lowerExactOrMixedObjective(
    original: LinearSourceObjective,
    columns: IntArray,
    booleans: Int,
    integers: Int,
    initialReals: Int,
    allowDirectRealBounds: Boolean,
    factors: MutableList<Factor>,
    constraintFactorCount: Int,
    stop: ExecutionControl,
): LoweredLinearObjective? {
    val boolRat = MutableList(booleans) { BigFraction.ZERO }
    val intRat = MutableList(integers) { BigFraction.ZERO }
    val realRat = MutableList(initialReals) { BigFraction.ZERO }
    for (term in original.termValues) {
        if (stop.stoppedAfter()) return null
        val reference = columns[term.column]
        val coeff = term.coefficient.fraction()
        if (coeff.isZero) continue
        when {
            Term.isBool(reference) -> boolRat[Lit.variable(Term.lit(reference))] += coeff
            Term.isInt(reference) -> intRat[Term.intVar(reference)] += coeff
            else -> realRat[Term.realVar(reference)] += coeff
        }
    }
    val constRat = original.constant.fraction()
    tryDirectScaledObjective(boolRat, intRat, realRat, constRat, stop)?.let { return it }
    if (stop()) return null
    return emitComponentAuxiliaryObjective(
        boolRat, intRat, realRat, constRat, allowDirectRealBounds, factors, constraintFactorCount, stop,
    )
}

private fun tryDirectScaledObjective(
    boolRat: List<BigFraction>,
    intRat: List<BigFraction>,
    realRat: List<BigFraction>,
    constRat: BigFraction,
    stop: ExecutionControl,
): LoweredLinearObjective? {
    val maxScale = bigIntOf(MAX_DIRECT_OBJECTIVE_SCALE)
    var multiplier = BIG_ONE
    fun absorbDen(value: BigFraction) {
        if (!value.isZero && multiplier <= maxScale) multiplier = multiplier.lcm(value.den)
    }
    for (value in boolRat) {
        if (stop.stoppedAfter()) return null
        absorbDen(value)
    }
    for (value in intRat) {
        if (stop.stoppedAfter()) return null
        absorbDen(value)
    }
    absorbDen(constRat)
    for (value in realRat) {
        if (stop.stoppedAfter()) return null
        if (!value.isZero && !value.projectsExactlyToDouble()) absorbDen(value)
    }
    if (multiplier > maxScale) return null
    val scale = BigFraction.ofInteger(multiplier)
    val scaledDiscrete = multiplier != BIG_ONE
    fun BigFraction.toDirectLongOrNull(): Long? {
        val value = toObjectiveLongOrNull() ?: return null
        return if (scaledDiscrete && value !in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER) null else value
    }
    val constLong = (constRat * scale).toDirectLongOrNull() ?: return null
    val boolWeights = LongArray(boolRat.size)
    var anyBool = false
    for (b in boolRat.indices) {
        if (stop.stoppedAfter()) return null
        if (boolRat[b].isZero) continue
        val l = (boolRat[b] * scale).toDirectLongOrNull() ?: return null
        boolWeights[b] = l
        if (l != 0L) anyBool = true
    }
    val intCoeffs = LongArray(intRat.size)
    for (i in intRat.indices) {
        if (stop.stoppedAfter()) return null
        if (intRat[i].isZero) continue
        intCoeffs[i] = (intRat[i] * scale).toDirectLongOrNull() ?: return null
    }
    val realCoeffs = DoubleArray(realRat.size)
    var anyReal = false
    for (r in realRat.indices) {
        if (stop.stoppedAfter()) return null
        if (realRat[r].isZero) continue
        val scaled = realRat[r] * scale
        val d = scaled.toDouble()
        if (!d.isFinite() || BigFraction.ofDouble(d) != scaled) return null
        realCoeffs[r] = d
        if (d != 0.0) anyReal = true
    }
    val spec = LinearObjectiveSpec(
        boolWeights = if (anyBool) boolWeights else emptyLongArray(),
        intCoefficients = intCoeffs,
        constant = constLong,
        realCoefficients = if (anyReal) realCoeffs else emptyDoubleArray(),
    )
    return LoweredLinearObjective(spec, scale, realRat.size)
}

// Keep independent constraint blocks decoupled without emitting one auxiliary column/row per variable:
// direct terms stay on `LinearObjectiveSpec` at scale 1, and unrepresentable terms sharing a constraint
// component share a single power-of-two scaled auxiliary real column and defining equality row.
private fun emitComponentAuxiliaryObjective(
    boolRat: List<BigFraction>,
    intRat: List<BigFraction>,
    realRat: List<BigFraction>,
    constRat: BigFraction,
    allowDirectRealBounds: Boolean,
    factors: MutableList<Factor>,
    constraintFactorCount: Int,
    stop: ExecutionControl,
): LoweredLinearObjective? {
    var nextReals = realRat.size
    val boolWeights = LongArray(boolRat.size)
    var anyBool = false
    val intCoeffs = LongArray(intRat.size)
    val realCoeffs = ArrayList<Double>(realRat.size)
    repeat(realRat.size) { realCoeffs.add(0.0) }
    val auxRefs = IntArrayList()
    val auxCoeffs = ArrayList<BigFraction>()
    for (b in boolRat.indices) {
        if (stop.stoppedAfter()) return null
        val c = boolRat[b]
        if (c.isZero) continue
        val l = c.toObjectiveLongOrNull()
        if (l != null) {
            boolWeights[b] = l
            anyBool = true
        } else {
            auxRefs.add(Term.ofLit(Lit.make(b, true)))
            auxCoeffs.add(c)
        }
    }
    for (i in intRat.indices) {
        if (stop.stoppedAfter()) return null
        val c = intRat[i]
        if (c.isZero) continue
        val l = c.toObjectiveLongOrNull()
        if (l != null) {
            intCoeffs[i] = l
        } else {
            auxRefs.add(Term.ofIntVar(i))
            auxCoeffs.add(c)
        }
    }
    for (r in realRat.indices) {
        if (stop.stoppedAfter()) return null
        val c = realRat[r]
        if (c.isZero) continue
        if (c.projectsExactlyToDouble()) {
            realCoeffs[r] = c.toDouble()
        } else {
            auxRefs.add(Term.ofRealVar(r))
            auxCoeffs.add(c)
        }
    }
    if (auxRefs.size > 0) {
        nextReals = emitGroupedAuxiliaryTerms(
            auxRefs, auxCoeffs, nextReals, realCoeffs, factors, constraintFactorCount,
            boolRat.size, intRat.size, realRat.size, stop,
        ) ?: return null
    }
    var fixedAuxIndex = -1
    var fixedAuxValue = 0.0
    val constLong = constRat.toObjectiveLongOrNull()
    val constant = if (constLong != null) {
        constLong
    } else {
        val aux = nextReals++
        realCoeffs.add(1.0)
        if (allowDirectRealBounds && constRat.projectsExactlyToDouble()) {
            fixedAuxIndex = aux
            fixedAuxValue = constRat.toDouble()
        } else {
            factors += Linear.exact(
                intArrayOf(Term.ofRealVar(aux)),
                listOf(BigFraction.ONE),
                LinearOp.EQ,
                constRat,
            )
        }
        0L
    }
    val finalReals = DoubleArray(realCoeffs.size) { realCoeffs[it] }
    val spec = LinearObjectiveSpec(
        boolWeights = if (anyBool) boolWeights else emptyLongArray(),
        intCoefficients = intCoeffs,
        constant = constant,
        realCoefficients = if (finalReals.any { it != 0.0 }) finalReals else emptyDoubleArray(),
    )
    return LoweredLinearObjective(spec, BigFraction.ONE, nextReals, fixedAuxIndex, fixedAuxValue)
}

private fun emitGroupedAuxiliaryTerms(
    auxRefs: IntArrayList,
    auxCoeffs: List<BigFraction>,
    initialReals: Int,
    realCoeffs: MutableList<Double>,
    factors: MutableList<Factor>,
    constraintFactorCount: Int,
    booleans: Int,
    integers: Int,
    reals: Int,
    stop: ExecutionControl,
): Int? {
    var nextReals = initialReals
    if (auxRefs.size == 1) {
        val aux = nextReals++
        realCoeffs.add(emitAuxObjectiveRow(aux, auxRefs, auxCoeffs, factors))
        return nextReals
    }
    val components = computeConstraintComponents(
        factors, constraintFactorCount, booleans, integers, reals, stop,
    ) ?: return null
    val grouped = LinkedHashMap<Int, Pair<IntArrayList, ArrayList<BigFraction>>>()
    for (idx in 0 until auxRefs.size) {
        if (stop.stoppedAfter()) return null
        val ref = auxRefs[idx]
        val key = components.keyOf(ref, idx)
        val bucket = grouped.getOrPut(key) { IntArrayList() to ArrayList() }
        bucket.first.add(ref)
        bucket.second.add(auxCoeffs[idx])
    }
    for ((bucketRefs, bucketCoeffs) in grouped.values) {
        if (stop.stoppedAfter()) return null
        val aux = nextReals++
        realCoeffs.add(emitAuxObjectiveRow(aux, bucketRefs, bucketCoeffs, factors))
    }
    return nextReals
}

private class ConstraintComponents(
    private val sets: IntDisjointSet,
    private val boolOwner: IntArray,
    private val intOwner: IntArray,
    private val realOwner: IntArray,
) {
    fun keyOf(ref: Int, fallbackIndex: Int): Int {
        val owner = when {
            Term.isBool(ref) -> boolOwner[Lit.variable(Term.lit(ref))]
            Term.isInt(ref) -> intOwner[Term.intVar(ref)]
            else -> realOwner[Term.realVar(ref)]
        }
        return if (owner >= 0) sets.find(owner) else -(fallbackIndex + 1)
    }
}

private fun computeConstraintComponents(
    factors: List<Factor>,
    constraintFactorCount: Int,
    booleans: Int,
    integers: Int,
    reals: Int,
    stop: ExecutionControl,
): ConstraintComponents? {
    val sets = IntDisjointSet(constraintFactorCount)
    val boolOwner = IntArray(booleans) { -1 }
    val intOwner = IntArray(integers) { -1 }
    val realOwner = IntArray(reals) { -1 }
    fun connect(owners: IntArray, variable: Int, factorIndex: Int) {
        val previous = owners[variable]
        if (previous < 0) {
            owners[variable] = factorIndex
        } else {
            val rf = sets.find(factorIndex)
            val rp = sets.find(previous)
            if (rf != rp) sets.union(rf, rp)
        }
    }
    for (factorIndex in 0 until constraintFactorCount) {
        if (stop.stoppedAfter()) return null
        val factor = factors[factorIndex]
        if (factor is Clause && !factor.tautological) {
            val lits = factor.literals
            for (k in lits.indices) connect(boolOwner, Lit.variable(lits[k]), factorIndex)
        } else {
            for (variable in factor.boolVars) connect(boolOwner, variable, factorIndex)
            for (variable in factor.intVars) connect(intOwner, variable, factorIndex)
            for (variable in factor.variables.reals) connect(realOwner, variable, factorIndex)
        }
    }
    return ConstraintComponents(sets, boolOwner, intOwner, realOwner)
}

// Power-of-two scaling (`2^k >= max |c_i|`) keeps the defining row normalized by `2^k * denom` so `aux`
// enters the LP with exact coefficient `-1.0` and every binary64 `c_i` projects without rounding error.
private fun emitAuxObjectiveRow(
    aux: Int,
    refs: IntArrayList,
    coeffs: List<BigFraction>,
    factors: MutableList<Factor>,
): Double {
    var maxMag = 0.0
    var allFinite = true
    for (c in coeffs) {
        val mag = abs(c.toDouble())
        if (!mag.isFinite()) {
            allFinite = false
            break
        }
        if (mag > maxMag) maxMag = mag
    }
    val exp = if (allFinite && maxMag > 1.0) ceilBinaryLog(maxMag).coerceAtMost(AUX_OBJECTIVE_MAX_SCALE_EXP) else 0
    val auxScale = if (exp == 0) BigFraction.ONE else BigFraction.ofInteger(BIG_ONE shl exp)
    val auxCost = if (exp == 0) 1.0 else powerOfTwo(exp)
    val rowRefs = IntArray(refs.size + 1) { if (it < refs.size) refs[it] else Term.ofRealVar(aux) }
    val rowCoeffs = ArrayList<BigFraction>(coeffs.size + 1).apply {
        addAll(coeffs)
        add(auxScale.negated())
    }
    factors += Linear.exact(rowRefs, rowCoeffs, LinearOp.EQ, BigFraction.ZERO)
    return auxCost
}

private fun ceilBinaryLog(magnitude: Double): Int {
    val bits = magnitude.toRawBits()
    val exp = ((bits ushr SIGNIFICAND_BITS).toInt() and 0x7ff) - EXPONENT_BIAS
    return if ((bits and SIGNIFICAND_MASK) != 0L) exp + 1 else exp
}

private fun BigFraction.toObjectiveLongOrNull(): Long? {
    val value = toLongExactOrNull() ?: return null
    return value.takeIf { it != Long.MIN_VALUE }
}

private fun BigFraction.projectsExactlyToDouble(): Boolean {
    val value = toDouble()
    return value.isFinite() && BigFraction.ofDouble(value) == this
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
