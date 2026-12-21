package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.RealTerms
import com.eignex.klause.factor.coalesceLongTerms
import com.eignex.klause.factor.coalesceWideTerms
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.ir.constsOf
import com.eignex.klause.ir.singleBound
import com.eignex.klause.ir.singleRelation
import com.eignex.klause.ir.singleStrict
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

internal sealed interface LinearStorage {
    val accepted: LinearRowSet<*>
    val isRange: Boolean
    val lowerDivisor: BigInt get() = BIG_ONE
    val upperDivisor: BigInt get() = BIG_ONE
    val hasDistinctDivisors: Boolean get() = lowerDivisor != BIG_ONE || upperDivisor != BIG_ONE
    val primaryConstants: LinearConstants

    class Int64(
        val coefficients: LongConstList,
        override val accepted: LinearRowSet<Long>,
        override val lowerDivisor: BigInt = BIG_ONE,
        override val upperDivisor: BigInt = BIG_ONE,
    ) : LinearStorage {
        override val isRange: Boolean = accepted is LinearRowSet.Interval &&
            accepted.lower != null && accepted.upper != null &&
            (accepted.lower != accepted.upper || accepted.lowerStrict || accepted.upperStrict)

        override val primaryConstants: IntegerConstants = IntegerConstants(
            coefficients,
            when (val a = accepted) {
                is LinearRowSet.Excluded -> a.point
                is LinearRowSet.Interval -> a.upper ?: checkNotNull(a.lower)
            },
        )

        fun constantsFor(bound: Long): IntegerConstants = IntegerConstants(coefficients, bound)

        fun exactCoeff(k: Int): BigInt = bigIntOf(coefficients.at(k))

        fun toBigInterval(): LinearRowSet.Interval<BigInt> {
            val iv = accepted as LinearRowSet.Interval<Long>
            return LinearRowSet.Interval(
                iv.lower?.let(::bigIntOf),
                iv.upper?.let(::bigIntOf),
                iv.lowerStrict,
                iv.upperStrict,
            )
        }
    }

    class Wide(
        val coefficients: WideConsts,
        override val accepted: LinearRowSet<BigInt>,
        override val lowerDivisor: BigInt = BIG_ONE,
        override val upperDivisor: BigInt = BIG_ONE,
    ) : LinearStorage {
        override val isRange: Boolean = accepted is LinearRowSet.Interval &&
            accepted.lower != null && accepted.upper != null &&
            (accepted.lower != accepted.upper || accepted.lowerStrict || accepted.upperStrict)

        override val primaryConstants: WideConstants = WideConstants(
            coefficients,
            when (val a = accepted) {
                is LinearRowSet.Excluded -> a.point
                is LinearRowSet.Interval -> a.upper ?: checkNotNull(a.lower)
            },
        )

        fun constantsFor(bound: BigInt): WideConstants = WideConstants(coefficients, bound)

        fun exactCoeff(k: Int): BigInt = coefficients.at(k)

        val intervalOrNull: LinearRowSet.Interval<BigInt>?
            get() = accepted as? LinearRowSet.Interval<BigInt>
    }

    class Float64(
        val discreteCoefficients: RealConsts,
        val realCoefficients: RealConsts,
        override val accepted: LinearRowSet<Double>,
    ) : LinearStorage {
        override val isRange: Boolean = accepted is LinearRowSet.Interval &&
            accepted.lower != null && accepted.upper != null &&
            (accepted.lower != accepted.upper || accepted.lowerStrict || accepted.upperStrict)

        override val primaryConstants: RealConstants = RealConstants(
            discreteCoefficients,
            realCoefficients,
            when (val a = accepted) {
                is LinearRowSet.Excluded -> a.point
                is LinearRowSet.Interval -> a.upper ?: checkNotNull(a.lower)
            },
            if (isRange) false else accepted.singleStrict,
        )

        fun constantsFor(bound: Double, strict: Boolean): RealConstants =
            RealConstants(discreteCoefficients, realCoefficients, bound, strict)

        val intervalOrNull: LinearRowSet.Interval<Double>?
            get() = accepted as? LinearRowSet.Interval<Double>
    }
}

internal fun normalizeZeroDouble(value: Double): Double = if (value == 0.0) 0.0 else value

internal fun negatedRealConsts(coeffs: RealConsts): RealConsts {
    val negated = coeffs.negated()
    val hasNegZero = (0 until negated.sourceSize).any { negated.sourceAt(it).toRawBits() == NEG_ZERO_BITS }
    if (!hasNegZero) return negated
    val size = negated.size
    val values = DoubleArray(size) { normalizeZeroDouble(negated.at(it)) }
    if (negated.sourceSize == size) return RealConsts(values)
    val sources = DoubleArray(negated.sourceSize) { normalizeZeroDouble(negated.sourceAt(it)) }
    val starts = IntArray(size + 1) { negated.sourceStart(it) }
    return RealConsts(values, sources, starts)
}

internal fun normalizeRealConstsZero(coeffs: RealConsts): RealConsts {
    val hasNegZero = (0 until coeffs.sourceSize).any { coeffs.sourceAt(it).toRawBits() == NEG_ZERO_BITS }
    if (!hasNegZero) return coeffs
    val size = coeffs.size
    val values = DoubleArray(size) { normalizeZeroDouble(coeffs.at(it)) }
    if (coeffs.sourceSize == size) return RealConsts(values)
    val sources = DoubleArray(coeffs.sourceSize) { normalizeZeroDouble(coeffs.sourceAt(it)) }
    val starts = IntArray(size + 1) { coeffs.sourceStart(it) }
    return RealConsts(values, sources, starts)
}

private val NEG_ZERO_BITS = (-0.0).toRawBits()

// Lightweight LinearRow view over a Linear factor's shared column arrays.
internal class LinearFactorRow(
    private val boolLits: IntArray,
    private val intVars: IntArray,
    private val realVars: IntArray,
    override val constants: LinearConstants,
    override val relation: LinearOp,
    override val strict: Boolean,
    override val activator: Int,
) : LinearRow {
    override val size: Int get() = boolLits.size + intVars.size + realVars.size
    override val isIntegerOnly: Boolean get() = boolLits.isEmpty() && realVars.isEmpty()

    override fun ref(k: Int): Int {
        val boolCount = boolLits.size
        if (k < boolCount) return Term.ofLit(boolLits[k])
        val intOffset = k - boolCount
        return if (intOffset < intVars.size) {
            Term.ofIntVar(intVars[intOffset])
        } else {
            Term.ofRealVar(realVars[intOffset - intVars.size])
        }
    }
}

internal fun buildLinearForm(
    boolLits: IntArray,
    intVars: IntArray,
    realVars: IntArray,
    storage: LinearStorage,
    activator: Int,
): LinearForm.Conjunction {
    val rows = when (storage) {
        is LinearStorage.Int64 -> buildIntegralRows(boolLits, intVars, realVars, storage, activator)
        is LinearStorage.Wide -> buildWideRows(boolLits, intVars, realVars, storage, activator)
        is LinearStorage.Float64 -> buildFloatRows(boolLits, intVars, realVars, storage, activator)
    }
    if (!storage.hasDistinctDivisors) return LinearForm.Conjunction(rows)
    val authored = lazy { buildAuthoredToleranceRows(boolLits, intVars, realVars, storage, rows) }
    return LinearForm.Conjunction(rows) { authored.value }
}

private fun buildIntegralRows(
    boolLits: IntArray,
    intVars: IntArray,
    realVars: IntArray,
    storage: LinearStorage.Int64,
    activator: Int,
): List<LinearRow> {
    if (!storage.isRange) {
        return listOf(
            LinearFactorRow(
                boolLits, intVars, realVars, storage.primaryConstants,
                storage.accepted.singleRelation, storage.accepted.singleStrict, activator,
            ),
        )
    }
    val iv = storage.accepted as LinearRowSet.Interval<Long>
    val lower = checkNotNull(iv.lower)
    val upper = checkNotNull(iv.upper)
    return listOf(
        LinearFactorRow(
            boolLits, intVars, realVars, storage.constantsFor(lower), LinearOp.GE, iv.lowerStrict, activator,
        ),
        LinearFactorRow(boolLits, intVars, realVars, storage.primaryConstants, LinearOp.LE, iv.upperStrict, activator),
    )
}

private fun buildWideRows(
    boolLits: IntArray,
    intVars: IntArray,
    realVars: IntArray,
    storage: LinearStorage.Wide,
    activator: Int,
): List<LinearRow> {
    if (!storage.isRange) {
        return listOf(
            LinearFactorRow(
                boolLits, intVars, realVars, storage.primaryConstants,
                storage.accepted.singleRelation, storage.accepted.singleStrict, activator,
            ),
        )
    }
    val iv = storage.accepted as LinearRowSet.Interval<BigInt>
    val lower = checkNotNull(iv.lower)
    val upper = checkNotNull(iv.upper)
    return listOf(
        LinearFactorRow(
            boolLits, intVars, realVars, storage.constantsFor(lower), LinearOp.GE, iv.lowerStrict, activator,
        ),
        LinearFactorRow(boolLits, intVars, realVars, storage.primaryConstants, LinearOp.LE, iv.upperStrict, activator),
    )
}

private fun buildFloatRows(
    boolLits: IntArray,
    intVars: IntArray,
    realVars: IntArray,
    storage: LinearStorage.Float64,
    activator: Int,
): List<LinearRow> {
    if (!storage.isRange) {
        return listOf(
            LinearFactorRow(
                boolLits, intVars, realVars, storage.primaryConstants,
                storage.accepted.singleRelation, storage.accepted.singleStrict, activator,
            ),
        )
    }
    val iv = storage.accepted as LinearRowSet.Interval<Double>
    val lower = checkNotNull(iv.lower)
    val upper = checkNotNull(iv.upper)
    return listOf(
        LinearFactorRow(
            boolLits, intVars, realVars, storage.constantsFor(lower, iv.lowerStrict),
            LinearOp.GE, iv.lowerStrict, activator,
        ),
        LinearFactorRow(
            boolLits, intVars, realVars, storage.constantsFor(upper, iv.upperStrict),
            LinearOp.LE, iv.upperStrict, activator,
        ),
    )
}

private fun buildAuthoredToleranceRows(
    boolLits: IntArray,
    intVars: IntArray,
    realVars: IntArray,
    storage: LinearStorage,
    rows: List<LinearRow>,
): List<LinearRow> {
    val totalTerms = boolLits.size + intVars.size + realVars.size

    // Different authored row sides may have different divisors; each keeps its source scale.
    fun rescaled(row: LinearRow, divisor: BigInt): LinearRow {
        if (divisor == BIG_ONE) return row
        val src = row.constants as IntegralConstants
        val scaledBound = src.exactBound / divisor
        val scaledCoeffs = Array(totalTerms) { src.exactCoeff(it) / divisor }
        val constants: IntegralConstants = if (scaledBound.fitsLong() && scaledCoeffs.all { it.fitsLong() }) {
            IntegerConstants(
                constsOf(LongArray(totalTerms) { scaledCoeffs[it].toLongExact() }),
                scaledBound.toLongExact(),
            )
        } else {
            WideConstants(WideConsts(scaledCoeffs), scaledBound)
        }
        return LinearFactorRow(boolLits, intVars, realVars, constants, row.relation, row.strict, row.activator)
    }
    return rows.map { row ->
        val divisor = if (row.relation == LinearOp.LE) storage.upperDivisor else storage.lowerDivisor
        rescaled(row, divisor)
    }
}

internal class NormalizedExactRow(
    val boolLits: IntArray,
    val intVars: IntArray,
    val realVars: IntArray,
    val storage: LinearStorage,
    val reification: Linear.Reification,
    val activatorLit: Int,
)

internal fun buildExactLinear(
    refs: IntArray,
    coefficients: List<BigFraction>,
    op: LinearOp,
    rhs: BigFraction,
    strict: Boolean,
    reification: Linear.Reification,
    activatorLit: Int,
): NormalizedExactRow {
    require(!strict || op == LinearOp.LE || op == LinearOp.GE) { "strict row must be an inequality" }
    validateActivation(reification, activatorLit)
    val flipEquivalent = reification == Linear.Reification.EQUIVALENT && !Lit.isPositive(activatorLit)
    val effActivator = if (flipEquivalent) Lit.make(Lit.variable(activatorLit), true) else activatorLit
    val effOp = if (flipEquivalent) complementOp(op) else op
    val effStrict = if (flipEquivalent && (op == LinearOp.LE || op == LinearOp.GE)) !strict else strict
    return when (effOp) {
        LinearOp.LE -> buildExactIntervalRow(
            refs, coefficients, lower = null, upper = rhs,
            lowerStrict = false, upperStrict = effStrict, sourceDivisors = null,
            reification = reification, activatorLit = effActivator, excluded = false,
        )
        LinearOp.GE -> buildExactIntervalRow(
            refs, coefficients, lower = rhs, upper = null,
            lowerStrict = effStrict, upperStrict = false, sourceDivisors = null,
            reification = reification, activatorLit = effActivator, excluded = false,
        )
        LinearOp.EQ -> buildExactIntervalRow(
            refs, coefficients, lower = rhs, upper = rhs,
            lowerStrict = false, upperStrict = false, sourceDivisors = null,
            reification = reification, activatorLit = effActivator, excluded = false,
        )
        LinearOp.NE -> buildExactIntervalRow(
            refs, coefficients, lower = rhs, upper = null,
            lowerStrict = false, upperStrict = false, sourceDivisors = null,
            reification = reification, activatorLit = effActivator, excluded = true,
        )
    }
}

internal fun buildExactIntervalRow(
    refs: IntArray,
    coefficients: List<BigFraction>,
    lower: BigFraction?,
    upper: BigFraction?,
    lowerStrict: Boolean,
    upperStrict: Boolean,
    sourceDivisors: Pair<BigInt, BigInt>?,
    reification: Linear.Reification,
    activatorLit: Int,
    excluded: Boolean = false,
): NormalizedExactRow {
    require(refs.size == coefficients.size) { "terms and coefficients size mismatch" }
    require(excluded || lower != null || upper != null) { "a linear interval must have a finite side" }
    require(!excluded || (lower != null && upper == null && !lowerStrict && !upperStrict))
    validateActivation(reification, activatorLit)

    val norm = normalizeExactTerms(refs, coefficients)
    val shift = norm.boolShift
    val shiftedLower = lower?.let { it - shift }
    val shiftedUpper = if (excluded) null else upper?.let { it - shift }

    val lowerScale = shiftedLower?.let { lcmBig(norm.denominator, it.den) } ?: BIG_ONE
    val upperScale = shiftedUpper?.let { lcmBig(norm.denominator, it.den) } ?: BIG_ONE
    val scale = lcmBig(lowerScale, upperScale)
    val scaleFrac = BigFraction.of(scale, BIG_ONE)

    val scaledCoeffs = Array(norm.coefficients.size) { (norm.coefficients[it] * scaleFrac).num }
    var low = shiftedLower?.let { (it * scaleFrac).num }
    var high = shiftedUpper?.let { (it * scaleFrac).num }
    var loStrict = lowerStrict
    var hiStrict = upperStrict
    var lowDivisor = sourceDivisors?.first ?: if (low == null) BIG_ONE else scale / lowerScale
    var highDivisor = sourceDivisors?.second ?: if (high == null) BIG_ONE else scale / upperScale

    if (sourceDivisors != null) {
        require(
            validSourceDivisor(low, scaledCoeffs, lowDivisor) &&
                validSourceDivisor(high, scaledCoeffs, highDivisor),
        ) {
            "source side scale must divide the interval coefficients and its bound"
        }
        require(low != high || lowDivisor == highDivisor) {
            "an equality must use the same scale on both sides"
        }
    }

    val hasReal = norm.realVars.isNotEmpty()
    if (!excluded && !hasReal) {
        if (low != null && loStrict) {
            low += BIG_ONE
            loStrict = false
        }
        if (high != null && hiStrict) {
            high -= BIG_ONE
            hiStrict = false
        }
    }

    // Uniform one-sided GE -> LE canonicalization across all reification modes.
    val finalCoeffs: Array<BigInt>
    if (!excluded && low != null && high == null) {
        finalCoeffs = Array(scaledCoeffs.size) { -scaledCoeffs[it] }
        high = -low
        low = null
        hiStrict = loStrict
        loStrict = false
        highDivisor = lowDivisor
        lowDivisor = BIG_ONE
    } else {
        finalCoeffs = scaledCoeffs
    }

    val isRange = !excluded && low != null && high != null && (low != high || loStrict || hiStrict)
    require(reification != Linear.Reification.EQUIVALENT || !isRange) {
        "equivalent reification requires a single comparison"
    }
    require(reification != Linear.Reification.EQUIVALENT || Lit.isPositive(activatorLit)) {
        "equivalent reification activator must be normalized to positive polarity"
    }

    val fitsLong = (low == null || low.fitsLong()) &&
        (high == null || high.fitsLong()) &&
        finalCoeffs.all { it.fitsLong() }
    val storage: LinearStorage = if (fitsLong) {
        val longCoeffs = constsOf(LongArray(finalCoeffs.size) { finalCoeffs[it].toLongExact() })
        val accepted: LinearRowSet<Long> = if (excluded) {
            LinearRowSet.Excluded(checkNotNull(low).toLongExact())
        } else {
            LinearRowSet.Interval(low?.toLongExact(), high?.toLongExact(), loStrict, hiStrict)
        }
        LinearStorage.Int64(longCoeffs, accepted, lowDivisor, highDivisor)
    } else {
        val wideCoeffs = WideConsts(finalCoeffs)
        val accepted: LinearRowSet<BigInt> = if (excluded) {
            LinearRowSet.Excluded(checkNotNull(low))
        } else {
            LinearRowSet.Interval(low, high, loStrict, hiStrict)
        }
        LinearStorage.Wide(wideCoeffs, accepted, lowDivisor, highDivisor)
    }

    return NormalizedExactRow(norm.boolLits, norm.intVars, norm.realVars, storage, reification, activatorLit)
}

internal fun coalescedIntegralRow(
    vars: IntArray,
    coeffs: LongArray,
    op: LinearOp,
    bound: Long,
    reification: Linear.Reification,
    activatorLit: Int,
    remapping: Boolean = false,
): NormalizedExactRow {
    if (!remapping && reification == Linear.Reification.NONE) {
        require(vars.isNotEmpty()) { "linear sum must have at least one term" }
    }
    val terms = coalesceLongTerms(vars, coeffs)
    if (terms != null) {
        if (!remapping) return buildIntegralLongRow(terms.vars, terms.coeffs, op, bound, reification, activatorLit)
        val (columns, weights) = dropZeroLongTerms(terms.vars, terms.coeffs)
        return buildIntegralLongRow(columns, weights, op, bound, reification, activatorLit)
    }
    val wide = coalesceWideTerms(vars, Array(coeffs.size) { bigIntOf(coeffs[it]) })
    val (columns, weights) = if (remapping) dropZeroWideTerms(wide.vars, wide.coeffs) else wide.vars to wide.coeffs
    return buildIntegralWideRow(columns, weights, op, bigIntOf(bound), reification, activatorLit)
}

private fun buildIntegralLongRow(
    vars: IntArray,
    coeffs: LongArray,
    op: LinearOp,
    bound: Long,
    reification: Linear.Reification,
    activatorLit: Int,
): NormalizedExactRow {
    validateActivation(reification, activatorLit)
    val flipEquivalent = reification == Linear.Reification.EQUIVALENT && !Lit.isPositive(activatorLit)
    val effActivator = if (flipEquivalent) Lit.make(Lit.variable(activatorLit), true) else activatorLit
    val effOp = if (flipEquivalent) complementOp(op) else op

    // Strict integer complement shifts bound by +/- 1.
    var shiftedBound: Long? = bound
    var wideBound: BigInt? = null
    if (flipEquivalent) {
        when (op) {
            LinearOp.LE -> {
                val next = addExactOrNull(bound, 1L)
                if (next != null) shiftedBound = next else wideBound = bigIntOf(bound) + BIG_ONE
            }
            LinearOp.GE -> {
                val next = subExactOrNull(bound, 1L)
                if (next != null) shiftedBound = next else wideBound = bigIntOf(bound) - BIG_ONE
            }
            LinearOp.EQ, LinearOp.NE -> Unit
        }
    }

    val negate = effOp == LinearOp.GE
    val finalOp = if (negate) LinearOp.LE else effOp
    val overflow = wideBound != null ||
        (negate && (shiftedBound == Long.MIN_VALUE || coeffs.any { it == Long.MIN_VALUE }))

    val storage: LinearStorage = if (overflow) {
        val wb = wideBound ?: bigIntOf(checkNotNull(shiftedBound))
        val negWb = if (negate) -wb else wb
        val wideCoeffs = WideConsts(Array(coeffs.size) { if (negate) -bigIntOf(coeffs[it]) else bigIntOf(coeffs[it]) })
        LinearStorage.Wide(wideCoeffs, LinearRowSet.comparison(finalOp, negWb, strict = false))
    } else {
        val b = checkNotNull(shiftedBound)
        val cList = constsOf(coeffs)
        val finalCoeffs = if (negate) cList.negated() else cList
        val finalBound = if (negate) -b else b
        LinearStorage.Int64(finalCoeffs, LinearRowSet.comparison(finalOp, finalBound, strict = false))
    }
    return NormalizedExactRow(emptyIntArray(), vars, emptyIntArray(), storage, reification, effActivator)
}

internal fun buildIntegralWideRow(
    vars: IntArray,
    coeffs: Array<BigInt>,
    op: LinearOp,
    bound: BigInt,
    reification: Linear.Reification,
    activatorLit: Int,
): NormalizedExactRow {
    validateActivation(reification, activatorLit)
    val flipEquivalent = reification == Linear.Reification.EQUIVALENT && !Lit.isPositive(activatorLit)
    val effActivator = if (flipEquivalent) Lit.make(Lit.variable(activatorLit), true) else activatorLit
    val effOp = if (flipEquivalent) complementOp(op) else op
    val shiftedBound = if (!flipEquivalent) bound else when (op) {
        LinearOp.LE -> bound + BIG_ONE
        LinearOp.GE -> bound - BIG_ONE
        LinearOp.EQ, LinearOp.NE -> bound
    }
    val negate = effOp == LinearOp.GE
    val finalOp = if (negate) LinearOp.LE else effOp
    val wide = WideConsts(coeffs)
    val finalCoeffs = if (negate) wide.negated() else wide
    val finalBound = if (negate) -shiftedBound else shiftedBound
    val storage = LinearStorage.Wide(finalCoeffs, LinearRowSet.comparison(finalOp, finalBound, strict = false))
    return NormalizedExactRow(emptyIntArray(), vars, emptyIntArray(), storage, reification, effActivator)
}

internal fun buildFloat64Row(
    boolTerms: RealTerms,
    intTerms: RealTerms,
    realTerms: RealTerms,
    lower: Double?,
    upper: Double?,
    lowerStrict: Boolean,
    upperStrict: Boolean,
    excluded: Boolean,
    reification: Linear.Reification,
    activatorLit: Int,
): NormalizedExactRow {
    require(excluded || lower != null || upper != null) { "a linear interval must have a finite side" }
    require(lower?.isFinite() != false && upper?.isFinite() != false) { "real linear bound must be finite" }
    require(
        (0 until boolTerms.coeffs.sourceSize).all { boolTerms.coeffs.sourceAt(it).isFinite() } &&
            (0 until intTerms.coeffs.sourceSize).all { intTerms.coeffs.sourceAt(it).isFinite() } &&
            (0 until realTerms.coeffs.sourceSize).all { realTerms.coeffs.sourceAt(it).isFinite() },
    ) { "real linear coefficients must be finite" }
    validateActivation(reification, activatorLit)

    val discreteCoeffs = normalizeRealConstsZero(concatRealConsts(boolTerms.coeffs, intTerms.coeffs))
    val realCoeffs = normalizeRealConstsZero(realTerms.coeffs)

    var lo = lower?.let(::normalizeZeroDouble)
    var hi = if (excluded) null else upper?.let(::normalizeZeroDouble)
    var loStrict = if (excluded) false else lowerStrict
    var hiStrict = if (excluded) false else upperStrict
    var isExcluded = excluded
    var effActivator = activatorLit

    val flipEquivalent = reification == Linear.Reification.EQUIVALENT && !Lit.isPositive(activatorLit)
    if (flipEquivalent) {
        effActivator = Lit.make(Lit.variable(activatorLit), true)
        when {
            isExcluded -> {
                isExcluded = false
                hi = lo
            }
            lo != null && hi != null && lo == hi && !loStrict && !hiStrict -> {
                isExcluded = true
                hi = null
            }
            lo == null && hi != null -> {
                lo = hi
                hi = null
                loStrict = !hiStrict
                hiStrict = false
            }
            lo != null && hi == null -> {
                hi = lo
                lo = null
                hiStrict = !loStrict
                loStrict = false
            }
            else -> throw IllegalArgumentException("equivalent reification requires a single comparison")
        }
    }

    val negate = !isExcluded && lo != null && hi == null
    val finalDiscrete = if (negate) negatedRealConsts(discreteCoeffs) else discreteCoeffs
    val finalReal = if (negate) negatedRealConsts(realCoeffs) else realCoeffs
    if (negate) {
        hi = normalizeZeroDouble(-checkNotNull(lo))
        lo = null
        hiStrict = loStrict
        loStrict = false
    }

    val accepted: LinearRowSet<Double> = if (isExcluded) {
        LinearRowSet.Excluded(checkNotNull(lo))
    } else {
        LinearRowSet.Interval(lo, hi, loStrict, hiStrict)
    }
    val storage = LinearStorage.Float64(finalDiscrete, finalReal, accepted)
    require(reification != Linear.Reification.EQUIVALENT || !storage.isRange) {
        "equivalent reification requires a single comparison"
    }
    return NormalizedExactRow(boolTerms.vars, intTerms.vars, realTerms.vars, storage, reification, effActivator)
}

internal fun concatRealConsts(first: RealConsts, second: RealConsts): RealConsts {
    if (first.size == 0) return second
    if (second.size == 0) return first
    val totalSize = first.size + second.size
    val values = DoubleArray(totalSize) { k -> if (k < first.size) first.at(k) else second.at(k - first.size) }
    val totalSource = first.sourceSize + second.sourceSize
    if (totalSource == totalSize) return RealConsts(values)
    val sources = DoubleArray(totalSource) { k ->
        if (k < first.sourceSize) first.sourceAt(k) else second.sourceAt(k - first.sourceSize)
    }
    val starts = IntArray(totalSize + 1)
    for (k in 0..first.size) starts[k] = first.sourceStart(k)
    val base = first.sourceSize
    for (k in 1..second.size) starts[first.size + k] = base + second.sourceStart(k)
    return RealConsts(values, sources, starts)
}

internal fun splitRealConsts(combined: RealConsts, firstCount: Int): Pair<RealConsts, RealConsts> {
    if (firstCount == 0) return RealConsts(emptyDoubleArray()) to combined
    val secondCount = combined.size - firstCount
    if (secondCount == 0) return combined to RealConsts(emptyDoubleArray())
    val firstVals = DoubleArray(firstCount) { combined.at(it) }
    val secondVals = DoubleArray(secondCount) { combined.at(firstCount + it) }
    if (combined.sourceSize == combined.size) return RealConsts(firstVals) to RealConsts(secondVals)
    val splitPos = combined.sourceStart(firstCount)
    val firstSrc = DoubleArray(splitPos) { combined.sourceAt(it) }
    val firstStarts = IntArray(firstCount + 1) { combined.sourceStart(it) }
    val secondSrcLen = combined.sourceSize - splitPos
    val secondSrc = DoubleArray(secondSrcLen) { combined.sourceAt(splitPos + it) }
    val secondStarts = IntArray(secondCount + 1) { combined.sourceStart(firstCount + it) - splitPos }
    return RealConsts(firstVals, firstSrc, firstStarts) to RealConsts(secondVals, secondSrc, secondStarts)
}

private class NormalizedTerms(
    val boolLits: IntArray,
    val intVars: IntArray,
    val realVars: IntArray,
    val coefficients: List<BigFraction>,
    val boolShift: BigFraction,
    val denominator: BigInt,
)

private fun termCanonicalRank(ref: Int): Int = when {
    Term.isBool(ref) -> Lit.variable(Term.lit(ref))
    Term.isInt(ref) -> (1 shl 29) or Term.intVar(ref)
    else -> (2 shl 29) or Term.realVar(ref)
}

private fun normalizeExactTerms(refs: IntArray, coefficients: List<BigFraction>): NormalizedTerms {
    val n = refs.size
    var shift = BigFraction.ZERO
    val canonical = IntArray(n)
    val rawCoeffs = ArrayList<BigFraction>(n)
    for (k in 0 until n) {
        val ref = refs[k]
        require(ref >= 0 && (Term.isBool(ref) || Term.isInt(ref) || Term.isReal(ref))) { "invalid term ref" }
        val c = coefficients[k]
        if (Term.isBool(ref) && !Lit.isPositive(Term.lit(ref))) {
            canonical[k] = Term.ofLit(Lit.make(Lit.variable(Term.lit(ref)), true))
            rawCoeffs.add(c.negated())
            shift += c
        } else {
            canonical[k] = ref
            rawCoeffs.add(c)
        }
    }
    var firstInversion = 1
    while (firstInversion < n &&
        termCanonicalRank(canonical[firstInversion - 1]) <= termCanonicalRank(canonical[firstInversion])) {
        firstInversion++
    }
    val order = if (firstInversion < n) argsortByIntKey(n) { termCanonicalRank(canonical[it]) } else null
    val boolOut = IntArray(n)
    val intOut = IntArray(n)
    val realOut = IntArray(n)
    var boolCount = 0
    var intCount = 0
    var realCount = 0
    val terms = ArrayList<BigFraction>(n)
    var denominator = BIG_ONE
    var i = 0
    while (i < n) {
        val idx = order?.get(i) ?: i
        val ref = canonical[idx]
        var sum = rawCoeffs[idx]
        var j = i + 1
        while (j < n) {
            val nextIdx = order?.get(j) ?: j
            if (canonical[nextIdx] != ref) break
            sum += rawCoeffs[nextIdx]
            j++
        }
        if (!sum.isZero) {
            when {
                Term.isBool(ref) -> boolOut[boolCount++] = Term.lit(ref)
                Term.isInt(ref) -> intOut[intCount++] = Term.intVar(ref)
                else -> realOut[realCount++] = Term.realVar(ref)
            }
            terms.add(sum)
            denominator = lcmBig(denominator, sum.den)
        }
        i = j
    }
    return NormalizedTerms(
        boolLits = if (boolCount == 0) emptyIntArray() else boolOut.copyOf(boolCount),
        intVars = if (intCount == 0) emptyIntArray() else intOut.copyOf(intCount),
        realVars = if (realCount == 0) emptyIntArray() else realOut.copyOf(realCount),
        coefficients = terms,
        boolShift = shift,
        denominator = denominator,
    )
}

internal fun validateActivation(reification: Linear.Reification, activatorLit: Int) {
    when (reification) {
        Linear.Reification.NONE -> require(activatorLit == Lit.NONE) {
            "unconditional linear row cannot carry an activator"
        }
        Linear.Reification.IMPLIED, Linear.Reification.EQUIVALENT ->
            require(activatorLit >= 0) { "activated linear row requires a valid Boolean literal" }
    }
}

private fun complementOp(op: LinearOp): LinearOp = when (op) {
    LinearOp.LE -> LinearOp.GE
    LinearOp.GE -> LinearOp.LE
    LinearOp.EQ -> LinearOp.NE
    LinearOp.NE -> LinearOp.EQ
}

private fun validSourceDivisor(bound: BigInt?, values: Array<BigInt>, divisor: BigInt): Boolean =
    divisor == BIG_ONE || (bound != null && divisor > BIG_ONE &&
        bound % divisor == BIG_ZERO && values.all { it % divisor == BIG_ZERO })

private fun lcmBig(left: BigInt, right: BigInt): BigInt = left / left.gcd(right) * right

// Emits structural key words for unified Linear. Preserves fast zero-allocation hashing for plain Int64 rows.
internal fun emitLinearKey(
    sink: KeySink,
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    storage: LinearStorage,
    reification: Linear.Reification,
    activatorLit: Int,
    mapping: VarRemap? = null,
) {
    sink.enum(reification)
    if (reification != Linear.Reification.NONE) sink.boolLit(activatorLit)
    when (storage) {
        is LinearStorage.Int64 -> {
            sink.int(0)
            emitInt64BoundsKey(sink, storage)
            if (boolLits.isEmpty() && realVars.isEmpty()) {
                sink.pairsByVarKeyCoalescing(vars) { storage.coefficients.at(it) }
            } else {
                emitMultiNamespaceLongTerms(sink, boolLits, vars, realVars, storage.coefficients, mapping)
            }
        }

        is LinearStorage.Wide -> {
            sink.int(1)
            emitWideBoundsKey(sink, storage)
            emitMultiNamespaceWideTerms(sink, boolLits, vars, realVars, storage, mapping)
        }

        is LinearStorage.Float64 -> {
            sink.int(2)
            emitFloat64BoundsKey(sink, storage)
            val (boolCoeffs, intCoeffs) = splitRealConsts(storage.discreteCoefficients, boolLits.size)
            RealTerms(boolLits, boolCoeffs).emitKey(sink)
            RealTerms(vars, intCoeffs).emitKey(sink)
            RealTerms(realVars, storage.realCoefficients).emitKey(sink)
        }
    }
}

private fun emitInt64BoundsKey(sink: KeySink, storage: LinearStorage.Int64) {
    val a = storage.accepted
    if (!storage.isRange && !storage.hasDistinctDivisors) {
        sink.int(0)
        sink.enum(a.singleRelation)
        sink.bool(a.singleStrict)
        sink.long(a.singleBound)
    } else {
        sink.int(1)
        val iv = a as LinearRowSet.Interval<Long>
        sink.bool(iv.lower != null)
        iv.lower?.let { sink.long(it) }
        sink.bool(iv.lowerStrict)
        sink.bool(iv.upper != null)
        iv.upper?.let { sink.long(it) }
        sink.bool(iv.upperStrict)
        sink.constInts(exactLinearKeyDigits(storage.lowerDivisor))
        sink.constInts(exactLinearKeyDigits(storage.upperDivisor))
    }
}

private fun emitWideBoundsKey(sink: KeySink, storage: LinearStorage.Wide) {
    val a = storage.accepted
    if (!storage.isRange && !storage.hasDistinctDivisors) {
        sink.int(0)
        sink.enum(a.singleRelation)
        sink.bool(a.singleStrict)
        sink.constLongs(storage.primaryConstants.keyDigits[0])
    } else {
        sink.int(1)
        val iv = a as LinearRowSet.Interval<BigInt>
        sink.bool(iv.lower != null)
        iv.lower?.let { sink.constInts(exactLinearKeyDigits(it)) }
        sink.bool(iv.lowerStrict)
        sink.bool(iv.upper != null)
        iv.upper?.let { sink.constInts(exactLinearKeyDigits(it)) }
        sink.bool(iv.upperStrict)
        sink.constInts(exactLinearKeyDigits(storage.lowerDivisor))
        sink.constInts(exactLinearKeyDigits(storage.upperDivisor))
    }
}

private fun emitFloat64BoundsKey(sink: KeySink, storage: LinearStorage.Float64) {
    val a = storage.accepted
    if (!storage.isRange) {
        sink.int(0)
        sink.enum(a.singleRelation)
        sink.bool(a.singleStrict)
        sink.long(normalizeZeroDouble(a.singleBound).toRawBits())
    } else {
        sink.int(1)
        val iv = a as LinearRowSet.Interval<Double>
        sink.bool(iv.lower != null)
        iv.lower?.let { sink.long(normalizeZeroDouble(it).toRawBits()) }
        sink.bool(iv.lowerStrict)
        sink.bool(iv.upper != null)
        iv.upper?.let { sink.long(normalizeZeroDouble(it).toRawBits()) }
        sink.bool(iv.upperStrict)
    }
}

private class CoalescedLongPairs(
    val count: Int,
    val imgs: IntArray,
    val sums: LongArray,
)

private val EMPTY_LONG_PAIRS = CoalescedLongPairs(0, emptyIntArray(), longArrayOf())

private fun emitMultiNamespaceLongTerms(
    sink: KeySink,
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    coefficients: LongConstList,
    mapping: VarRemap?,
) {
    val intBase = boolLits.size
    val realBase = intBase + vars.size
    if (mapping == null) {
        sink.int(boolLits.size)
        for (i in boolLits.indices) {
            sink.boolLit(boolLits[i])
            sink.long(coefficients.at(i))
        }
        sink.pairsByVarKeyCoalescing(vars) { coefficients.at(intBase + it) }
        sink.int(realVars.size)
        for (i in realVars.indices) {
            sink.realVar(realVars[i])
            sink.long(coefficients.at(realBase + i))
        }
        return
    }
    val mappedBools = coalesceMappedLongPairs(boolLits, mapping::lit) { coefficients.at(it) }
    val mappedReals = coalesceMappedLongPairs(realVars, mapping::real) { coefficients.at(realBase + it) }
    if (mappedBools.count == 0 && mappedReals.count == 0) {
        sink.pairsByVarKeyCoalescing(vars) { coefficients.at(intBase + it) }
        return
    }
    emitCoalescedLongPairs(sink, mappedBools)
    sink.pairsByVarKeyCoalescing(vars) { coefficients.at(intBase + it) }
    emitCoalescedLongPairs(sink, mappedReals)
}

// A structural remapping may merge aliases or assign synthetic full-width column IDs.
// Sort by the image and coalesce exact contributions so equivalent mapped rows share a key.
private fun coalesceMappedLongPairs(
    vars: IntArray,
    mapVar: (Int) -> Int,
    valueOf: (Int) -> Long,
): CoalescedLongPairs {
    val n = vars.size
    if (n == 0) return EMPTY_LONG_PAIRS
    val packed = LongArray(n) { (mapVar(vars[it]).toLong() shl Int.SIZE_BITS) or (it.toLong() and 0xFFFF_FFFFL) }
    packed.sort()
    val keptImg = IntArray(n)
    val keptSum = LongArray(n)
    var distinct = 0
    var i = 0
    while (i < n) {
        val img = (packed[i] shr Int.SIZE_BITS).toInt()
        var sum = 0L
        var j = i
        while (j < n && (packed[j] shr Int.SIZE_BITS).toInt() == img) {
            sum += valueOf((packed[j] and 0xFFFF_FFFFL).toInt())
            j++
        }
        if (sum != 0L) {
            keptImg[distinct] = img
            keptSum[distinct] = sum
            distinct++
        }
        i = j
    }
    return CoalescedLongPairs(distinct, keptImg, keptSum)
}

private fun emitCoalescedLongPairs(sink: KeySink, pairs: CoalescedLongPairs) {
    sink.int(pairs.count)
    for (k in 0 until pairs.count) {
        sink.int(pairs.imgs[k])
        sink.long(pairs.sums[k])
    }
}

private fun emitMultiNamespaceWideTerms(
    sink: KeySink,
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    storage: LinearStorage.Wide,
    mapping: VarRemap?,
) {
    val digits = storage.primaryConstants.keyDigits
    val intBase = boolLits.size
    val realBase = intBase + vars.size
    if (mapping == null) {
        sink.int(boolLits.size)
        for (i in boolLits.indices) {
            sink.boolLit(boolLits[i])
            sink.constLongs(digits[i + 1])
        }
        sink.int(vars.size)
        for (i in vars.indices) {
            sink.intVar(vars[i])
            sink.constLongs(digits[intBase + i + 1])
        }
        sink.int(realVars.size)
        for (i in realVars.indices) {
            sink.realVar(realVars[i])
            sink.constLongs(digits[realBase + i + 1])
        }
    } else {
        emitMappedWidePairs(sink, boolLits, mapping::lit, digits, 0) { storage.exactCoeff(it) }
        emitMappedWidePairs(sink, vars, mapping::int, digits, intBase) { storage.exactCoeff(intBase + it) }
        emitMappedWidePairs(sink, realVars, mapping::real, digits, realBase) { storage.exactCoeff(realBase + it) }
    }
}

private fun emitMappedWidePairs(
    sink: KeySink,
    vars: IntArray,
    mapVar: (Int) -> Int,
    digits: Array<LongArray>,
    baseOffset: Int,
    coeffOf: (Int) -> BigInt,
) {
    val n = vars.size
    val packed = LongArray(n) { (mapVar(vars[it]).toLong() shl Int.SIZE_BITS) or (it.toLong() and 0xFFFF_FFFFL) }
    packed.sort()
    val keptImg = IntArray(n)
    val keptDigits = arrayOfNulls<LongArray>(n)
    var distinct = 0
    var i = 0
    while (i < n) {
        val img = (packed[i] shr Int.SIZE_BITS).toInt()
        var j = i + 1
        while (j < n && (packed[j] shr Int.SIZE_BITS).toInt() == img) j++
        val first = (packed[i] and 0xFFFF_FFFFL).toInt()
        if (j == i + 1) {
            keptImg[distinct] = img
            keptDigits[distinct++] = digits[baseOffset + first + 1]
        } else {
            var sum = coeffOf(first)
            for (k in i + 1 until j) sum += coeffOf((packed[k] and 0xFFFF_FFFFL).toInt())
            if (sum != BIG_ZERO) {
                val text = sum.toString()
                keptImg[distinct] = img
                keptDigits[distinct++] = LongArray(text.length) { text[it].code.toLong() }
            }
        }
        i = j
    }
    sink.int(distinct)
    for (k in 0 until distinct) {
        sink.int(keptImg[k])
        sink.constLongs(checkNotNull(keptDigits[k]))
    }
}

internal fun remapLinear(
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    storage: LinearStorage,
    reification: Linear.Reification,
    activatorLit: Int,
    mapping: VarRemap,
): Linear {
    val mappedActivator = if (activatorLit == Lit.NONE) Lit.NONE else {
        require(mapping.bool(Lit.variable(activatorLit)) >= 0) { "removed linear row activator" }
        mapping.lit(activatorLit)
    }
    return when (storage) {
        is LinearStorage.Float64 -> {
            val (boolCoeffs, intCoeffs) = splitRealConsts(storage.discreteCoefficients, boolLits.size)
            val mappedBools = mapping.lits(boolLits)
            val a = storage.accepted
            val bounds = when (a) {
                is LinearRowSet.Excluded -> FloatBounds(a.point, null, false, false, true)
                is LinearRowSet.Interval -> FloatBounds(a.lower, a.upper, a.lowerStrict, a.upperStrict, false)
            }
            Linear.fromNormalized(
                buildFloat64Row(
                    RealTerms(boolLits, boolCoeffs).remap(mappedBools),
                    RealTerms(vars, intCoeffs).remap(mapping.ints(vars)),
                    RealTerms(realVars, storage.realCoefficients).remap(mapping.reals(realVars)),
                    bounds.lower, bounds.upper, bounds.lowerStrict, bounds.upperStrict, bounds.excluded,
                    reification, mappedActivator,
                ),
            )
        }

        is LinearStorage.Int64 -> {
            if (boolLits.isEmpty() && realVars.isEmpty() && !storage.isRange && !storage.hasDistinctDivisors) {
                Linear.fromNormalized(
                    coalescedIntegralRow(
                        mapping.ints(vars), storage.coefficients.toLongArray(), storage.accepted.singleRelation,
                        storage.accepted.singleBound, reification, mappedActivator, remapping = true,
                    ),
                )
            } else {
                remapExactStorage(boolLits, vars, realVars, storage, reification, mappedActivator, mapping)
            }
        }

        is LinearStorage.Wide -> {
            if (boolLits.isEmpty() && realVars.isEmpty() && !storage.isRange && !storage.hasDistinctDivisors) {
                val wideTerms = coalesceWideTerms(
                    mapping.ints(vars), storage.coefficients.toTypedArray(),
                )
                val (cleanVars, cleanCoeffs) = dropZeroWideTerms(wideTerms.vars, wideTerms.coeffs)
                Linear.fromNormalized(
                    buildIntegralWideRow(
                        cleanVars, cleanCoeffs, storage.accepted.singleRelation,
                        storage.accepted.singleBound, reification, mappedActivator,
                    ),
                )
            } else {
                remapExactStorage(boolLits, vars, realVars, storage, reification, mappedActivator, mapping)
            }
        }
    }
}

private fun dropZeroLongTerms(vars: IntArray, coeffs: LongArray): Pair<IntArray, LongArray> {
    if (coeffs.none { it == 0L }) return vars to coeffs
    val keptVars = IntArray(vars.size)
    val keptCoeffs = LongArray(coeffs.size)
    var count = 0
    for (i in coeffs.indices) {
        if (coeffs[i] != 0L) {
            keptVars[count] = vars[i]
            keptCoeffs[count++] = coeffs[i]
        }
    }
    return keptVars.copyOf(count) to keptCoeffs.copyOf(count)
}

private fun dropZeroWideTerms(vars: IntArray, coeffs: Array<BigInt>): Pair<IntArray, Array<BigInt>> {
    if (coeffs.none { it == BIG_ZERO }) return vars to coeffs
    val keptVars = IntArray(vars.size)
    val keptCoeffs = ArrayList<BigInt>(coeffs.size)
    var count = 0
    for (i in coeffs.indices) {
        if (coeffs[i] != BIG_ZERO) {
            keptVars[count++] = vars[i]
            keptCoeffs.add(coeffs[i])
        }
    }
    return keptVars.copyOf(count) to keptCoeffs.toTypedArray()
}

private data class FloatBounds(
    val lower: Double?,
    val upper: Double?,
    val lowerStrict: Boolean,
    val upperStrict: Boolean,
    val excluded: Boolean,
)

private fun remapExactStorage(
    boolLits: IntArray,
    vars: IntArray,
    realVars: IntArray,
    storage: LinearStorage,
    reification: Linear.Reification,
    mappedActivator: Int,
    mapping: VarRemap,
): Linear {
    val total = boolLits.size + vars.size + realVars.size
    val mappedRefs = IntArray(total) { k ->
        val boolCount = boolLits.size
        when {
            k < boolCount -> Term.ofLit(mapping.lit(boolLits[k]))
            k < boolCount + vars.size -> Term.ofIntVar(mapping.int(vars[k - boolCount]))
            else -> Term.ofRealVar(mapping.real(realVars[k - boolCount - vars.size]))
        }
    }
    val coeffs: List<BigFraction> = when (storage) {
        is LinearStorage.Int64 -> List(total) { BigFraction.ofLong(storage.coefficients.at(it)) }
        is LinearStorage.Wide -> List(total) { BigFraction.of(storage.coefficients.at(it), BIG_ONE) }
        is LinearStorage.Float64 -> error("unreachable")
    }
    val divisors = storage.lowerDivisor to storage.upperDivisor
    return when (storage) {
        is LinearStorage.Int64 -> when (val a = storage.accepted) {
            is LinearRowSet.Excluded -> Linear.fromNormalized(
                buildExactIntervalRow(
                    mappedRefs, coeffs, BigFraction.ofLong(a.point), null,
                    false, false, divisors, reification, mappedActivator, excluded = true,
                ),
            )
            is LinearRowSet.Interval -> Linear.fromNormalized(
                buildExactIntervalRow(
                    mappedRefs, coeffs, a.lower?.let(BigFraction::ofLong), a.upper?.let(BigFraction::ofLong),
                    a.lowerStrict, a.upperStrict, divisors, reification, mappedActivator, excluded = false,
                ),
            )
        }
        is LinearStorage.Wide -> when (val a = storage.accepted) {
            is LinearRowSet.Excluded -> Linear.fromNormalized(
                buildExactIntervalRow(
                    mappedRefs, coeffs, BigFraction.of(a.point, BIG_ONE), null,
                    false, false, divisors, reification, mappedActivator, excluded = true,
                ),
            )
            is LinearRowSet.Interval -> Linear.fromNormalized(
                buildExactIntervalRow(
                    mappedRefs, coeffs, a.lower?.let { BigFraction.of(it, BIG_ONE) },
                    a.upper?.let { BigFraction.of(it, BIG_ONE) },
                    a.lowerStrict, a.upperStrict, divisors, reification, mappedActivator, excluded = false,
                ),
            )
        }
        is LinearStorage.Float64 -> error("unreachable")
    }
}

private fun exactLinearKeyDigits(value: BigInt): IntArray = value.toString().let { text ->
    IntArray(text.length) { text[it].code }
}
