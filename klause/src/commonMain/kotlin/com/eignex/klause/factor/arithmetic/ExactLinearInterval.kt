package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.ir.constsOf
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.rem
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal class ExactLinearInterval private constructor(
    private val references: IntArray,
    coefficients: Array<BigInt>,
    val interval: LinearRowSet.Interval<BigInt>,
    val lowerDivisor: BigInt,
    val upperDivisor: BigInt,
    val preserveLpSides: Boolean,
) : Factor {
    private val compact = if (interval.lower?.fitsLong() != false && interval.upper?.fitsLong() != false &&
        coefficients.all { it.fitsLong() }
    ) constsOf(LongArray(coefficients.size) { coefficients[it].toLongExact() }) else null
    private val wide = if (compact == null) WideConsts(coefficients) else null

    val size: Int get() = references.size

    fun ref(index: Int): Int = references[index]

    fun coefficient(index: Int): BigInt = coefficientStorage.exactCoeff(index)

    override val variables = MixedVars(
        boundInts = references.filter(Term::isInt).map(Term::intVar).toIntArray(),
        reals = references.filter(Term::isReal).map(Term::realVar).toIntArray(),
    )

    private fun constants(bound: BigInt): IntegralConstants = if (compact != null) {
        IntegerConstants(compact, bound.toLongExact())
    } else {
        WideConstants(checkNotNull(wide), bound)
    }

    internal val coefficientStorage = constants(checkNotNull(interval.upper ?: interval.lower))

    override val linearForm: LinearForm.Conjunction = if (lowerDivisor == BIG_ONE && upperDivisor == BIG_ONE) {
        LinearForm.Conjunction(sideRows())
    } else {
        val sourceSides = lazy { sideRows(tolerance = true) }
        LinearForm.Conjunction(sideRows()) { sourceSides.value }
    }

    private fun sideRows(tolerance: Boolean = false): List<LinearRow> = buildList {
        val lower = interval.lower
        val upper = interval.upper
        fun row(op: LinearOp, bound: BigInt, divisor: BigInt, strict: Boolean = false) {
            val storage = if (tolerance && divisor != BIG_ONE) sourceConstants(bound, divisor) else constants(bound)
            val row = TaggedLinearRow(references, storage, op)
            add(if (strict) StrictIntervalSide(row) else row)
        }
        if (lower != null && lower == upper && !interval.lowerStrict && !interval.upperStrict) {
            row(LinearOp.EQ, lower, lowerDivisor)
        } else {
            lower?.let { row(LinearOp.GE, it, lowerDivisor, interval.lowerStrict) }
            upper?.let { row(LinearOp.LE, it, upperDivisor, interval.upperStrict) }
        }
    }

    private class StrictIntervalSide(row: LinearRow) : LinearRow by row {
        override val strict: Boolean get() = true
    }

    // Absolute slack is applied in the individual side's denominator-cleared scale.
    private fun sourceConstants(bound: BigInt, divisor: BigInt): IntegralConstants {
        val sourceBound = bound / divisor
        val sourceCoefficients = Array(size) { coefficient(it) / divisor }
        return if (sourceBound.fitsLong() && sourceCoefficients.all { it.fitsLong() }) {
            IntegerConstants(
                constsOf(LongArray(size) { sourceCoefficients[it].toLongExact() }), sourceBound.toLongExact(),
            )
        } else {
            WideConstants(WideConsts(sourceCoefficients), sourceBound)
        }
    }

    override fun remap(mapping: VarRemap): ExactLinearInterval = of(
        IntArray(size) { index ->
            val ref = ref(index)
            if (Term.isReal(ref)) Term.ofRealVar(mapping.real(Term.realVar(ref)))
            else Term.ofIntVar(mapping.int(Term.intVar(ref)))
        },
        List(size) { BigFraction.of(coefficient(it), BIG_ONE) },
        interval.lower?.let { BigFraction.of(it, BIG_ONE) },
        interval.upper?.let { BigFraction.of(it, BIG_ONE) },
        lowerDivisor to upperDivisor,
        lowerStrict = interval.lowerStrict,
        upperStrict = interval.upperStrict,
        preserveLpSides = preserveLpSides,
    )

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.LINEAR_INTERVAL) { emitKey(it, null) }

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.LINEAR_INTERVAL, mapping) { emitKey(it, mapping) }

    private val keyTerms by lazy { ExactLinearKeyTerms(references, ::coefficient) }
    private val keyScalars by lazy {
        listOf(interval.lower, interval.upper, lowerDivisor, upperDivisor).map { it?.let(::exactLinearKeyDigits) }
    }

    internal fun emitKey(sink: KeySink, mapping: VarRemap?) {
        for (digits in keyScalars) {
            sink.bool(digits != null)
            if (digits != null) sink.constInts(digits)
        }
        keyTerms.emit(sink, mapping)
        if (interval.lowerStrict || interval.upperStrict) {
            sink.bool(interval.lowerStrict)
            sink.bool(interval.upperStrict)
        }
    }

    companion object {
        fun of(
            refs: IntArray,
            coefficients: List<BigFraction>,
            lower: BigFraction?,
            upper: BigFraction?,
            sourceDivisors: Pair<BigInt, BigInt>? = null,
            lowerStrict: Boolean = false,
            upperStrict: Boolean = false,
            preserveLpSides: Boolean = false,
        ): ExactLinearInterval {
            require(lower != null || upper != null) { "a linear interval must have a finite side" }
            require(!lowerStrict || lower != null)
            require(!upperStrict || upper != null)
            val terms = ExactLinear.normalizeTerms(refs, coefficients, BIG_ONE)
            val lowerScale = lower?.let { lcm(terms.denominator, it.den) } ?: BIG_ONE
            val upperScale = upper?.let { lcm(terms.denominator, it.den) } ?: BIG_ONE
            val scale = lcm(lowerScale, upperScale)
            val fraction = BigFraction.of(scale, BIG_ONE)
            val scaled = Array(terms.coefficients.size) { (terms.coefficients[it] * fraction).num }
            val low = lower?.let { (it * fraction).num }
            val high = upper?.let { (it * fraction).num }
            val lowDivisor = sourceDivisors?.first ?: if (low == null) BIG_ONE else scale / lowerScale
            val highDivisor = sourceDivisors?.second ?: if (high == null) BIG_ONE else scale / upperScale
            if (sourceDivisors != null) {
                require(validSourceDivisor(low, scaled, lowDivisor) && validSourceDivisor(high, scaled, highDivisor)) {
                    "source side scale must divide the interval coefficients and its bound"
                }
                require(low != high || lowerStrict || upperStrict || lowDivisor == highDivisor) {
                    "an equality must use the same scale on both sides"
                }
            }
            val lowerStep = if (!terms.hasReal && lowerStrict) BIG_ONE else BIG_ZERO
            val upperStep = if (!terms.hasReal && upperStrict) BIG_ONE else BIG_ZERO
            val storedLower = if (lowerStep == BIG_ONE) checkNotNull(low) + BIG_ONE else low
            val storedUpper = if (upperStep == BIG_ONE) checkNotNull(high) - BIG_ONE else high
            val roundedEquality = storedLower == storedUpper && (lowerStep == BIG_ONE || upperStep == BIG_ONE)
            return ExactLinearInterval(
                terms.references, scaled,
                LinearRowSet.Interval(storedLower, storedUpper,
                    lowerStrict && terms.hasReal, upperStrict && terms.hasReal),
                if (lowerStep == BIG_ONE || roundedEquality) BIG_ONE else lowDivisor,
                if (upperStep == BIG_ONE || roundedEquality) BIG_ONE else highDivisor,
                preserveLpSides,
            )
        }

        private fun validSourceDivisor(bound: BigInt?, values: Array<BigInt>, divisor: BigInt): Boolean =
            divisor == BIG_ONE || (bound != null && divisor > BIG_ONE &&
                bound % divisor == BIG_ZERO && values.all { it % divisor == BIG_ZERO })

        private fun lcm(left: BigInt, right: BigInt): BigInt = left / left.gcd(right) * right
    }
}
