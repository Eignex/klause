package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.ir.constsOf
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact

internal class ExactLinearInterval private constructor(
    private val references: IntArray,
    coefficients: Array<BigInt>,
    val interval: LinearRowSet.Interval<BigInt>,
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

    override val linearForm: LinearForm.Conjunction = LinearForm.Conjunction(buildList {
        val lower = interval.lower
        val upper = interval.upper
        if (lower != null && lower == upper) {
            add(TaggedLinearRow(references, coefficientStorage, LinearOp.EQ))
        } else {
            lower?.let { add(TaggedLinearRow(references, constants(it), LinearOp.GE)) }
            upper?.let { add(TaggedLinearRow(references, coefficientStorage, LinearOp.LE)) }
        }
    })

    override fun remap(mapping: VarRemap): ExactLinearInterval = of(
        IntArray(size) { index ->
            val ref = ref(index)
            if (Term.isReal(ref)) Term.ofRealVar(mapping.real(Term.realVar(ref)))
            else Term.ofIntVar(mapping.int(Term.intVar(ref)))
        },
        List(size) { BigFraction.of(coefficient(it), BIG_ONE) },
        interval.lower?.let { BigFraction.of(it, BIG_ONE) },
        interval.upper?.let { BigFraction.of(it, BIG_ONE) },
    )

    override fun structuralKey(): StructuralKey = StructuralKey.of(FactorKind.LINEAR_INTERVAL) {
        fun scalar(value: BigInt?) {
            bool(value != null)
            if (value != null) {
                val digits = value.toString()
                ints(IntArray(digits.length) { digits[it].code })
            }
        }
        scalar(interval.lower)
        scalar(interval.upper)
        int(size)
        for (index in references.indices) {
            int(ref(index))
            scalar(coefficient(index))
        }
    }

    companion object {
        fun of(
            refs: IntArray,
            coefficients: List<BigFraction>,
            lower: BigFraction?,
            upper: BigFraction?,
        ): ExactLinearInterval {
            require(lower != null || upper != null) { "a linear interval must have a finite side" }
            val divisor = if (lower == null) checkNotNull(upper).den else if (upper == null) lower.den
            else lower.den / lower.den.gcd(upper.den) * upper.den
            val terms = ExactLinear.normalizeTerms(refs, coefficients, divisor)
            val scale = BigFraction.of(terms.denominator, BIG_ONE)
            return ExactLinearInterval(
                terms.references,
                Array(terms.coefficients.size) { (terms.coefficients[it] * scale).num },
                LinearRowSet.Interval(lower?.let { (it * scale).num }, upper?.let { (it * scale).num }),
            )
        }
    }
}
