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
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.WideConstants
import com.eignex.klause.ir.WideConsts
import com.eignex.klause.ir.constsOf
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.arrays.argsortByIntKey
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus

/** An exact rational comparison over tagged integer and real source coordinates. */
class ExactLinear private constructor(
    private val references: IntArray,
    private val coefficients: Array<BigInt>,
    private val accepted: LinearRowSet<BigInt>,
    override val activator: Int,
) : Factor, LinearRow {
    private val rhs: BigInt get() = when (accepted) {
        is LinearRowSet.Excluded -> accepted.point
        is LinearRowSet.Interval -> accepted.upper ?: checkNotNull(accepted.lower)
    }
    override val relation: LinearOp get() = when (accepted) {
        is LinearRowSet.Excluded -> LinearOp.NE
        is LinearRowSet.Interval -> when {
            accepted.lower == null -> LinearOp.LE
            accepted.upper == null -> LinearOp.GE
            else -> LinearOp.EQ
        }
    }
    override val strict: Boolean get() = when (accepted) {
        is LinearRowSet.Excluded -> false
        is LinearRowSet.Interval -> accepted.lowerStrict || accepted.upperStrict
    }
    override val size: Int get() = references.size
    override fun ref(k: Int): Int = references[k]
    override val constants: IntegralConstants = if (rhs.fitsLong() && coefficients.all { it.fitsLong() }) {
        IntegerConstants(constsOf(LongArray(coefficients.size) { coefficients[it].toLongExact() }), rhs.toLongExact())
    } else WideConstants(WideConsts(coefficients), rhs)
    override val linearForm: LinearForm = LinearForm.Conjunction(listOf(this))
    override val variables: MixedVars = MixedVars(
        boundInts = references.filter(Term::isInt).map(Term::intVar).toIntArray(),
        boolVars = if (activator == LinearRow.ALWAYS) intArrayOf() else intArrayOf(activator),
        reals = references.filter(Term::isReal).map(Term::realVar).toIntArray(),
    )

    override fun remap(mapping: VarRemap): ExactLinear = of(
        IntArray(size) { k ->
            val reference = ref(k)
            if (Term.isInt(reference)) Term.ofIntVar(mapping.int(Term.intVar(reference)))
            else Term.ofRealVar(mapping.real(Term.realVar(reference)))
        },
        coefficients.map { BigFraction.of(it, BIG_ONE) }, relation, BigFraction.of(rhs, BIG_ONE), strict,
        if (activator == LinearRow.ALWAYS) activator else mapping.bool(activator).also {
            require(it >= 0) { "removed exact row activator" }
        },
    )

    override fun structuralKey(): StructuralKey = key()

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.EXACT_LINEAR, mapping) { emitKey(it, mapping) }

    internal fun key(mapping: VarRemap? = null): StructuralKey =
        materializeKey(FactorKind.EXACT_LINEAR) { emitKey(it, mapping) }

    // The key stores decimal digits, and a remap never changes them, so symmetry refinement's repeated
    // rehashing reuses them.
    private val rhsDigits: IntArray by lazy { decimalDigits(rhs) }
    private val coefficientDigits: Array<IntArray> by lazy {
        Array(coefficients.size) { decimalDigits(coefficients[it]) }
    }

    private fun emitKey(sink: KeySink, mapping: VarRemap?) {
        sink.enum(relation)
        sink.bool(strict)
        sink.int(if (activator == LinearRow.ALWAYS || mapping == null) activator else mapping.bool(activator))
        sink.constInts(rhsDigits)
        if (mapping == null) {
            sink.int(size)
            for (index in references.indices) {
                val reference = references[index]
                sink.bool(Term.isReal(reference))
                sink.int(reference shr 2)
                sink.constInts(coefficientDigits[index])
            }
        } else {
            emitMappedTerms(sink, mapping)
        }
    }

    // A colouring can change order and identify variables. The sink receives their images verbatim.
    private fun emitMappedTerms(sink: KeySink, mapping: VarRemap) {
        val n = size
        val order = LongArray(n)
        for (index in 0 until n) {
            val reference = references[index]
            val real = Term.isReal(reference)
            val id = if (real) Term.realVar(reference) else Term.intVar(reference)
            val image = if (real) mapping.real(id) else mapping.int(id)
            // Bit 62 holds the namespace and bits 30..61 the image offset to unsigned, so ascending keys
            // are (real, image) order; the low 30 bits carry the term index.
            val coordinate = (if (real) 1L shl 32 else 0L) or (image.toLong() - Int.MIN_VALUE)
            order[index] = (coordinate shl TERM_INDEX_BITS) or index.toLong()
        }
        order.sort()
        val kept = LongArray(n)
        val digits = arrayOfNulls<IntArray>(n)
        var keptCount = 0
        var start = 0
        while (start < n) {
            val coordinate = order[start] ushr TERM_INDEX_BITS
            var end = start + 1
            while (end < n && order[end] ushr TERM_INDEX_BITS == coordinate) end++
            val first = (order[start] and TERM_INDEX_MASK).toInt()
            if (end == start + 1) {
                kept[keptCount] = coordinate
                digits[keptCount++] = coefficientDigits[first]
            } else {
                var sum = coefficients[first]
                for (k in start + 1 until end) sum += coefficients[(order[k] and TERM_INDEX_MASK).toInt()]
                if (sum != BIG_ZERO) {
                    kept[keptCount] = coordinate
                    digits[keptCount++] = decimalDigits(sum)
                }
            }
            start = end
        }
        sink.int(keptCount)
        for (t in 0 until keptCount) {
            val coordinate = kept[t]
            sink.bool(coordinate ushr 32 == 1L)
            sink.int(((coordinate and 0xFFFF_FFFFL) + Int.MIN_VALUE).toInt())
            sink.constInts(checkNotNull(digits[t]))
        }
    }

    /** Exact source construction; positive denominator clearing preserves the comparison direction. */
    companion object {
        private const val TERM_INDEX_BITS = 30
        private const val TERM_INDEX_MASK = (1L shl TERM_INDEX_BITS) - 1

        private fun decimalDigits(value: BigInt): IntArray = value.toString().let { text ->
            IntArray(text.length) { text[it].code }
        }

        private fun termOrder(reference: Int): Int =
            if (Term.isReal(reference)) reference else reference or Int.MIN_VALUE

        /**
         * Coalesce tagged coordinates and clear denominators without approximation. [strict] keeps an
         * open real boundary; integer-only strict comparisons use the equivalent integral threshold.
         * [activator] reifies the whole comparison in both directions, or [LinearRow.ALWAYS] asserts it.
         */
        fun of(
            refs: IntArray,
            coefficients: List<BigFraction>,
            relation: LinearOp,
            rhs: BigFraction,
            strict: Boolean = false,
            activator: Int = LinearRow.ALWAYS,
        ): ExactLinear {
            require(!strict || relation == LinearOp.LE || relation == LinearOp.GE) {
                "strict row must be an inequality"
            }
            require(activator >= LinearRow.ALWAYS) { "invalid row activator" }

            val terms = normalizeTerms(refs, coefficients, rhs.den)
            val multiplier = BigFraction.of(
                if (relation == LinearOp.GE) -terms.denominator else terms.denominator, BIG_ONE,
            )
            val integerStrict = strict && !terms.hasReal
            val bound = (rhs * multiplier).num - if (integerStrict) BIG_ONE else BIG_ZERO
            val comparison = LinearRowSet.comparison(
                if (relation == LinearOp.GE) LinearOp.LE else relation, bound, strict && !integerStrict,
            )
            return ExactLinear(
                terms.references,
                Array(terms.coefficients.size) { (terms.coefficients[it] * multiplier).num },
                comparison,
                activator,
            )
        }

        internal fun normalizeTerms(
            refs: IntArray,
            coefficients: List<BigFraction>,
            boundDenominator: BigInt,
        ): ExactLinearTerms {
            require(refs.size == coefficients.size)
            require(refs.all { it >= 0 && (Term.isInt(it) || Term.isReal(it)) })
            var firstInversion = 1
            while (firstInversion < refs.size &&
                termOrder(refs[firstInversion - 1]) <= termOrder(refs[firstInversion])
            ) {
                firstInversion++
            }
            val order = if (firstInversion < refs.size) argsortByIntKey(refs.size) { termOrder(refs[it]) } else null
            val orderedRefs = IntArray(refs.size)
            val terms = ArrayList<BigFraction>(refs.size)
            var start = 0
            var hasReal = false
            var denominator = boundDenominator
            while (start < refs.size) {
                val index = order?.get(start) ?: start
                val reference = refs[index]
                var sum = coefficients[index]
                var end = start + 1
                while (end < refs.size) {
                    val next = order?.get(end) ?: end
                    if (refs[next] != reference) break
                    sum += coefficients[next]
                    end++
                }
                if (!sum.isZero) {
                    orderedRefs[terms.size] = reference
                    terms.add(sum)
                    hasReal = hasReal || Term.isReal(reference)
                    denominator = denominator / denominator.gcd(sum.den) * sum.den
                }
                start = end
            }
            return ExactLinearTerms(orderedRefs.copyOf(terms.size), terms, denominator, hasReal)
        }
    }
}

internal class ExactLinearTerms(
    val references: IntArray,
    val coefficients: List<BigFraction>,
    val denominator: BigInt,
    val hasReal: Boolean,
)
