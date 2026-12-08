package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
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
    private val rhs: BigInt,
    override val relation: LinearOp,
    override val strict: Boolean,
    override val activator: Int,
) : Factor, LinearRow {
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

    // Terms ordered by (real, image); terms a remap sends to one coordinate are summed, and a zero sum drops.
    // The sink receives remapped images, so it emits them verbatim.
    private fun emitKey(sink: KeySink, mapping: VarRemap?) {
        val n = references.size
        val order = LongArray(n)
        for (index in 0 until n) {
            val reference = references[index]
            val real = Term.isReal(reference)
            val id = if (real) Term.realVar(reference) else Term.intVar(reference)
            val image = if (mapping == null) id else if (real) mapping.real(id) else mapping.int(id)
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
        sink.enum(relation)
        sink.bool(strict)
        sink.int(if (activator == LinearRow.ALWAYS || mapping == null) activator else mapping.bool(activator))
        sink.constInts(rhsDigits)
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

            require(refs.size == coefficients.size)
            require(refs.all { it >= 0 && (Term.isInt(it) || Term.isReal(it)) })
            val terms = LinkedHashMap<Int, BigFraction>()
            for (index in refs.indices) {
                terms[refs[index]] = (terms[refs[index]] ?: BigFraction.ZERO) + coefficients[index]
            }
            val kept = terms.filterValues { !it.isZero }
            val denominator = kept.values.fold(rhs.den) { scale, value -> scale / scale.gcd(value.den) * value.den }
            val multiplier = BigFraction.of(if (relation == LinearOp.GE) -denominator else denominator, BIG_ONE)
            val integerStrict = strict && kept.keys.none(Term::isReal)
            val bound = (rhs * multiplier).num - if (integerStrict) BIG_ONE else BIG_ZERO
            return ExactLinear(kept.keys.toIntArray(), kept.values.map { (it * multiplier).num }.toTypedArray(),
                bound, if (relation == LinearOp.GE) LinearOp.LE else relation, strict && !integerStrict, activator)
        }
    }
}
