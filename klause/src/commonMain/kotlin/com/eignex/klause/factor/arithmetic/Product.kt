package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.unaryMinus

/**
 * Exact `result = a * b` over integer, mixed integer-real, or real source coordinates.
 *
 * Integer products retain repeated operands and result aliases in finite propagation, local-search scoring,
 * and coordinate remapping. Mixed products multiply an integer operand [a] by a real operand [b] into a real
 * [result], keeping the real operand's declared bounds for the McCormick envelope. Real products multiply two
 * real operands into a real result and may capture declared finite operand choices with optional Boolean guards.
 */
class Product private constructor(
    /** First operand coordinate id (integer for [Kind.INTEGER] and [Kind.MIXED], real for [Kind.REAL]). */
    val a: Int,
    /** Second operand coordinate id (integer for [Kind.INTEGER], real for [Kind.MIXED] and [Kind.REAL]). */
    val b: Int,
    /** Result coordinate id (integer for [Kind.INTEGER], real for [Kind.MIXED] and [Kind.REAL]). */
    val result: Int,
    /** Numeric namespaces of the operands and result. */
    val kind: Kind,
    /** Declared lower bound of the real operand for [Kind.MIXED], or negative infinity otherwise. */
    val realOperandLo: Double,
    /** Declared upper bound of the real operand for [Kind.MIXED], or positive infinity otherwise. */
    val realOperandHi: Double,
    internal val finiteChoices: ProductChoices?,
) : Factor {
    /** Numeric namespaces of a [Product] factor. */
    enum class Kind {
        /** `int * int = int`. */
        INTEGER,

        /** `int * real = real`: [a] is an integer column, [b] and [result] are real columns. */
        MIXED,

        /** `real * real = real`: all coordinates live in the source real namespace. */
        REAL,
    }

    /** Integer `result = a * b` over signed integer domains. */
    constructor(a: Int, b: Int, result: Int) : this(
        a, b, result, Kind.INTEGER, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, null,
    )

    /** Factories for mixed and continuous products. */
    companion object {
        /** Mixed `result = intOperand * realOperand` with declared real operand bounds for LP relaxation. */
        fun mixed(
            intOperand: Int,
            realOperand: Int,
            result: Int,
            realOperandLo: Double = Double.NEGATIVE_INFINITY,
            realOperandHi: Double = Double.POSITIVE_INFINITY,
        ): Product = Product(intOperand, realOperand, result, Kind.MIXED, realOperandLo, realOperandHi, null)

        /** Exact continuous `result = a * b` with every coordinate in the source real namespace. */
        fun real(a: Int, b: Int, result: Int): Product = Product(
            a, b, result, Kind.REAL, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, null,
        )

        internal fun real(
            a: Int,
            b: Int,
            result: Int,
            operand: Int,
            values: DoubleArray,
            guards: IntArray? = null,
        ): Product = Product(
            a, b, result, Kind.REAL, Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY,
            ProductChoices(operand, values, guards),
        )
    }

    init {
        when (kind) {
            Kind.INTEGER, Kind.MIXED -> require(finiteChoices == null)
            Kind.REAL -> {
                require(a >= 0 && b >= 0 && result >= 0) { "Continuous product IDs must be nonnegative" }
                require(finiteChoices == null || finiteChoices.operand == a || finiteChoices.operand == b)
            }
        }
    }

    /** Whether all coordinates live in the integer namespace. */
    val isInteger: Boolean get() = kind == Kind.INTEGER

    /** Whether this product multiplies an integer operand by a real operand. */
    val isMixed: Boolean get() = kind == Kind.MIXED

    /** Whether all coordinates live in the real namespace. */
    val isReal: Boolean get() = kind == Kind.REAL

    /** Integer operand coordinate id of a [Kind.MIXED] product. */
    val intOperand: Int get() {
        check(kind == Kind.MIXED) { "intOperand requires a mixed product" }
        return a
    }

    /** Real operand coordinate id of a [Kind.MIXED] product. */
    val realOperand: Int get() {
        check(kind == Kind.MIXED) { "realOperand requires a mixed product" }
        return b
    }

    override fun remap(mapping: VarRemap): Factor = when (kind) {
        Kind.INTEGER -> Product(mapping.int(a), mapping.int(b), mapping.int(result))
        Kind.MIXED -> mixed(mapping.int(a), mapping.real(b), mapping.real(result), realOperandLo, realOperandHi)
        Kind.REAL -> Product(
            mapping.real(a), mapping.real(b), mapping.real(result), Kind.REAL,
            Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY, finiteChoices?.remap(mapping),
        )
    }

    // A fixed operand `c` collapses an integer product to the linear equality `result = c·b`, which the LP and
    // affine machinery can exploit.
    override fun structuralReduce(domains: Array<IntDomain>): FactorReduction {
        if (kind != Kind.INTEGER) return Unchanged
        val aDom = domains[a]
        val bDom = domains[b]
        return when {
            aDom.min == aDom.max -> fixOperand(aDom.min, b)
            bDom.min == bDom.max -> fixOperand(bDom.min, a)
            else -> Unchanged
        }
    }

    private fun fixOperand(c: Long, other: Int): FactorReduction = when (c) {
        0L -> Rewrite(listOf(Linear(longArrayOf(1L), intArrayOf(result), LinearOp.EQ, 0L)))
        Long.MIN_VALUE -> {
            val coefficient = -bigIntOf(c)
            val row = if (other == result) {
                Linear(intArrayOf(result), arrayOf(BIG_ONE + coefficient), LinearOp.EQ, BIG_ZERO)
            } else {
                Linear(intArrayOf(result, other), arrayOf(BIG_ONE, coefficient), LinearOp.EQ, BIG_ZERO)
            }
            Rewrite(listOf(row))
        }
        else -> Rewrite(listOf(Linear(longArrayOf(1L, -c), intArrayOf(result, other), LinearOp.EQ, 0L)))
    }

    /** Multiplication is commutative in same-namespace operands; mixed operands and [result] are positional. */
    override fun structuralKey(): StructuralKey = when (kind) {
        Kind.INTEGER -> materializeKey(FactorKind.PRODUCT, ::buildIntegerKey)
        Kind.MIXED -> materializeKey(FactorKind.PRODUCT, ::buildMixedKey)
        Kind.REAL -> StructuralKey.of(FactorKind.PRODUCT) {
            enum(Kind.REAL)
            int(minOf(a, b))
            int(maxOf(a, b))
            int(result)
            finiteChoices?.let { choices ->
                int(choices.operand)
                int(choices.size)
                int(if (choices.hasGuards) 1 else 0)
                for (index in 0 until choices.size) {
                    long(choices.valueAt(index).toRawBits())
                    if (choices.hasGuards) int(choices.literalAt(index))
                }
            }
        }
    }

    override fun remapStructuralHash(mapping: VarRemap): Int = when (kind) {
        Kind.INTEGER -> hashRemappedKey(FactorKind.PRODUCT, mapping, ::buildIntegerKey)
        Kind.MIXED -> hashRemappedKey(FactorKind.PRODUCT, mapping, ::buildMixedKey)
        Kind.REAL -> remap(mapping).structuralKey().hashCode()
    }

    override val structuralKeyWeight: Int get() = when (kind) {
        Kind.REAL -> 3 + (finiteChoices?.let { 3 + it.size * (if (it.hasGuards) 2 else 1) } ?: 0)
        else -> super.structuralKeyWeight
    }

    private fun buildIntegerKey(sink: KeySink) {
        sink.enum(Kind.INTEGER)
        sink.intVar(result)
        sink.sortedIntVars(intArrayOf(a, b))
    }

    private fun buildMixedKey(sink: KeySink) {
        sink.enum(Kind.MIXED)
        sink.intVar(a)
        // Two products over the same integer operand but different real operands, results or envelopes
        // must not collide into a false symmetry.
        sink.realVar(b)
        sink.realVar(result)
        sink.long(realOperandLo.toRawBits())
        sink.long(realOperandHi.toRawBits())
    }

    override val variables: VarList = when (kind) {
        Kind.INTEGER -> SpanIntVars(intArrayOf(a, b, result))
        Kind.MIXED -> MixedVars(spanInts = intArrayOf(a), reals = intArrayOf(b, result))
        Kind.REAL -> finiteChoices?.takeIf { it.hasGuards }?.let { choices ->
            MixedVars(
                boolVars = IntArray(choices.size) { Lit.variable(choices.literalAt(it)) }.distinct().toIntArray(),
                reals = intArrayOf(a, b, result).distinct().toIntArray(),
            )
        } ?: RealVars(intArrayOf(a, b, result).distinct().toIntArray())
    }
}

internal class ProductChoices(val operand: Int, values: DoubleArray, guards: IntArray? = null) {
    init {
        require(values.all { it.isFinite() })
        require(guards == null || (guards.size == values.size && guards.all { it >= 0 }))
    }

    private val entries = values.indices.map { (if (values[it] == 0.0) 0.0 else values[it]) to guards?.get(it) }
        .distinct().sortedWith(compareBy({ it.first }, { it.second }))
    private val captured = DoubleArray(entries.size) { entries[it].first }
    private val literals = guards?.let { IntArray(entries.size) { checkNotNull(entries[it].second) } }

    val size: Int get() = captured.size
    val hasGuards: Boolean get() = literals != null

    fun valueAt(index: Int): Double = captured[index]
    fun literalAt(index: Int): Int = checkNotNull(literals)[index]

    fun remap(mapping: VarRemap): ProductChoices = ProductChoices(
        mapping.real(operand),
        captured,
        literals?.let { source ->
            IntArray(source.size) {
                Lit.make(mapping.bool(Lit.variable(source[it])), Lit.isPositive(source[it]))
            }
        },
    )

    fun nearest(value: Double): Double {
        if (!value.isFinite() || captured.isEmpty()) return Double.NaN
        val found = entries.binarySearch { it.first.compareTo(value) }
        if (found >= 0) return captured[found]
        val next = -found - 1
        if (next == 0) return captured.first()
        if (next == captured.size) return captured.last()
        return if (value - captured[next - 1] <= captured[next] - value) captured[next - 1] else captured[next]
    }
}
