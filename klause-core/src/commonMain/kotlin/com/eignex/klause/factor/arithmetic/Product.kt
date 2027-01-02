package com.eignex.klause.factor.arithmetic

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorReduction
import com.eignex.klause.ir.FactorReduction.Rewrite
import com.eignex.klause.ir.FactorReduction.Unchanged
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.KeyedFactor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.RealVars
import com.eignex.klause.ir.SpanIntVars
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.structural.FactorKind
import com.eignex.klause.ir.structural.KeySink
import com.eignex.util.arrays.partitionPoint
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.unaryMinus

/** Exact `result = a * b` over integer, mixed integer-real, or real source coordinates. */
class Product private constructor(
    @InternalKlauseApi
    val aRef: Int,
    @InternalKlauseApi
    val bRef: Int,
    @InternalKlauseApi
    val resultRef: Int,
    @InternalKlauseApi
    val finiteChoices: ProductChoices?,
    @InternalKlauseApi
    val quotientTolerance: Boolean = false,
) : KeyedFactor(FactorKind.PRODUCT) {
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
    constructor(a: Int, b: Int, result: Int) : this(Term.ofIntVar(a), Term.ofIntVar(b), Term.ofIntVar(result), null)

    /** Factories for mixed and continuous products. */
    companion object {
        /** Mixed `result = intOperand * realOperand`. */
        fun mixed(intOperand: Int, realOperand: Int, result: Int): Product =
            Product(Term.ofIntVar(intOperand), Term.ofRealVar(realOperand), Term.ofRealVar(result), null)

        /** Exact continuous `result = a * b` with every coordinate in the source real namespace. */
        fun real(a: Int, b: Int, result: Int): Product =
            Product(Term.ofRealVar(a), Term.ofRealVar(b), Term.ofRealVar(result), null)

        // Continuous division `quotient = numerator / divisor` posted as `divisor * quotient = numerator`,
        // scaling its absolute feasibility slack by `min(1, |divisor|)` so tiny divisors keep quotient accuracy.
        @InternalKlauseApi
        fun realQuotient(divisor: Int, quotient: Int, numerator: Int): Product =
            Product(Term.ofRealVar(divisor), Term.ofRealVar(quotient), Term.ofRealVar(numerator), null, true)

        @InternalKlauseApi
        fun real(
            a: Int,
            b: Int,
            result: Int,
            operand: Int,
            values: DoubleArray,
            guards: IntArray? = null,
            quotientTolerance: Boolean = false,
        ): Product = Product(
            Term.ofRealVar(a), Term.ofRealVar(b), Term.ofRealVar(result),
            ProductChoices(operand, values, guards),
            quotientTolerance,
        )

        @InternalKlauseApi
        fun real(
            a: Int,
            b: Int,
            result: Int,
            choices: ProductChoices,
            quotientTolerance: Boolean = false,
        ): Product = Product(Term.ofRealVar(a), Term.ofRealVar(b), Term.ofRealVar(result), choices, quotientTolerance)
    }

    /** First operand coordinate id (integer for [Kind.INTEGER] and [Kind.MIXED], real for [Kind.REAL]). */
    val a: Int get() = Term.payload(aRef)

    /** Second operand coordinate id (integer for [Kind.INTEGER], real for [Kind.MIXED] and [Kind.REAL]). */
    val b: Int get() = Term.payload(bRef)

    /** Result coordinate id (integer for [Kind.INTEGER], real for [Kind.MIXED] and [Kind.REAL]). */
    val result: Int get() = Term.payload(resultRef)

    /** Numeric namespaces of the operands and result. */
    val kind: Kind = when {
        Term.isInt(resultRef) -> Kind.INTEGER
        Term.isInt(aRef) -> Kind.MIXED
        else -> Kind.REAL
    }

    init {
        if (kind == Kind.REAL) {
            require(a >= 0 && b >= 0 && result >= 0) { "Continuous product IDs must be nonnegative" }
            require(finiteChoices == null || finiteChoices.operand == a || finiteChoices.operand == b)
        } else {
            require(finiteChoices == null)
            require(!quotientTolerance)
        }
    }

    /** Whether all coordinates live in the integer namespace. */
    val isInteger: Boolean get() = kind == Kind.INTEGER

    /** Whether this product multiplies an integer operand by a real operand. */
    val isMixed: Boolean get() = kind == Kind.MIXED

    /** Whether all coordinates live in the real namespace. */
    val isReal: Boolean get() = kind == Kind.REAL

    /** Integer operand coordinate id of a [Kind.MIXED] product. */
    val intOperand: Int get() = a

    /** Real operand coordinate id of a [Kind.MIXED] product. */
    val realOperand: Int get() = b

    override fun remap(mapping: VarRemap): Factor = Product(
        Term.remap(aRef, mapping),
        Term.remap(bRef, mapping),
        Term.remap(resultRef, mapping),
        finiteChoices?.remap(mapping),
        quotientTolerance,
    )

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

    override val structuralKeyWeight: Int
        get() = when (kind) {
            Kind.REAL -> 4 + (finiteChoices?.let { 3 + it.size * (if (it.hasGuards) 2 else 1) } ?: 0)
            else -> super.structuralKeyWeight
        }

    @InternalKlauseApi
    override fun buildKey(sink: KeySink) {
        sink.termVar(resultRef)
        if (quotientTolerance) {
            sink.bool(true)
            sink.termVar(aRef)
            sink.termVar(bRef)
        } else {
            if (kind == Kind.REAL) sink.bool(false)
            sink.sortedTermVars(aRef, bRef)
        }
        finiteChoices?.let { choices ->
            sink.realVar(choices.operand)
            sink.int(choices.size)
            sink.bool(choices.hasGuards)
            for (index in 0 until choices.size) {
                sink.long(choices.valueAt(index).toRawBits())
                if (choices.hasGuards) sink.boolLit(choices.literalAt(index))
            }
        }
    }

    private fun realScope(): IntArray = when {
        a == b && a == result -> intArrayOf(a)
        a == b -> intArrayOf(a, result)
        result == a || result == b -> intArrayOf(a, b)
        else -> intArrayOf(a, b, result)
    }

    override val variables: VarList = when (kind) {
        Kind.INTEGER -> SpanIntVars(intArrayOf(a, b, result))
        Kind.MIXED -> MixedVars(spanInts = intArrayOf(a), reals = intArrayOf(b, result))
        Kind.REAL -> finiteChoices?.takeIf { it.hasGuards }?.let { choices ->
            MixedVars(
                boolVars = IntArray(choices.size) { Lit.variable(choices.literalAt(it)) }.distinct().toIntArray(),
                reals = realScope(),
            )
        } ?: RealVars(realScope())
    }
}

@InternalKlauseApi
class ProductChoices private constructor(
    val operand: Int,
    private val captured: DoubleArray,
    private val literals: IntArray?,
    @Suppress("UNUSED_PARAMETER") preSorted: Boolean,
) {
    private constructor(operand: Int, normalized: Pair<DoubleArray, IntArray?>) :
        this(operand, normalized.first, normalized.second, preSorted = true)

    constructor(operand: Int, values: DoubleArray, guards: IntArray? = null) :
        this(operand, normalize(values, guards))

    val size: Int get() = captured.size
    val hasGuards: Boolean get() = literals != null

    fun valueAt(index: Int): Double = captured[index]
    fun literalAt(index: Int): Int = checkNotNull(literals)[index]

    fun remap(mapping: VarRemap): ProductChoices = if (literals == null) {
        ProductChoices(mapping.real(operand), captured, null, preSorted = true)
    } else {
        ProductChoices(
            mapping.real(operand),
            captured,
            IntArray(literals.size) { mapping.lit(literals[it]) },
            preSorted = true,
        )
    }

    fun nearest(value: Double): Double {
        if (!value.isFinite() || captured.isEmpty()) return Double.NaN
        val above = partitionPoint(0, captured.size) { captured[it] < value }
        if (above == 0) return captured.first()
        if (above == captured.size) return captured.last()
        return if (value - captured[above - 1] <= captured[above] - value) captured[above - 1] else captured[above]
    }

    @InternalKlauseApi
    companion object {
        fun fromSortedDistinct(operand: Int, sortedValues: DoubleArray): ProductChoices {
            for (index in sortedValues.indices) {
                val value = sortedValues[index]
                require(value.isFinite())
                if (index > 0) require(sortedValues[index - 1] < value)
            }
            return ProductChoices(operand, sortedValues.copyOf(), null, preSorted = true)
        }

        private fun normalize(values: DoubleArray, guards: IntArray?): Pair<DoubleArray, IntArray?> {
            require(values.all { it.isFinite() })
            require(guards == null || (guards.size == values.size && guards.all { it >= 0 }))
            val entries = values.indices.map { (if (values[it] == 0.0) 0.0 else values[it]) to guards?.get(it) }
                .distinct().sortedWith(compareBy({ it.first }, { it.second }))
            val captured = DoubleArray(entries.size) { entries[it].first }
            val literals = guards?.let { IntArray(entries.size) { checkNotNull(entries[it].second) } }
            return captured to literals
        }
    }
}
