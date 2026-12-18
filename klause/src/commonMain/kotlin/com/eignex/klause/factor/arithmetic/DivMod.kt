package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.IntVars
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarList
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times

/** The quotient rounding and remainder sign of an integer division relation. */
enum class DivisionConvention {
    /** Quotient rounds toward zero; a nonzero remainder has the dividend's sign. */
    TRUNCATING,

    /** Remainder is nonnegative and smaller than the divisor's magnitude. */
    EUCLIDEAN,
}

internal class DivModExpression(coefficients: Map<Int, BigInt>, val constant: BigInt) {
    val coefficients: Map<Int, BigInt> = coefficients.toMap()

    fun evaluate(value: (Int) -> Long): BigInt = coefficients.entries.fold(constant) { sum, (variable, coefficient) ->
        sum + coefficient * bigIntOf(value(variable))
    }

    fun remap(mapping: VarRemap): DivModExpression {
        val terms = LinkedHashMap<Int, BigInt>()
        for ((variable, coefficient) in coefficients) {
            val mapped = mapping.int(variable)
            terms[mapped] = (terms[mapped] ?: BIG_ZERO) + coefficient
        }
        return DivModExpression(terms, constant)
    }
}

/**
 * Correlated integer quotient and remainder: `dividend = divisor * quotient + remainder`.
 * The divisor must be nonzero. Arithmetic is exact, including a quotient beyond a signed word;
 * a finite consumer rejects that quotient when its declared output cannot hold it.
 * Wide affine forms keep exact digit-view expressions on the factor so values wider than `Long`
 * never enter `IntDomain` or the trail. Repeated variable roles remain simultaneous equalities
 * after remapping.
 */
class DivMod private constructor(
    /** Dividend coordinate (`-1` for wide affine forms). */
    val dividend: Int,
    /** Divisor coordinate, absent for a literal divisor. */
    val divisor: Int?,
    /** Exact literal divisor, absent for a variable divisor. */
    val constantDivisor: BigInt?,
    /** Quotient coordinate (`-1` for wide affine forms). */
    val quotient: Int,
    /** Remainder coordinate (`-1` for wide affine forms). */
    val remainder: Int,
    /** Source rounding convention. */
    val convention: DivisionConvention,
    internal val wideDividend: DivModExpression?,
    internal val wideQuotient: DivModExpression?,
    internal val wideRemainder: DivModExpression?,
) : Factor {
    /** Construct division by an integer source coordinate. */
    constructor(
        dividend: Int,
        divisor: Int,
        quotient: Int,
        remainder: Int,
        convention: DivisionConvention = DivisionConvention.TRUNCATING,
    ) : this(dividend, divisor, null, quotient, remainder, convention, null, null, null)

    /** Construct division by an exact integer literal, including arbitrary-width constants. */
    constructor(
        dividend: Int,
        divisor: BigInt,
        quotient: Int,
        remainder: Int,
        convention: DivisionConvention = DivisionConvention.TRUNCATING,
    ) : this(dividend, null, divisor, quotient, remainder, convention, null, null, null)

    internal constructor(
        dividend: DivModExpression,
        divisor: BigInt,
        quotient: DivModExpression,
        remainder: DivModExpression,
        convention: DivisionConvention = DivisionConvention.EUCLIDEAN,
    ) : this(-1, null, divisor, -1, -1, convention, dividend, quotient, remainder)

    internal val isWide: Boolean get() = wideDividend != null

    override val variables: VarList = if (wideDividend != null) {
        IntVars(
            (wideDividend.coefficients.keys + checkNotNull(wideQuotient).coefficients.keys +
                checkNotNull(wideRemainder).coefficients.keys).distinct().toIntArray(),
        )
    } else {
        IntVars(
            if (divisor == null) intArrayOf(dividend, quotient, remainder)
            else intArrayOf(dividend, divisor, quotient, remainder),
        )
    }

    override fun remap(mapping: VarRemap): Factor = if (wideDividend != null) {
        DivMod(
            wideDividend.remap(mapping),
            checkNotNull(constantDivisor),
            checkNotNull(wideQuotient).remap(mapping),
            checkNotNull(wideRemainder).remap(mapping),
            convention,
        )
    } else {
        DivMod(
            mapping.int(dividend),
            divisor?.let(mapping::int),
            constantDivisor,
            mapping.int(quotient),
            mapping.int(remainder),
            convention,
            null,
            null,
            null,
        )
    }

    override fun structuralKey(): StructuralKey = if (wideDividend != null) {
        StructuralKey.of(FactorKind.DIV_MOD) {
            bool(true)
            enum(convention)
            fun words(value: BigInt) = ints(value.toString().map { it.code }.toIntArray())
            words(checkNotNull(constantDivisor))
            for (expression in listOf(wideDividend, checkNotNull(wideQuotient), checkNotNull(wideRemainder))) {
                words(expression.constant)
                int(expression.coefficients.size)
                for ((variable, coefficient) in expression.coefficients.entries.sortedBy { it.key }) {
                    int(variable)
                    words(coefficient)
                }
            }
        }
    } else {
        materializeKey(FactorKind.DIV_MOD, ::buildKey)
    }

    override fun remapStructuralHash(mapping: VarRemap): Int = if (wideDividend != null) {
        remap(mapping).structuralKey().hashCode()
    } else {
        hashRemappedKey(FactorKind.DIV_MOD, mapping, ::buildKey)
    }

    private fun buildKey(sink: KeySink) {
        sink.bool(false)
        sink.enum(convention)
        sink.intVar(dividend)
        sink.bool(divisor != null)
        if (divisor != null) sink.intVar(divisor)
        else sink.constInts(checkNotNull(constantDivisor).toString().map { it.code }.toIntArray())
        sink.intVar(quotient)
        sink.intVar(remainder)
    }

    internal fun wordOutputs(a: Long, b: Long): Pair<Long, Long>? {
        if (b == 0L || (a == Long.MIN_VALUE && b == -1L)) return null
        var quotient = a / b
        var remainder = a % b
        if (convention == DivisionConvention.EUCLIDEAN && remainder < 0L) {
            if (b > 0L) {
                quotient--
                remainder += b
            } else {
                quotient++
                remainder -= b
            }
        }
        return quotient to remainder
    }

    internal fun outputs(a: BigInt, b: BigInt): Pair<BigInt, BigInt>? = integerDivMod(a, b, convention)
}

internal fun integerDivMod(a: BigInt, b: BigInt, convention: DivisionConvention): Pair<BigInt, BigInt>? {
    if (b.isZero()) return null
    var q = a / b
    var r = a - b * q
    if (convention == DivisionConvention.EUCLIDEAN && r < BIG_ZERO) {
        q -= bigIntOf(b.signum())
        r += b.abs()
    }
    return q to r
}
