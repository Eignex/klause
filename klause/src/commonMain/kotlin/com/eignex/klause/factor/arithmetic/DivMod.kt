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

internal sealed interface DivModStorage {
    class Coordinates(
        val dividend: Int,
        val divisor: Int?,
        val constantDivisor: BigInt?,
        val quotient: Int,
        val remainder: Int,
    ) : DivModStorage {
        init {
            require((divisor != null) != (constantDivisor != null)) {
                "DivMod requires either a variable divisor or a constant divisor"
            }
        }
    }

    class WideAffine(
        val dividend: WideAffineInt,
        val divisor: BigInt,
        val quotient: WideAffineInt,
        val remainder: WideAffineInt,
    ) : DivModStorage
}

/**
 * Correlated integer quotient and remainder: `dividend = divisor * quotient + remainder`.
 * The divisor must be nonzero. Wide affine forms keep exact digit-view expressions on the factor
 * so values wider than `Long` never enter `IntDomain` or the trail.
 */
class DivMod private constructor(
    internal val storage: DivModStorage,
    /** Source rounding convention. */
    val convention: DivisionConvention,
) : Factor {
    /** Construct division by an integer source coordinate. */
    constructor(
        dividend: Int,
        divisor: Int,
        quotient: Int,
        remainder: Int,
        convention: DivisionConvention = DivisionConvention.TRUNCATING,
    ) : this(DivModStorage.Coordinates(dividend, divisor, null, quotient, remainder), convention)

    /** Construct division by an exact integer literal, including arbitrary-width constants. */
    constructor(
        dividend: Int,
        divisor: BigInt,
        quotient: Int,
        remainder: Int,
        convention: DivisionConvention = DivisionConvention.TRUNCATING,
    ) : this(DivModStorage.Coordinates(dividend, null, divisor, quotient, remainder), convention)

    internal constructor(
        dividend: WideAffineInt,
        divisor: BigInt,
        quotient: WideAffineInt,
        remainder: WideAffineInt,
        convention: DivisionConvention = DivisionConvention.EUCLIDEAN,
    ) : this(DivModStorage.WideAffine(dividend, divisor, quotient, remainder), convention)

    /** Dividend coordinate (`-1` for wide affine forms). */
    val dividend: Int get() = (storage as? DivModStorage.Coordinates)?.dividend ?: -1

    /** Divisor coordinate, absent for a literal divisor. */
    val divisor: Int? get() = (storage as? DivModStorage.Coordinates)?.divisor

    /** Exact literal divisor, absent for a variable divisor. */
    val constantDivisor: BigInt?
        get() = when (storage) {
            is DivModStorage.Coordinates -> storage.constantDivisor
            is DivModStorage.WideAffine -> storage.divisor
        }

    /** Quotient coordinate (`-1` for wide affine forms). */
    val quotient: Int get() = (storage as? DivModStorage.Coordinates)?.quotient ?: -1

    /** Remainder coordinate (`-1` for wide affine forms). */
    val remainder: Int get() = (storage as? DivModStorage.Coordinates)?.remainder ?: -1

    internal val wideDividend: WideAffineInt? get() = (storage as? DivModStorage.WideAffine)?.dividend
    internal val wideQuotient: WideAffineInt? get() = (storage as? DivModStorage.WideAffine)?.quotient
    internal val wideRemainder: WideAffineInt? get() = (storage as? DivModStorage.WideAffine)?.remainder
    internal val isWide: Boolean get() = storage is DivModStorage.WideAffine

    override val variables: VarList = IntVars(
        when (storage) {
            is DivModStorage.WideAffine -> (
                storage.dividend.coefficients.keys +
                    storage.quotient.coefficients.keys +
                    storage.remainder.coefficients.keys
                ).distinct().toIntArray()
            is DivModStorage.Coordinates -> if (storage.divisor == null) {
                intArrayOf(storage.dividend, storage.quotient, storage.remainder)
            } else {
                intArrayOf(storage.dividend, storage.divisor, storage.quotient, storage.remainder)
            }
        },
    )

    override fun remap(mapping: VarRemap): Factor = when (storage) {
        is DivModStorage.WideAffine -> DivMod(
            storage.dividend.remap(mapping),
            storage.divisor,
            storage.quotient.remap(mapping),
            storage.remainder.remap(mapping),
            convention,
        )
        is DivModStorage.Coordinates -> DivMod(
            DivModStorage.Coordinates(
                mapping.int(storage.dividend),
                storage.divisor?.let(mapping::int),
                storage.constantDivisor,
                mapping.int(storage.quotient),
                mapping.int(storage.remainder),
            ),
            convention,
        )
    }

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.DIV_MOD, ::buildKey)

    override fun remapStructuralHash(mapping: VarRemap): Int = when (storage) {
        is DivModStorage.WideAffine -> remap(mapping).structuralKey().hashCode()
        is DivModStorage.Coordinates -> hashRemappedKey(FactorKind.DIV_MOD, mapping, ::buildKey)
    }

    private fun buildKey(sink: KeySink) {
        when (storage) {
            is DivModStorage.WideAffine -> {
                sink.bool(true)
                sink.enum(convention)
                sink.constInts(storage.divisor.toString().map { it.code }.toIntArray())
                storage.dividend.buildKey(sink)
                storage.quotient.buildKey(sink)
                storage.remainder.buildKey(sink)
            }
            is DivModStorage.Coordinates -> {
                sink.bool(false)
                sink.enum(convention)
                sink.intVar(storage.dividend)
                sink.bool(storage.divisor != null)
                if (storage.divisor != null) {
                    sink.intVar(storage.divisor)
                } else {
                    sink.constInts(checkNotNull(storage.constantDivisor).toString().map { it.code }.toIntArray())
                }
                sink.intVar(storage.quotient)
                sink.intVar(storage.remainder)
            }
        }
    }

    internal fun wordOutputs(a: Long, b: Long): Pair<Long, Long>? {
        withWordOutputs(a, b) { quotient, remainder -> return quotient to remainder }
        return null
    }

    internal inline fun withWordOutputs(a: Long, b: Long, consume: (Long, Long) -> Unit) {
        if (b == 0L || (a == Long.MIN_VALUE && b == -1L)) return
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
        consume(quotient, remainder)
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
