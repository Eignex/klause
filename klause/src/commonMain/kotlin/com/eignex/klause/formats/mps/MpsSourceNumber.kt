package com.eignex.klause.formats.mps

import com.eignex.klause.formats.ParsedDecimal
import com.eignex.klause.formats.SourceNumber
import com.eignex.util.numbers.BigFraction

// A source number beside the binary64 value the public model shows for it. The projection of a sum is the sum of its
// projections, so it keeps its raw bits and may overflow while the source value stays finite. The infinity convention
// of the format does not apply to a literal bound, which a caller supplied.
internal class MpsSourceNumber private constructor(
    val source: SourceNumber,
    val double: Double,
    val literalBound: Boolean = false,
) {
    val fraction: BigFraction get() = source.toFraction()
    val sign: Int get() = source.sign

    fun plus(other: MpsSourceNumber): MpsSourceNumber = MpsSourceNumber(source + other.source, double + other.double)

    fun minus(other: MpsSourceNumber): MpsSourceNumber = MpsSourceNumber(source - other.source, double - other.double)

    fun negated(): MpsSourceNumber = MpsSourceNumber(source.negated(), -double)

    fun absolute(): MpsSourceNumber = if (sign < 0) negated() else this

    companion object {
        val ZERO: MpsSourceNumber = MpsSourceNumber(SourceNumber.ZERO, 0.0)
        val ONE: MpsSourceNumber = MpsSourceNumber(SourceNumber.ONE, 1.0)

        fun decimal(value: ParsedDecimal, projection: Double): MpsSourceNumber = when {
            value.isZero && projection.toRawBits() == 0L -> ZERO
            value.scale == 0 && value.smallIntOrNull() == 1L -> ONE
            else -> MpsSourceNumber(SourceNumber.of(value), projection)
        }

        fun bound(value: BigFraction): MpsSourceNumber =
            MpsSourceNumber(SourceNumber.of(value), value.toDouble(), literalBound = true)

        fun ieee(value: Double, literalBound: Boolean = false): MpsSourceNumber {
            require(value.isFinite()) { "MPS source number must be finite" }
            return MpsSourceNumber(SourceNumber.ofDouble(value), value, literalBound)
        }
    }
}

// A parsed bound or row side whose magnitude reaches `infiniteBound` is absent; a caller-supplied literal is kept.
internal fun MpsSourceNumber?.finiteMps(
    infiniteBound: BigFraction,
    checkpoint: (Long) -> Unit = {},
): BigFraction? = this?.let { number ->
    number.source.toFraction(checkpoint).takeIf {
        number.literalBound || if (it.signum() < 0) it > infiniteBound.negated() else it < infiniteBound
    }
}
