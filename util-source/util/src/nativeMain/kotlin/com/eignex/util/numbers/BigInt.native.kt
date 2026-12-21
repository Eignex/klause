@file:Suppress("UndocumentedPublicFunction", "UndocumentedPublicProperty")

package com.eignex.util.numbers

/**
 * Signed magnitude with the first 64 bits stored directly. Larger values own a normalized,
 * little-endian array of unsigned 32-bit words. Negation shares the immutable magnitude.
 */
actual class BigInt internal constructor(
    internal val sign: Int,
    internal val low: ULong,
    private val wide: IntArray? = null,
) {
    internal val small: Boolean get() = wide == null
    internal val size: Int get() = wide?.size ?: if (low <= WORD_MASK) 1 else 2

    internal fun word(index: Int): ULong = when {
        wide != null -> wide[index].unsigned()
        index == 0 -> low and WORD_MASK
        else -> low shr WORD_BITS
    }

    internal fun withSign(newSign: Int): BigInt =
        if (sign == newSign || sign == 0) this else BigInt(newSign, low, wide)

    override fun equals(other: Any?): Boolean = this === other ||
        (other is BigInt && sign == other.sign && low == other.low && wide.contentEquals(other.wide))

    override fun hashCode(): Int = sign * (wide?.contentHashCode() ?: low.hashCode())

    override fun toString(): String = when {
        small -> if (sign < 0) "-$low" else low.toString()
        else -> decimalString()
    }
}

internal const val WORD_BITS = Int.SIZE_BITS
internal const val WORD_MASK = 0xffff_ffffuL
internal fun Int.unsigned(): ULong = toUInt().toULong()

actual val BIG_ZERO = BigInt(0, 0uL)
actual val BIG_ONE = BigInt(1, 1uL)
actual val BIG_TWO = BigInt(1, 2uL)
actual val BIG_TEN = BigInt(1, 10uL)
private val negativeOne = BigInt(-1, 1uL)

internal fun signed(sign: Int, magnitude: ULong): BigInt = when {
    magnitude == 0uL -> BIG_ZERO
    magnitude == 1uL -> if (sign > 0) BIG_ONE else negativeOne
    else -> BigInt(sign, magnitude)
}

// Takes ownership. No operation may mutate a published word array.
internal fun signed(sign: Int, words: IntArray): BigInt {
    var size = words.size
    while (size > 0 && words[size - 1] == 0) size--
    if (size == 0) return BIG_ZERO
    if (size == 1) return signed(sign, words[0].unsigned())
    val low = (words[1].unsigned() shl WORD_BITS) or words[0].unsigned()
    if (size == 2) return signed(sign, low)
    return BigInt(sign, low, if (size == words.size) words else words.copyOf(size))
}

actual fun bigIntOf(value: Long): BigInt =
    if (value < 0) signed(-1, 0uL - value.toULong()) else signed(1, value.toULong())

actual fun bigIntOf(value: Int): BigInt = bigIntOf(value.toLong())
actual fun bigIntOf(value: ULong): BigInt = signed(1, value)

actual fun BigInt.signum(): Int = sign
actual fun BigInt.isZero(): Boolean = sign == 0
actual fun BigInt.abs(): BigInt = withSign(1)
actual fun BigInt.negate(): BigInt = withSign(-sign)
actual operator fun BigInt.unaryMinus(): BigInt = negate()

internal fun BigInt.compareMagnitude(other: BigInt): Int {
    if (small && other.small) return low.compareTo(other.low)
    if (size != other.size) return size.compareTo(other.size)
    for (i in size - 1 downTo 0) {
        val cmp = word(i).compareTo(other.word(i))
        if (cmp != 0) return cmp
    }
    return 0
}

actual operator fun BigInt.compareTo(other: BigInt): Int =
    if (sign != other.sign) sign.compareTo(other.sign) else sign * compareMagnitude(other)

actual operator fun BigInt.plus(other: BigInt): BigInt = combine(other, other.sign)
actual operator fun BigInt.minus(other: BigInt): BigInt = combine(other, -other.sign)

private fun BigInt.combine(other: BigInt, otherSign: Int): BigInt {
    if (otherSign == 0) return this
    if (sign == 0) return other.withSign(otherSign)
    if (sign == otherSign) {
        if (small && other.small && low + other.low >= low) return signed(sign, low + other.low)
        val result = IntArray(maxOf(size, other.size) + 1)
        var carry = 0uL
        for (i in 0 until result.lastIndex) {
            if (i < size) carry += word(i)
            if (i < other.size) carry += other.word(i)
            result[i] = carry.toInt()
            carry = carry shr WORD_BITS
        }
        result[result.lastIndex] = carry.toInt()
        return signed(sign, result)
    }
    val cmp = compareMagnitude(other)
    return when {
        cmp > 0 -> subtractMagnitude(other, sign)
        cmp < 0 -> other.subtractMagnitude(this, otherSign)
        else -> BIG_ZERO
    }
}

private fun BigInt.subtractMagnitude(other: BigInt, resultSign: Int): BigInt {
    if (small) return signed(resultSign, low - other.low)
    val result = IntArray(size)
    var borrow = 0L
    for (i in result.indices) {
        val digit = word(i).toLong() + borrow - if (i < other.size) other.word(i).toLong() else 0L
        result[i] = digit.toInt()
        borrow = digit shr WORD_BITS
    }
    return signed(resultSign, result)
}

actual operator fun BigInt.times(other: BigInt): BigInt {
    val resultSign = sign * other.sign
    if (resultSign == 0) return BIG_ZERO
    if (small && low == 1uL) return other.withSign(resultSign)
    if (other.small && other.low == 1uL) return withSign(resultSign)
    if (small && other.small && low <= ULong.MAX_VALUE / other.low) return signed(resultSign, low * other.low)
    val result = IntArray(size + other.size)
    for (i in 0 until size) {
        val digit = word(i)
        var carry = 0uL
        // (base - 1)^2 + 2 * (base - 1) fits exactly in an unsigned double word.
        for (j in 0 until other.size) {
            carry += digit * other.word(j) + result[i + j].unsigned()
            result[i + j] = carry.toInt()
            carry = carry shr WORD_BITS
        }
        result[i + other.size] = carry.toInt()
    }
    return signed(resultSign, result)
}

actual fun BigInt.magnitudeBitLength(): Int =
    if (small) Long.SIZE_BITS - low.countLeadingZeroBits()
    else size * WORD_BITS - word(size - 1).toInt().countLeadingZeroBits()

actual infix fun BigInt.shl(places: Int): BigInt {
    require(places >= 0)
    if (places == 0 || sign == 0) return this
    if (small && places <= low.countLeadingZeroBits()) return signed(sign, low shl places)
    if (places > Int.MAX_VALUE - magnitudeBitLength()) throw ArithmeticException("BigInt too large")
    val offset = places / WORD_BITS
    val bits = places % WORD_BITS
    val result = IntArray(size + offset + 1)
    var carry = 0uL
    for (i in 0 until size) {
        val digit = (word(i) shl bits) or carry
        result[offset + i] = digit.toInt()
        carry = digit shr WORD_BITS
    }
    result[result.lastIndex] = carry.toInt()
    return signed(sign, result)
}

actual infix fun BigInt.shr(places: Int): BigInt {
    require(places >= 0)
    if (places == 0 || sign == 0) return this
    if (places >= magnitudeBitLength()) return BIG_ZERO
    if (small) return signed(sign, low shr places)
    val offset = places / WORD_BITS
    val bits = places % WORD_BITS
    val result = IntArray(size - offset)
    var carry = 0uL
    for (i in result.lastIndex downTo 0) {
        val digit = word(i + offset)
        result[i] = ((digit shr bits) or carry).toInt()
        carry = digit shl (WORD_BITS - bits)
    }
    return signed(sign, result)
}

actual fun BigInt.fitsLong(): Boolean = small &&
    (low <= Long.MAX_VALUE.toULong() || (sign < 0 && low == 1uL shl 63))

actual fun BigInt.toLong(): Long = if (sign < 0) (0uL - low).toLong() else low.toLong()

actual fun BigInt.toLongExact(): Long {
    if (!fitsLong()) throw ArithmeticException("BigInt out of Long range")
    return toLong()
}
