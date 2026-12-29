package com.eignex.klause.formats.smtlib

import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr
import com.eignex.util.numbers.toLong

internal const val BV_WORD_SHIFT = 6
internal const val BV_WORD_MASK = Long.SIZE_BITS - 1
private const val BV_MAX_SPLIT_STACK = Int.SIZE_BITS

internal fun smtBitVectorNumeralFitsWidth(digits: String, width: Int): Boolean {
    val small = digits.toULongOrNull()
    return if (small != null) {
        ULong.SIZE_BITS - small.countLeadingZeroBits() <= width
    } else {
        parseBigInt(digits).magnitudeBitLength() <= width
    }
}

internal fun smtBitVectorMagnitudeWords(digits: String, width: Int, poll: () -> Unit): LongArray? {
    val small = digits.toULongOrNull()
    if (small != null) {
        val bitLength = ULong.SIZE_BITS - small.countLeadingZeroBits()
        return when {
            bitLength > width -> null
            small == 0uL -> LongArray(0)
            else -> longArrayOf(small.toLong())
        }
    }
    val value = parseBigInt(digits)
    return if (value.magnitudeBitLength() > width) null else unpackBigIntMagnitudeWords(value, poll)
}

internal fun unpackBigIntMagnitudeWords(value: BigInt, poll: () -> Unit): LongArray {
    val bitLength = value.magnitudeBitLength()
    if (bitLength == 0) return LongArray(0)
    val wordCount = (bitLength + BV_WORD_MASK) ushr BV_WORD_SHIFT
    return when (wordCount) {
        1 -> {
            poll()
            longArrayOf(value.toLong())
        }
        2 -> {
            poll()
            longArrayOf(value.toLong(), (value shr Long.SIZE_BITS).toLong())
        }
        else -> unpackWideMagnitudeWords(value, wordCount, poll)
    }
}

private fun unpackWideMagnitudeWords(value: BigInt, wordCount: Int, poll: () -> Unit): LongArray {
    val words = LongArray(wordCount)
    val stackValues = arrayOfNulls<BigInt>(BV_MAX_SPLIT_STACK)
    val stackOffsets = IntArray(BV_MAX_SPLIT_STACK)
    val stackCounts = IntArray(BV_MAX_SPLIT_STACK)
    var top = 0
    stackValues[top] = value
    stackOffsets[top] = 0
    stackCounts[top] = wordCount
    top++
    while (top > 0) {
        poll()
        top--
        val cur = stackValues[top]!!
        stackValues[top] = null
        val offset = stackOffsets[top]
        val count = stackCounts[top]
        if (cur.isZero()) continue
        if (count == 1) {
            words[offset] = cur.toLong()
            continue
        }
        if (count == 2) {
            words[offset] = cur.toLong()
            words[offset + 1] = (cur shr Long.SIZE_BITS).toLong()
            continue
        }
        val lowWords = count ushr 1
        val highWords = count - lowWords
        val shift = lowWords shl BV_WORD_SHIFT
        val high = cur shr shift
        val low = if (high.isZero()) cur else cur - (high shl shift)
        stackValues[top] = high
        stackOffsets[top] = offset + lowWords
        stackCounts[top] = highWords
        top++
        stackValues[top] = low
        stackOffsets[top] = offset
        stackCounts[top] = lowWords
        top++
    }
    return words
}

internal fun packBigIntMagnitudeWords(words: LongArray, wordCount: Int, poll: () -> Unit): BigInt {
    if (wordCount <= 0) return BIG_ZERO
    if (wordCount == 1) {
        poll()
        return bigIntOf(words[0].toULong())
    }
    val chunks = Array(wordCount) { index ->
        poll()
        bigIntOf(words[index].toULong())
    }
    var len = wordCount
    var shift = Long.SIZE_BITS
    while (len > 1) {
        val nextLen = (len + 1) ushr 1
        for (i in 0 until nextLen) {
            poll()
            val lo = chunks[i shl 1]
            val hiIdx = (i shl 1) + 1
            chunks[i] = if (hiIdx < len) {
                val hi = chunks[hiIdx]
                if (hi.isZero()) lo else lo + (hi shl shift)
            } else {
                lo
            }
        }
        len = nextLen
        if (len > 1) shift = shift shl 1
    }
    return chunks[0]
}

internal fun smtBitVectorWordBit(words: LongArray, bitIndex: Int): Boolean {
    val wordIdx = bitIndex ushr BV_WORD_SHIFT
    return wordIdx < words.size && ((words[wordIdx] ushr (bitIndex and BV_WORD_MASK)) and 1L) != 0L
}

// The numeral as a word of [width] bits, the most significant bit first, or null when it does not fit.
internal fun smtBitVectorNumeralBits(digits: String, width: Int, poll: () -> Unit): String? {
    val words = smtBitVectorMagnitudeWords(digits, width, poll) ?: return null
    // Grows with the digits it holds, so that a stop ends a very wide word before its storage exists.
    return buildString {
        for (bit in width - 1 downTo 0) {
            poll()
            append(if (smtBitVectorWordBit(words, bit)) '1' else '0')
        }
    }
}

internal inline fun smtHexadecimalBits(digits: String, poll: () -> Unit): String = buildString {
    for (digit in digits) {
        poll()
        append(digit.digitToInt(radix = 16).toString(radix = 2).padStart(4, '0'))
    }
}
