package com.eignex.klause.factor.arithmetic

import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.VarRemap
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.plus

internal class ExactLinearKeyTerms(
    private val references: IntArray,
    private val coefficient: (Int) -> BigInt,
) {
    private val coefficientDigits = Array(references.size) { exactLinearKeyDigits(coefficient(it)) }

    fun emit(sink: KeySink, mapping: VarRemap?) {
        if (mapping == null) {
            sink.int(references.size)
            for (index in references.indices) {
                val reference = references[index]
                sink.bool(Term.isReal(reference))
                sink.int(reference shr 2)
                sink.constInts(coefficientDigits[index])
            }
        } else {
            emitMapped(sink, mapping)
        }
    }

    // Colour images can exceed the tagged reference range and can identify columns.
    private fun emitMapped(sink: KeySink, mapping: VarRemap) {
        val size = references.size
        val order = LongArray(size) { index ->
            val reference = references[index]
            val real = Term.isReal(reference)
            val id = reference shr 2
            val image = if (real) mapping.real(id) else mapping.int(id)
            // Bit 62 holds the namespace and bits 30..61 the image offset to unsigned, so ascending keys
            // are (real, image) order. The low 30 bits carry the term index.
            val coordinate = (if (real) 1L shl 32 else 0L) or (image.toLong() - Int.MIN_VALUE)
            (coordinate shl TERM_INDEX_BITS) or index.toLong()
        }
        order.sort()
        val kept = LongArray(size)
        val digits = arrayOfNulls<IntArray>(size)
        var keptCount = 0
        var start = 0
        while (start < size) {
            val coordinate = order[start] ushr TERM_INDEX_BITS
            var end = start + 1
            while (end < size && order[end] ushr TERM_INDEX_BITS == coordinate) end++
            val first = (order[start] and TERM_INDEX_MASK).toInt()
            if (end == start + 1) {
                kept[keptCount] = coordinate
                digits[keptCount++] = coefficientDigits[first]
            } else {
                var sum = coefficient(first)
                for (k in start + 1 until end) sum += coefficient((order[k] and TERM_INDEX_MASK).toInt())
                if (sum != BIG_ZERO) {
                    kept[keptCount] = coordinate
                    digits[keptCount++] = exactLinearKeyDigits(sum)
                }
            }
            start = end
        }
        sink.int(keptCount)
        for (index in 0 until keptCount) {
            val coordinate = kept[index]
            sink.bool(coordinate ushr 32 == 1L)
            sink.int(((coordinate and 0xFFFF_FFFFL) + Int.MIN_VALUE).toInt())
            sink.constInts(checkNotNull(digits[index]))
        }
    }

    private companion object {
        const val TERM_INDEX_BITS = 30
        const val TERM_INDEX_MASK = (1L shl TERM_INDEX_BITS) - 1
    }
}

internal fun exactLinearKeyDigits(value: BigInt): IntArray = value.toString().let { text ->
    IntArray(text.length) { text[it].code }
}
