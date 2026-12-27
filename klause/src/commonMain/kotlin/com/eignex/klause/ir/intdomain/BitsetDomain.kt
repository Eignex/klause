package com.eignex.klause.ir.intdomain

import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntConsumer
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.defaultDomainStorageSettings
import com.eignex.util.collections.storage.PackedBits

// Bit `(value - bitsetLo)` is set iff value is present within `[min..max]`. Domains whose span fits in a single
// 64-bit word store it inline in `word0` (`bitset == null`) to avoid array allocations on every prune. Multi-word
// instances share an immutable `bitset` across bound tightenings by narrowing `[min..max]` without copying.
internal class BitsetDomain private constructor(
    override val min: Long,
    override val max: Long,
    private val word0: Long,
    private val bitset: LongArray?,
    private val bitsetLo: Long,
    override val size: Int,
    storage: DomainStorageSettings,
) : AbstractIntDomain(storage),
    IntSpan {

    internal constructor(
        min: Long,
        max: Long,
        bitset: LongArray,
        bitsetLo: Long,
        storage: DomainStorageSettings = defaultDomainStorageSettings,
    ) : this(
        min = min,
        max = max,
        word0 = if (bitset.size == 1) {
            maskSingleWord(bitset[0], (min - bitsetLo).toInt(), (max - bitsetLo).toInt())
        } else {
            0L
        },
        bitset = if (bitset.size == 1) null else bitset,
        bitsetLo = bitsetLo,
        size = if (bitset.size == 1) {
            maskSingleWord(bitset[0], (min - bitsetLo).toInt(), (max - bitsetLo).toInt()).countOneBits()
        } else {
            countBitsInRange(bitset, (min - bitsetLo).toInt(), (max - bitsetLo).toInt())
        },
        storage = storage,
    )

    override fun withStorage(settings: DomainStorageSettings): IntDomain =
        if (storage == settings) this else BitsetDomain(min, max, word0, bitset, bitsetLo, size, settings)

    val storedWordCount: Int get() = bitset?.size ?: 1

    init {
        require(min <= max) { "Empty domain: $min..$max" }
        // The endpoints must be members; a violation means a caller built the bit array wrong (e.g. a span
        // overflow), and catching it at construction names the culprit.
        check(bitSet((min - bitsetLo).toInt())) { "min $min is not a member (lo=$bitsetLo)" }
        check(bitSet((max - bitsetLo).toInt())) { "max $max is not a member (lo=$bitsetLo)" }
    }

    private fun bitSet(bit: Int): Boolean {
        val arr = bitset
        return if (arr == null) ((word0 ushr bit) and 1L) != 0L else PackedBits.has(arr, bit)
    }

    override fun spanOrNull(maxValues: Long): IntSpan? = if (size.toLong() <= maxValues) this else null

    override fun contains(value: Long): Boolean {
        if (value !in min..max) return false
        val bit = (value - bitsetLo).toInt()
        val arr = bitset
        return if (arr == null) ((word0 ushr bit) and 1L) != 0L else PackedBits.has(arr, bit)
    }

    override fun valueAt(i: Int): Long {
        val arr = bitset
        if (arr == null) {
            if (i !in 0 until size) error("valueAt($i) out of range; size=$size")
            var temp = word0
            var n = i
            while (n > 0) {
                temp = temp and (temp - 1L)
                n--
            }
            return bitsetLo + temp.countTrailingZeroBits()
        }
        var remaining = i
        val minBit = (min - bitsetLo).toInt()
        val maxBit = (max - bitsetLo).toInt()
        val firstWord = minBit ushr 6
        val lastWord = maxBit ushr 6
        for (w in firstWord..lastWord) {
            val word = maskedWord(arr, w, firstWord, lastWord, minBit, maxBit)
            val cnt = word.countOneBits()
            if (remaining < cnt) {
                var temp = word
                var n = remaining
                while (n > 0) {
                    temp = temp and (temp - 1L)
                    n--
                }
                return bitsetLo + (w shl 6) + temp.countTrailingZeroBits()
            }
            remaining -= cnt
        }
        error("valueAt($i) out of range; size=$size")
    }

    override fun lower(value: Long): Long {
        if (value > max) return max
        val cand = value - 1
        if (contains(cand)) return cand
        val candBit = (cand - bitsetLo).toInt()
        val arr = bitset
        if (arr == null) {
            val masked = word0 and highMask(candBit)
            return bitsetLo + (63 - masked.countLeadingZeroBits())
        }
        return bitsetLo + prevSetBit(arr, candBit, (min - bitsetLo).toInt())
    }

    override fun higher(value: Long): Long {
        if (value < min) return min
        val cand = value + 1
        if (contains(cand)) return cand
        val candBit = (cand - bitsetLo).toInt()
        val arr = bitset
        if (arr == null) {
            val masked = word0 and (-1L shl candBit)
            return bitsetLo + masked.countTrailingZeroBits()
        }
        return bitsetLo + nextSetBit(arr, candBit, (max - bitsetLo).toInt())
    }

    override fun excludeValue(value: Long): IntDomain {
        if (!contains(value)) return this
        val newSize = size - 1
        check(newSize > 0) { "Empty domain after excludeValue($value)" }
        val arr = bitset
        if (arr == null) {
            val newWord = word0 and (1L shl (value - bitsetLo).toInt()).inv()
            val newMin = if (value == min) bitsetLo + newWord.countTrailingZeroBits() else min
            val newMax = if (value == max) bitsetLo + (63 - newWord.countLeadingZeroBits()) else max
            if (newSize.toLong() == newMax - newMin + 1L) return ContiguousDomain(newMin, newMax, storage)
            return BitsetDomain(newMin, newMax, newWord, null, bitsetLo, newSize, storage)
        }
        val minBit = (min - bitsetLo).toInt()
        val maxBit = (max - bitsetLo).toInt()
        // Edge exclusions narrow the active window without copying the backing array.
        if (value == min) {
            val firstSet = nextSetBit(arr, minBit + 1, maxBit)
            check(firstSet >= 0) { "Empty domain after excludeValue($value)" }
            return fromSlice(bitsetLo + firstSet, max, arr, bitsetLo, newSize, storage)
        }
        if (value == max) {
            val lastSet = prevSetBit(arr, maxBit - 1, minBit)
            check(lastSet >= 0) { "Empty domain after excludeValue($value)" }
            return fromSlice(min, bitsetLo + lastSet, arr, bitsetLo, newSize, storage)
        }
        val firstWord = minBit ushr 6
        val lastWord = maxBit ushr 6
        val newBitsetLo = bitsetLo + (firstWord.toLong() shl 6)
        val newBits = copyMaskedSlice(arr, firstWord, lastWord, minBit, maxBit)
        PackedBits.clear(newBits, (value - newBitsetLo).toInt())
        return fromSlice(min, max, newBits, newBitsetLo, newSize, storage)
    }

    override fun excludeValues(values: LongArray): IntDomain? {
        if (values.isEmpty()) return this
        val arr = bitset
        if (arr == null) {
            var mask = word0
            for (v in values) {
                if (v < min) continue
                if (v > max) break
                mask = mask and (1L shl (v - bitsetLo).toInt()).inv()
            }
            if (mask == word0) return this
            if (mask == 0L) return null
            val newMin = bitsetLo + mask.countTrailingZeroBits()
            val newMax = bitsetLo + (63 - mask.countLeadingZeroBits())
            val newSize = mask.countOneBits()
            if (newSize.toLong() == newMax - newMin + 1L) return ContiguousDomain(newMin, newMax, storage)
            return BitsetDomain(newMin, newMax, mask, null, bitsetLo, newSize, storage)
        }
        var firstHit = -1
        for (i in values.indices) {
            val v = values[i]
            if (v < min) continue
            if (v > max) break
            if (PackedBits.has(arr, (v - bitsetLo).toInt())) {
                firstHit = i
                break
            }
        }
        if (firstHit < 0) return this
        val minBit = (min - bitsetLo).toInt()
        val maxBit = (max - bitsetLo).toInt()
        val firstWord = minBit ushr 6
        val lastWord = maxBit ushr 6
        val newBitsetLo = bitsetLo + (firstWord.toLong() shl 6)
        val newBits = copyMaskedSlice(arr, firstWord, lastWord, minBit, maxBit)
        var newSize = size
        for (i in firstHit until values.size) {
            val v = values[i]
            if (v > max) break
            val bit = (v - newBitsetLo).toInt()
            if (PackedBits.has(newBits, bit)) {
                PackedBits.clear(newBits, bit)
                newSize--
            }
        }
        if (newSize == 0) return null
        val firstSet = PackedBits.firstSet(newBits)
        val lastSet = PackedBits.lastSet(newBits)
        return fromSlice(newBitsetLo + firstSet, newBitsetLo + lastSet, newBits, newBitsetLo, newSize, storage)
    }

    override fun withMinAtLeast(newMin: Long): IntDomain {
        if (newMin <= min) return this
        check(newMin <= max) { "withMinAtLeast($newMin) empties domain [$min..$max]" }
        val reqBit = (newMin - bitsetLo).toInt()
        val arr = bitset
        if (arr == null) {
            val newWord = word0 and (-1L shl reqBit)
            check(newWord != 0L) { "withMinAtLeast($newMin) emptied bitset domain" }
            val m = bitsetLo + newWord.countTrailingZeroBits()
            val newSize = newWord.countOneBits()
            if (newSize.toLong() == max - m + 1L) return ContiguousDomain(m, max, storage)
            return BitsetDomain(m, max, newWord, null, bitsetLo, newSize, storage)
        }
        val minBit = (min - bitsetLo).toInt()
        val maxBit = (max - bitsetLo).toInt()
        val firstSet = nextSetBit(arr, reqBit, maxBit)
        check(firstSet >= 0) { "withMinAtLeast($newMin) emptied bitset domain" }
        val m = bitsetLo + firstSet
        check(m <= max) { "withMinAtLeast($newMin): only zero bits remained" }
        val removed = countBitsInRange(arr, minBit, firstSet - 1)
        return fromSlice(m, max, arr, bitsetLo, size - removed, storage)
    }

    override fun withMaxAtMost(newMax: Long): IntDomain {
        if (newMax >= max) return this
        check(newMax >= min) { "withMaxAtMost($newMax) empties domain [$min..$max]" }
        val reqBit = (newMax - bitsetLo).toInt()
        val arr = bitset
        if (arr == null) {
            val newWord = word0 and highMask(reqBit)
            check(newWord != 0L) { "withMaxAtMost($newMax) emptied bitset domain" }
            val m = bitsetLo + (63 - newWord.countLeadingZeroBits())
            val newSize = newWord.countOneBits()
            if (newSize.toLong() == m - min + 1L) return ContiguousDomain(min, m, storage)
            return BitsetDomain(min, m, newWord, null, bitsetLo, newSize, storage)
        }
        val minBit = (min - bitsetLo).toInt()
        val maxBit = (max - bitsetLo).toInt()
        val lastSet = prevSetBit(arr, reqBit, minBit)
        check(lastSet >= 0) { "withMaxAtMost($newMax) emptied bitset domain" }
        val m = bitsetLo + lastSet
        check(m >= min) { "withMaxAtMost($newMax): only zero bits remained" }
        val removed = countBitsInRange(arr, lastSet + 1, maxBit)
        return fromSlice(min, m, arr, bitsetLo, size - removed, storage)
    }

    override fun includeInteriorValue(value: Long): IntDomain {
        require(value > min && value < max) { "includeInteriorValue($value) outside ($min, $max)" }
        if (contains(value)) return this
        val newSize = size + 1
        if (newSize.toLong() == max - min + 1L) return ContiguousDomain(min, max, storage)
        val arr = bitset
        if (arr == null) {
            val newWord = word0 or (1L shl (value - bitsetLo).toInt())
            return BitsetDomain(min, max, newWord, null, bitsetLo, newSize, storage)
        }
        val minBit = (min - bitsetLo).toInt()
        val maxBit = (max - bitsetLo).toInt()
        val firstWord = minBit ushr 6
        val lastWord = maxBit ushr 6
        val newBitsetLo = bitsetLo + (firstWord.toLong() shl 6)
        val newBits = copyMaskedSlice(arr, firstWord, lastWord, minBit, maxBit)
        PackedBits.set(newBits, (value - newBitsetLo).toInt())
        return BitsetDomain(min, max, 0L, newBits, newBitsetLo, newSize, storage)
    }

    override fun forEach(action: IntConsumer) = walkValues { action.accept(it) }

    override fun forEachRun(action: RunConsumer) {
        val arr = bitset
        if (arr == null) {
            emitWordRuns(word0, bitsetLo, action)
            return
        }
        val minBit = (min - bitsetLo).toInt()
        val maxBit = (max - bitsetLo).toInt()
        val firstWord = minBit ushr 6
        val lastWord = maxBit ushr 6
        var hasRun = false
        var runLo = 0L
        var runHi = 0L
        for (w in firstWord..lastWord) {
            var word = maskedWord(arr, w, firstWord, lastWord, minBit, maxBit)
            if (word == 0L) continue
            val base = bitsetLo + (w.toLong() shl 6)
            while (word != 0L) {
                val lo = word.countTrailingZeroBits()
                val inv = (word ushr lo).inv()
                val len = if (inv == 0L) 64 - lo else inv.countTrailingZeroBits()
                val segLo = base + lo
                val segHi = segLo + len - 1L
                word = if (lo + len == 64) 0L else word and (-1L shl (lo + len))
                if (hasRun && runHi + 1L == segLo) {
                    runHi = segHi
                } else {
                    if (hasRun) action.accept(runLo, runHi)
                    runLo = segLo
                    runHi = segHi
                    hasRun = true
                }
            }
        }
        if (hasRun) action.accept(runLo, runHi)
    }

    private fun emitWordRuns(initialWord: Long, base: Long, action: RunConsumer) {
        var word = initialWord
        while (word != 0L) {
            val lo = word.countTrailingZeroBits()
            val inv = (word ushr lo).inv()
            val len = if (inv == 0L) 64 - lo else inv.countTrailingZeroBits()
            val segLo = base + lo
            action.accept(segLo, segLo + len - 1L)
            word = if (lo + len == 64) 0L else word and (-1L shl (lo + len))
        }
    }

    internal inline fun walkValues(visit: (Long) -> Unit) {
        val arr = bitset
        if (arr == null) {
            var word = word0
            while (word != 0L) {
                val lsb = word.countTrailingZeroBits()
                visit(bitsetLo + lsb)
                word = word and (word - 1L)
            }
            return
        }
        val minBit = (min - bitsetLo).toInt()
        val maxBit = (max - bitsetLo).toInt()
        val firstWord = minBit ushr 6
        val lastWord = maxBit ushr 6
        for (w in firstWord..lastWord) {
            var word = maskedWord(arr, w, firstWord, lastWord, minBit, maxBit)
            val base = bitsetLo + (w.toLong() shl 6)
            while (word != 0L) {
                val lsb = word.countTrailingZeroBits()
                visit(base + lsb)
                word = word and (word - 1L)
            }
        }
    }

    override fun forEachHoleInRange(lo: Long, hi: Long, action: IntConsumer) {
        val from = if (lo > min) lo else min
        val to = if (hi < max) hi else max
        if (from > to) return
        val fromBit = (from - bitsetLo).toInt()
        val toBit = (to - bitsetLo).toInt()
        val arr = bitset
        if (arr == null) {
            var holes = word0.inv() and (-1L shl fromBit) and highMask(toBit)
            while (holes != 0L) {
                action.accept(bitsetLo + holes.countTrailingZeroBits())
                holes = holes and (holes - 1L)
            }
            return
        }
        // Holes are the *zero* bits in [from, to]. Iterate word by word and emit the set bits of the
        // inverted (range-masked) word: an all-ones word inverts to 0 and is skipped in one step, so a
        // dense domain with few holes costs O(span/64 + holes).
        val firstWord = fromBit ushr 6
        val lastWord = toBit ushr 6
        for (w in firstWord..lastWord) {
            val lowBit = if (w == firstWord) fromBit and 63 else 0
            val highBit = if (w == lastWord) toBit and 63 else 63
            val lowMask = -1L shl lowBit
            val hiMask = highMask(highBit)
            var holes = arr[w].inv() and lowMask and hiMask
            val base = bitsetLo + (w.toLong() shl 6)
            while (holes != 0L) {
                action.accept(base + holes.countTrailingZeroBits())
                holes = holes and (holes - 1L)
            }
        }
    }

    override fun toString(): String {
        val sb = StringBuilder("IntDomain($min..$max bitset[")
        var first = true
        forEach { v ->
            if (!first) sb.append(",")
            sb.append(v)
            first = false
        }
        return sb.append("])").toString()
    }

    companion object {
        internal fun singleWord(
            min: Long,
            max: Long,
            word: Long,
            bitsetLo: Long,
            storage: DomainStorageSettings = defaultDomainStorageSettings,
        ): BitsetDomain = BitsetDomain(min, max, word, null, bitsetLo, word.countOneBits(), storage)

        private fun highMask(bit: Int): Long = if (bit == 63) -1L else (1L shl (bit + 1)) - 1L

        private fun maskSingleWord(word: Long, minBit: Int, maxBit: Int): Long =
            word and (-1L shl minBit) and highMask(maxBit)

        internal fun maskedWord(
            bitset: LongArray,
            w: Int,
            firstWord: Int,
            lastWord: Int,
            minBit: Int,
            maxBit: Int,
        ): Long {
            var word = bitset[w]
            if (w == firstWord) word = word and (-1L shl (minBit and 63))
            if (w == lastWord) {
                val hi = maxBit and 63
                if (hi != 63) word = word and ((1L shl (hi + 1)) - 1L)
            }
            return word
        }

        private fun copyMaskedSlice(
            bitset: LongArray,
            firstWord: Int,
            lastWord: Int,
            minBit: Int,
            maxBit: Int,
        ): LongArray {
            val copy = bitset.copyOfRange(firstWord, lastWord + 1)
            copy[0] = copy[0] and (-1L shl (minBit and 63))
            val hi = maxBit and 63
            if (hi != 63) copy[copy.size - 1] = copy[copy.size - 1] and ((1L shl (hi + 1)) - 1L)
            return copy
        }

        private fun countBitsInRange(bitset: LongArray, fromBit: Int, toBit: Int): Int {
            if (fromBit > toBit) return 0
            val firstWord = fromBit ushr 6
            val lastWord = toBit ushr 6
            var count = 0
            for (w in firstWord..lastWord) {
                count += maskedWord(bitset, w, firstWord, lastWord, fromBit, toBit).countOneBits()
            }
            return count
        }

        private fun nextSetBit(bitset: LongArray, fromBit: Int, maxBit: Int): Int {
            if (fromBit > maxBit) return -1
            val startWord = fromBit ushr 6
            val endWord = maxBit ushr 6
            var word = bitset[startWord] and (-1L shl (fromBit and 63))
            if (startWord == endWord) {
                val hi = maxBit and 63
                if (hi != 63) word = word and ((1L shl (hi + 1)) - 1L)
                return if (word != 0L) (startWord shl 6) + word.countTrailingZeroBits() else -1
            }
            if (word != 0L) return (startWord shl 6) + word.countTrailingZeroBits()
            for (w in startWord + 1 until endWord) {
                val ww = bitset[w]
                if (ww != 0L) return (w shl 6) + ww.countTrailingZeroBits()
            }
            var last = bitset[endWord]
            val hi = maxBit and 63
            if (hi != 63) last = last and ((1L shl (hi + 1)) - 1L)
            return if (last != 0L) (endWord shl 6) + last.countTrailingZeroBits() else -1
        }

        private fun prevSetBit(bitset: LongArray, fromBit: Int, minBit: Int): Int {
            if (fromBit < minBit) return -1
            val endWord = fromBit ushr 6
            val startWord = minBit ushr 6
            var word = bitset[endWord]
            val hi = fromBit and 63
            if (hi != 63) word = word and ((1L shl (hi + 1)) - 1L)
            if (startWord == endWord) {
                word = word and (-1L shl (minBit and 63))
                return if (word != 0L) (endWord shl 6) + (63 - word.countLeadingZeroBits()) else -1
            }
            if (word != 0L) return (endWord shl 6) + (63 - word.countLeadingZeroBits())
            for (w in endWord - 1 downTo startWord + 1) {
                val ww = bitset[w]
                if (ww != 0L) return (w shl 6) + (63 - ww.countLeadingZeroBits())
            }
            val first = bitset[startWord] and (-1L shl (minBit and 63))
            return if (first != 0L) (startWord shl 6) + (63 - first.countLeadingZeroBits()) else -1
        }

        private fun extractSingleWord(bitset: LongArray, minBit: Int, maxBit: Int): Long {
            val w0 = minBit ushr 6
            val shift = minBit and 63
            val width = maxBit - minBit + 1
            val combined = if (shift == 0) {
                bitset[w0]
            } else {
                val loPart = bitset[w0] ushr shift
                val hiWordIdx = maxBit ushr 6
                if (hiWordIdx == w0) loPart else loPart or (bitset[hiWordIdx] shl (64 - shift))
            }
            return if (width == 64) combined else combined and ((1L shl width) - 1L)
        }

        private fun fromSlice(
            newMin: Long,
            newMax: Long,
            bitset: LongArray,
            bitsetLo: Long,
            newSize: Int,
            storage: DomainStorageSettings,
        ): IntDomain {
            if (newSize.toLong() == newMax - newMin + 1L) return ContiguousDomain(newMin, newMax, storage)
            if (newMax - newMin < 64L) {
                val minBit = (newMin - bitsetLo).toInt()
                val maxBit = (newMax - bitsetLo).toInt()
                return BitsetDomain(
                    newMin, newMax, extractSingleWord(bitset, minBit, maxBit), null, newMin, newSize, storage,
                )
            }
            return BitsetDomain(newMin, newMax, 0L, bitset, bitsetLo, newSize, storage)
        }
    }
}
