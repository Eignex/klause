package com.eignex.klause.ir.intdomain

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntConsumer
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.defaultDomainStorageSettings
import com.eignex.util.collections.storage.PackedBits

// Bit `(value - bitsetLo)` is set iff value is present within `[min..max]`. Domains whose span fits in a single
// 64-bit word store it inline in `word0` (`bitset == null`) to avoid array allocations on every prune. Multi-word
// instances share an immutable `bitset` across bound tightenings by narrowing `[min..max]` without copying.
@InternalKlauseApi
class BitsetDomain private constructor(
    override val min: Long,
    override val max: Long,
    private val word0: Long,
    private val bitset: LongArray?,
    @PublishedApi
    internal val bitsetLo: Long,
    override val size: Int,
    storage: DomainStorageSettings,
) : AbstractIntDomain(storage),
    IntSpan {

    @InternalKlauseApi
    constructor(
        min: Long,
        max: Long,
        bitset: LongArray,
        bitsetLo: Long,
        storage: DomainStorageSettings = defaultDomainStorageSettings,
    ) : this(
        min = min,
        max = max,
        word0 = if (bitset.size == 1) {
            maskedWord(bitset[0], 0, (min - bitsetLo).toInt(), (max - bitsetLo).toInt())
        } else {
            0L
        },
        bitset = if (bitset.size == 1) null else bitset,
        bitsetLo = bitsetLo,
        size = countBitsInRange(bitset, (min - bitsetLo).toInt(), (max - bitsetLo).toInt()),
        storage = storage,
    )

    override fun withStorage(settings: DomainStorageSettings): IntDomain =
        if (storage == settings) this else BitsetDomain(min, max, word0, bitset, bitsetLo, size, settings)

    val storedWordCount: Int get() = bitset?.size ?: 1

    // The caller has checked that the members fit. Multi-word storage still needs the general traversal.
    @InternalKlauseApi
    fun singleWordMaskRelativeTo(origin: Long): Long {
        if (bitset != null) return 0L
        val delta = bitsetLo - origin
        return if (delta >= 0L) word0 shl delta.toInt() else word0 ushr (-delta).toInt()
    }

    init {
        require(min <= max) { "Empty domain: $min..$max" }
        // The endpoints must be members; a violation means a caller built the bit array wrong (e.g. a span
        // overflow), and catching it at construction names the culprit.
        check(bitSet((min - bitsetLo).toInt())) { "min $min is not a member (lo=$bitsetLo)" }
        check(bitSet((max - bitsetLo).toInt())) { "max $max is not a member (lo=$bitsetLo)" }
    }

    @PublishedApi
    internal val minBit: Int get() = (min - bitsetLo).toInt()

    @PublishedApi
    internal val maxBit: Int get() = (max - bitsetLo).toInt()

    // The value of the first bit in `activeWords`.
    private val activeLo: Long get() = bitsetLo + ((minBit ushr 6).toLong() shl 6)

    @PublishedApi
    internal fun wordAt(w: Int): Long {
        val arr = bitset
        return if (arr == null) word0 else arr[w]
    }

    private fun bitSet(bit: Int): Boolean = ((wordAt(bit ushr 6) ushr (bit and 63)) and 1L) != 0L

    override fun spanOrNull(maxValues: Long): IntSpan? = if (size.toLong() <= maxValues) this else null

    override fun contains(value: Long): Boolean = value in min..max && bitSet((value - bitsetLo).toInt())

    override fun valueAt(i: Int): Long {
        var remaining = i
        forEachWord { base, word ->
            val count = word.countOneBits()
            if (remaining in 0 until count) {
                var rest = word
                repeat(remaining) { rest = rest and (rest - 1L) }
                return base + rest.countTrailingZeroBits()
            }
            remaining -= count
        }
        error("valueAt($i) out of range; size=$size")
    }

    override fun lower(value: Long): Long {
        if (value > max) return max
        val cand = value - 1
        return if (contains(cand)) cand else bitsetLo + prevSetBit((cand - bitsetLo).toInt(), minBit)
    }

    override fun higher(value: Long): Long {
        if (value < min) return min
        val cand = value + 1
        return if (contains(cand)) cand else bitsetLo + nextSetBit((cand - bitsetLo).toInt(), maxBit)
    }

    override fun excludeValue(value: Long): IntDomain {
        if (!contains(value)) return this
        val newSize = size - 1
        check(newSize > 0) { "Empty domain after excludeValue($value)" }
        val arr = bitset ?: return ofWord(word0 and (1L shl (value - bitsetLo).toInt()).inv())
        // Edge exclusions narrow the active window without copying the backing array.
        if (value == min) {
            return fromSlice(bitsetLo + nextSetBit(minBit + 1, maxBit), max, arr, bitsetLo, newSize, storage)
        }
        if (value == max) {
            return fromSlice(min, bitsetLo + prevSetBit(maxBit - 1, minBit), arr, bitsetLo, newSize, storage)
        }
        val newBits = activeWords(arr)
        PackedBits.clear(newBits, (value - activeLo).toInt())
        return fromSlice(min, max, newBits, activeLo, newSize, storage)
    }

    override fun excludeValues(values: LongArray): IntDomain? {
        if (values.isEmpty()) return this
        val arr = bitset
        if (arr == null) {
            var word = word0
            for (v in values) {
                if (v < min) continue
                if (v > max) break
                word = word and (1L shl (v - bitsetLo).toInt()).inv()
            }
            return when (word) {
                word0 -> this
                0L -> null
                else -> ofWord(word)
            }
        }
        val firstHit = values.indexOfFirst { it > max || contains(it) }
        if (firstHit < 0 || values[firstHit] > max) return this
        val newBitsetLo = activeLo
        val newBits = activeWords(arr)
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
        val arr = bitset ?: return ofWord(word0 and (-1L shl reqBit))
        val firstSet = nextSetBit(reqBit, maxBit)
        val removed = countBitsInRange(arr, minBit, firstSet - 1)
        return fromSlice(bitsetLo + firstSet, max, arr, bitsetLo, size - removed, storage)
    }

    override fun withMaxAtMost(newMax: Long): IntDomain {
        if (newMax >= max) return this
        check(newMax >= min) { "withMaxAtMost($newMax) empties domain [$min..$max]" }
        val reqBit = (newMax - bitsetLo).toInt()
        val arr = bitset ?: return ofWord(word0 and highMask(reqBit))
        val lastSet = prevSetBit(reqBit, minBit)
        val removed = countBitsInRange(arr, lastSet + 1, maxBit)
        return fromSlice(min, bitsetLo + lastSet, arr, bitsetLo, size - removed, storage)
    }

    override fun includeInteriorValue(value: Long): IntDomain {
        require(value > min && value < max) { "includeInteriorValue($value) outside ($min, $max)" }
        if (contains(value)) return this
        val arr = bitset ?: return ofWord(word0 or (1L shl (value - bitsetLo).toInt()))
        val newSize = size + 1
        if (newSize.toLong() == max - min + 1L) return ContiguousDomain(min, max, storage)
        val newBits = activeWords(arr)
        PackedBits.set(newBits, (value - activeLo).toInt())
        return BitsetDomain(min, max, 0L, newBits, activeLo, newSize, storage)
    }

    override fun includeInteriorValues(values: LongArray, count: Int): IntDomain {
        require(count in 0..values.size)
        if (count == 0) return this
        if (count == 1) return includeInteriorValue(values[0])
        val arr = bitset ?: return includeInteriorSingleWord(values, count)
        var added = 0
        for (i in 0 until count) {
            val v = values[i]
            require(v > min && v < max) { "includeInteriorValues($v) outside ($min, $max)" }
            if (i > 0) require(v > values[i - 1]) { "includeInteriorValues must be strictly sorted" }
            if (!contains(v)) added++
        }
        if (added == 0) return this
        val newSize = size + added
        if (newSize.toLong() == max - min + 1L) return ContiguousDomain(min, max, storage)
        val base = activeLo
        val newBits = activeWords(arr)
        for (i in 0 until count) PackedBits.set(newBits, (values[i] - base).toInt())
        return fromSlice(min, max, newBits, base, newSize, storage)
    }

    private fun includeInteriorSingleWord(values: LongArray, count: Int): IntDomain {
        var word = word0
        for (i in 0 until count) {
            val v = values[i]
            require(v > min && v < max) { "includeInteriorValues($v) outside ($min, $max)" }
            if (i > 0) require(v > values[i - 1]) { "includeInteriorValues must be strictly sorted" }
            word = word or (1L shl (v - bitsetLo).toInt())
        }
        return if (word == word0) this else ofWord(word)
    }

    // The nonempty single-word set `word` over this domain's window.
    private fun ofWord(word: Long): IntDomain {
        val newMin = bitsetLo + word.countTrailingZeroBits()
        val newMax = bitsetLo + (63 - word.countLeadingZeroBits())
        val newSize = word.countOneBits()
        if (newSize.toLong() == newMax - newMin + 1L) return ContiguousDomain(newMin, newMax, storage)
        return BitsetDomain(newMin, newMax, word, null, bitsetLo, newSize, storage)
    }

    // A copy of the words `min..max` crosses, with only members set.
    private fun activeWords(arr: LongArray): LongArray {
        val copy = arr.copyOfRange(minBit ushr 6, (maxBit ushr 6) + 1)
        copy[0] = copy[0] and (-1L shl (minBit and 63))
        copy[copy.size - 1] = copy[copy.size - 1] and highMask(maxBit and 63)
        return copy
    }

    private fun nextSetBit(fromBit: Int, maxBit: Int): Int {
        for (w in (fromBit ushr 6)..(maxBit ushr 6)) {
            val word = maskedWord(wordAt(w), w, fromBit, maxBit)
            if (word != 0L) return (w shl 6) + word.countTrailingZeroBits()
        }
        return -1
    }

    private fun prevSetBit(fromBit: Int, minBit: Int): Int {
        if (fromBit < minBit) return -1
        for (w in (fromBit ushr 6) downTo (minBit ushr 6)) {
            val word = maskedWord(wordAt(w), w, minBit, fromBit)
            if (word != 0L) return (w shl 6) + (63 - word.countLeadingZeroBits())
        }
        return -1
    }

    // Visits the members word by word: bit `b` of the second argument is the value `b` past the first.
    @InternalKlauseApi
    inline fun forEachWord(visit: (Long, Long) -> Unit) {
        val firstBit = minBit
        val lastBit = maxBit
        for (w in (firstBit ushr 6)..(lastBit ushr 6)) {
            visit(bitsetLo + (w.toLong() shl 6), maskedWord(wordAt(w), w, firstBit, lastBit))
        }
    }

    override fun forEach(action: IntConsumer) = walkValues { action.accept(it) }

    override fun forEachRunWhile(action: RunPredicate): Boolean {
        var hasRun = false
        var runLo = 0L
        var runHi = 0L
        forEachWord { base, members ->
            var word = members
            while (word != 0L) {
                val lo = word.countTrailingZeroBits()
                val inv = (word ushr lo).inv()
                val len = if (inv == 0L) 64 - lo else inv.countTrailingZeroBits()
                val segLo = base + lo
                word = if (lo + len == 64) 0L else word and (-1L shl (lo + len))
                if (!hasRun || runHi + 1L != segLo) {
                    if (hasRun && !action.accept(runLo, runHi)) return false
                    runLo = segLo
                    hasRun = true
                }
                runHi = segLo + len - 1L
            }
        }
        return !hasRun || action.accept(runLo, runHi)
    }

    @InternalKlauseApi
    inline fun walkValues(visit: (Long) -> Unit) {
        forEachWord { base, members ->
            var word = members
            while (word != 0L) {
                visit(base + word.countTrailingZeroBits())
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
        // An all-ones word inverts to zero and is skipped in one step, so a dense domain with few holes costs
        // O(span/64 + holes).
        for (w in (fromBit ushr 6)..(toBit ushr 6)) {
            var holes = maskedWord(wordAt(w).inv(), w, fromBit, toBit)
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

    @InternalKlauseApi
    companion object {
        @InternalKlauseApi
        fun singleWord(
            min: Long,
            max: Long,
            word: Long,
            bitsetLo: Long,
            storage: DomainStorageSettings = defaultDomainStorageSettings,
        ): BitsetDomain = BitsetDomain(min, max, word, null, bitsetLo, word.countOneBits(), storage)

        private fun highMask(bit: Int): Long = if (bit == 63) -1L else (1L shl (bit + 1)) - 1L

        // The bits of `word`, at index `w`, that lie in `minBit..maxBit`.
        @InternalKlauseApi
        fun maskedWord(word: Long, w: Int, minBit: Int, maxBit: Int): Long {
            var masked = word
            if (w == minBit ushr 6) masked = masked and (-1L shl (minBit and 63))
            if (w == maxBit ushr 6) masked = masked and highMask(maxBit and 63)
            return masked
        }

        private fun countBitsInRange(bitset: LongArray, fromBit: Int, toBit: Int): Int {
            if (fromBit > toBit) return 0
            var count = 0
            for (w in (fromBit ushr 6)..(toBit ushr 6)) {
                count += maskedWord(bitset[w], w, fromBit, toBit).countOneBits()
            }
            return count
        }

        private fun extractSingleWord(bitset: LongArray, minBit: Int, maxBit: Int): Long {
            val w0 = minBit ushr 6
            val shift = minBit and 63
            val combined = if (shift == 0) {
                bitset[w0]
            } else {
                val loPart = bitset[w0] ushr shift
                val hiWordIdx = maxBit ushr 6
                if (hiWordIdx == w0) loPart else loPart or (bitset[hiWordIdx] shl (64 - shift))
            }
            return combined and highMask(maxBit - minBit)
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
