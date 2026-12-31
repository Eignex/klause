package com.eignex.klause.ir.intdomain

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntConsumer
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.defaultDomainStorageSettings
import com.eignex.util.collections.storage.PackedBits

@InternalKlauseApi
class ContiguousDomain(
    override val min: Long,
    override val max: Long,
    storage: DomainStorageSettings = defaultDomainStorageSettings,
) :
    AbstractIntDomain(storage),
    IntSpan {
    override fun withStorage(settings: DomainStorageSettings): IntDomain =
        if (storage == settings) this else ContiguousDomain(min, max, settings)

    init {
        require(min <= max) { "Empty domain: $min..$max" }
    }

    override fun spanOrNull(maxValues: Long): IntSpan? {
        val span = max - min
        // Never past Int range whatever the caller asks for: a span indexes its values with an Int.
        val cap = minOf(maxValues, Int.MAX_VALUE.toLong())
        // `span < cap` rather than `span + 1 <= cap`: a full-width span is Long.MAX_VALUE, whose
        // successor wraps negative and would read as comfortably under the cap.
        return if (span >= 0 && span < cap) this else null
    }

    // Saturates at Int.MAX_VALUE for spans beyond 32 bits: a wide contiguous domain is never enumerated.
    // A full Long.MIN..Long.MAX span wraps `max - min` negative, which also reads as "very large".
    override val size: Int get() {
        val span = max - min
        return if (span < 0L || span >= Int.MAX_VALUE.toLong()) Int.MAX_VALUE else (span + 1L).toInt()
    }

    override val holeCount: Long get() = 0

    override fun contains(value: Long): Boolean = value in min..max

    override fun lower(value: Long): Long = when {
        value > max -> max
        value <= min -> min
        else -> value - 1
    }

    override fun higher(value: Long): Long = when {
        value < min -> min
        value >= max -> max
        else -> value + 1
    }

    override fun forEachRunWhile(action: RunPredicate): Boolean = action.accept(min, max)

    override fun valueAt(i: Int): Long = min + i

    override fun excludeValue(value: Long): IntDomain {
        if (value !in min..max) return this
        check(min != max) { "Empty domain after excludeValue($value)" }
        return when (value) {
            min -> ContiguousDomain(min + 1, max, storage)

            max -> ContiguousDomain(min, max - 1, storage)

            else -> {
                // A full-Long span overflows the subtraction; a negative "span" means huge, never bitset.
                val span = max - min + 1
                if (span in 1..storage.bitsetThreshold) {
                    val spanI = span.toInt()
                    if (spanI <= 64) {
                        val allBits = if (spanI == 64) -1L else (1L shl spanI) - 1L
                        val word = allBits and (1L shl (value - min).toInt()).inv()
                        BitsetDomain.singleWord(min, max, word, min, storage)
                    } else {
                        val bits = LongArray((spanI + 63) ushr 6)
                        PackedBits.fillRange(bits, 0, spanI)
                        PackedBits.clear(bits, (value - min).toInt())
                        BitsetDomain(min, max, bits, min, storage)
                    }
                } else {
                    RunsDomain(min, max, longArrayOf(min, value - 1, value + 1, max), storage)
                }
            }
        }
    }

    override fun withMinAtLeast(newMin: Long): IntDomain {
        if (newMin <= min) return this
        check(newMin <= max) { "withMinAtLeast($newMin) empties domain [$min..$max]" }
        return ContiguousDomain(newMin, max, storage)
    }

    override fun withMaxAtMost(newMax: Long): IntDomain {
        if (newMax >= max) return this
        check(newMax >= min) { "withMaxAtMost($newMax) empties domain [$min..$max]" }
        return ContiguousDomain(min, newMax, storage)
    }

    override fun includeInteriorValue(value: Long): IntDomain =
        error("includeInteriorValue($value) on a contiguous domain")

    override fun includeInteriorValues(values: LongArray, count: Int): IntDomain {
        require(count in 0..values.size)
        if (count == 0) return this
        error("includeInteriorValues on a contiguous domain")
    }

    override fun forEach(action: IntConsumer) {
        var v = min
        while (v <= max) {
            action.accept(v)
            if (v == max) break
            v++
        }
    }

    override fun forEachHole(action: IntConsumer) = Unit

    override fun forEachHoleInRange(lo: Long, hi: Long, action: IntConsumer) = Unit

    override fun toString(): String = "IntDomain($min..$max)"
}
