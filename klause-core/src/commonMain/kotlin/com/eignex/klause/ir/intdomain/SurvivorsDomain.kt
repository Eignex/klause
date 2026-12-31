package com.eignex.klause.ir.intdomain

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntConsumer
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.defaultDomainStorageSettings
import com.eignex.util.arrays.binarySearchLong

// The sorted present values, with at least one interior gap.
@InternalKlauseApi
class SurvivorsDomain(
    override val min: Long,
    override val max: Long,
    private val survivors: LongArray,
    storage: DomainStorageSettings = defaultDomainStorageSettings,
) :
    AbstractIntDomain(storage),
    IntSpan {
    override fun withStorage(settings: DomainStorageSettings): IntDomain =
        if (storage == settings) this else SurvivorsDomain(min, max, survivors, settings)

    init {
        require(min <= max) { "Empty domain: $min..$max" }
        require(survivors.size >= 2) { "SurvivorsDomain needs >= 2 survivors" }
    }

    override fun spanOrNull(maxValues: Long): IntSpan? = if (survivors.size.toLong() <= maxValues) this else null

    override val size: Int get() = survivors.size

    override val valueCount: Long get() = survivors.size.toLong()

    override fun contains(value: Long): Boolean = value in min..max && survivors.binarySearchLong(value) >= 0

    override fun valueAt(i: Int): Long = survivors[i]

    override fun excludeValue(value: Long): IntDomain {
        val idx = survivors.binarySearchLong(value)
        if (idx < 0) return this
        val out = LongArray(survivors.size - 1)
        survivors.copyInto(out, 0, 0, idx)
        survivors.copyInto(out, idx, idx + 1, survivors.size)
        return intDomainFromSurvivors(out, storage)
    }

    override fun withMinAtLeast(newMin: Long): IntDomain {
        if (newMin <= min) return this
        check(newMin <= max) { "withMinAtLeast($newMin) empties domain [$min..$max]" }
        val lb = survivors.binarySearchLong(newMin)
        val start = if (lb >= 0) lb else -(lb + 1) // first survivor >= newMin
        check(start < survivors.size) { "withMinAtLeast($newMin): only holes remained above $newMin" }
        return intDomainFromSurvivors(survivors.copyOfRange(start, survivors.size), storage)
    }

    override fun withMaxAtMost(newMax: Long): IntDomain {
        if (newMax >= max) return this
        check(newMax >= min) { "withMaxAtMost($newMax) empties domain [$min..$max]" }
        val lb = survivors.binarySearchLong(newMax)
        val end = if (lb >= 0) lb + 1 else -(lb + 1) // first index strictly above newMax
        check(end > 0) { "withMaxAtMost($newMax): only holes remained below $newMax" }
        return intDomainFromSurvivors(survivors.copyOfRange(0, end), storage)
    }

    override fun includeInteriorValue(value: Long): IntDomain {
        require(value > min && value < max) { "includeInteriorValue($value) outside ($min, $max)" }
        val idx = survivors.binarySearchLong(value)
        require(idx < 0) { "includeInteriorValue($value): not a hole" }
        val insertAt = -(idx + 1)
        val out = LongArray(survivors.size + 1)
        survivors.copyInto(out, 0, 0, insertAt)
        out[insertAt] = value
        survivors.copyInto(out, insertAt + 1, insertAt, survivors.size)
        return intDomainFromSurvivors(out, storage)
    }

    override fun includeInteriorValues(values: LongArray, count: Int): IntDomain {
        require(count in 0..values.size)
        if (count == 0) return this
        if (count == 1) return includeInteriorValue(values[0])
        val out = LongArray(survivors.size + count)
        var si = 0
        var vi = 0
        var oi = 0
        while (vi < count) {
            val v = values[vi]
            require(v > min && v < max) { "includeInteriorValues($v) outside ($min, $max)" }
            if (vi > 0) require(v > values[vi - 1]) { "includeInteriorValues must be strictly sorted" }
            while (survivors[si] < v) {
                out[oi++] = survivors[si++]
            }
            require(survivors[si] > v) { "includeInteriorValues($v): not a hole" }
            out[oi++] = v
            vi++
        }
        survivors.copyInto(out, oi, si, survivors.size)
        return intDomainFromSurvivors(out, storage)
    }

    @InternalKlauseApi
    fun hasSameSurvivors(other: SurvivorsDomain): Boolean = survivors.contentEquals(other.survivors)

    override fun forEachRunWhile(action: RunPredicate): Boolean {
        var lo = survivors[0]
        var hi = lo
        for (i in 1 until survivors.size) {
            val v = survivors[i]
            if (v == hi + 1L) {
                hi = v
            } else {
                if (!action.accept(lo, hi)) return false
                lo = v
                hi = v
            }
        }
        return action.accept(lo, hi)
    }

    override fun forEach(action: IntConsumer) {
        for (i in survivors.indices) action.accept(survivors[i])
    }

    override fun forEachHoleInRange(lo: Long, hi: Long, action: IntConsumer) {
        val from = if (lo > min) lo else min
        val to = if (hi < max) hi else max
        if (from > to) return
        val lb = survivors.binarySearchLong(from)
        var i = if (lb >= 0) lb else -(lb + 1) // first survivor >= from
        var pos = from
        while (pos <= to) {
            if (i < survivors.size && survivors[i] == pos) {
                if (pos == to) return
                i++
                pos++
            } else {
                val nextSurv = if (i < survivors.size) survivors[i] else to + 1
                val emitTo = if (nextSurv - 1 < to) nextSurv - 1 else to
                while (pos <= emitTo) {
                    action.accept(pos)
                    pos++
                }
            }
        }
    }

    override fun toString(): String = "IntDomain($min..$max survivors${survivors.toList()})"
}
