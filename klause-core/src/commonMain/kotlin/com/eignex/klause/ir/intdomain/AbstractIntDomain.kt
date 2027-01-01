package com.eignex.klause.ir.intdomain

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.DomainStorageSettings
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntSpan
import com.eignex.klause.ir.forEachValue
import com.eignex.util.collections.LongArrayList

@InternalKlauseApi
fun interface RunConsumer {
    fun accept(lo: Long, hi: Long)
}

@InternalKlauseApi
fun interface RunPredicate {
    fun accept(lo: Long, hi: Long): Boolean
}

@InternalKlauseApi
abstract class AbstractIntDomain(
    final override val min: Long,
    final override val max: Long,
    val storage: DomainStorageSettings,
) : IntDomain, IntSpan {
    init {
        require(min <= max) { "Empty domain: $min..$max" }
    }

    // Wide domains saturate size, so check the count before exposing Int indices.
    final override fun spanOrNull(maxValues: Long): IntSpan? =
        if (valueCount <= minOf(maxValues, Int.MAX_VALUE.toLong())) this else null

    abstract fun forEachRunWhile(action: RunPredicate): Boolean

    fun forEachRun(action: RunConsumer) {
        forEachRunWhile { lo, hi ->
            action.accept(lo, hi)
            true
        }
    }

    // Holes = span − present. Exact for the reps whose `size` is an exact present count (bitset,
    // survivors); ContiguousDomain (no holes) and RunsDomain (whose `size` saturates) override.
    override val holeCount: Long
        get() {
            val present = size.toULong()
            val holes = (max - min).toULong() - (present - 1uL)
            return holes.coerceAtMost(Long.MAX_VALUE.toULong()).toLong()
        }

    protected fun interiorValueAt(values: LongArray, index: Int): Long {
        val value = values[index]
        require(value > min && value < max) { "includeInteriorValues($value) outside ($min, $max)" }
        require(index == 0 || value > values[index - 1]) { "includeInteriorValues must be strictly sorted" }
        return value
    }

    override fun excludeValues(values: LongArray): IntDomain? {
        if (values.isEmpty()) return this
        if (this is ContiguousDomain || this is RunsDomain) return excludeFromRuns(values)
        val span = requireNotNull(spanOrNull())
        val out = LongArrayList()
        var j = 0
        span.forEach { p ->
            while (j < values.size && values[j] < p) j++
            if (j < values.size && values[j] == p) j++ else out.add(p)
        }
        if (out.size == span.size) return this
        if (out.size == 0) return null
        return intDomainFromSurvivors(out.toLongArray(), storage)
    }

    // Splitting runs visits the exclusions and runs, even when the span fits an indexed representation.
    private fun excludeFromRuns(values: LongArray): IntDomain? {
        val runs = runBounds()
        val out = LongArrayList()
        var valueIndex = 0
        var changed = false
        for (run in runs.indices step 2) {
            var lower = runs[run]
            val upper = runs[run + 1]
            while (valueIndex < values.size && values[valueIndex] < lower) valueIndex++
            while (valueIndex < values.size && values[valueIndex] < upper) {
                val hole = values[valueIndex++]
                if (lower < hole) {
                    out.add(lower)
                    out.add(hole - 1)
                }
                lower = hole + 1
                changed = true
            }
            if (valueIndex < values.size && values[valueIndex] == upper) {
                if (lower < upper) {
                    out.add(lower)
                    out.add(upper - 1)
                }
                valueIndex++
                changed = true
            } else {
                out.add(lower)
                out.add(upper)
            }
        }
        return when {
            !changed -> this
            out.size == 0 -> null
            else -> intDomainFromRuns(out, storage)
        }
    }

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is IntDomain) return false
        if (min != other.min || max != other.max || valueCount != other.valueCount || holeCount != other.holeCount) {
            return false
        }
        if (holeCount == 0L) return true
        if (other is AbstractIntDomain) return sameRunsAs(other)
        val span = spanOrNull()
        if (span == null) {
            var ok = true
            forEachHole { v -> if (v in other) ok = false }
            return ok
        }
        // Sizes and bounds agree, so `this ⊆ other` ⇒ equal sets.
        span.forEachValue { if (it !in other) return false }
        return true
    }

    private fun sameRunsAs(other: AbstractIntDomain): Boolean = when {
        this is RunsDomain && other is RunsDomain -> hasSameRuns(other)
        this is SurvivorsDomain && other is SurvivorsDomain -> hasSameSurvivors(other)
        other is RunsDomain -> matchesRuns(other)
        this is RunsDomain -> other.matchesRuns(this)
        other is SurvivorsDomain && this !is SurvivorsDomain -> other.sameRunsAs(this)
        else -> {
            // Both are BitsetDomain or SurvivorsDomain: bounds and exact valueCount already matched.
            requireNotNull(spanOrNull()).forEachValue { if (it !in other) return false }
            true
        }
    }

    private fun matchesRuns(other: RunsDomain): Boolean {
        var idx = 0
        val equal = forEachRunWhile { lo, hi ->
            if (!other.runEqualsAt(idx, lo, hi)) {
                false
            } else {
                idx += 2
                true
            }
        }
        return equal && idx == other.storedEndpointCount
    }

    // Hash the canonical maximal runs: representation-independent and proportional to run count, never gap width.
    override fun hashCode(): Int {
        var h = 1
        forEachRun { lo, hi ->
            h = h * 31 + lo.hashCode()
            h = h * 31 + hi.hashCode()
        }
        return h
    }
}
