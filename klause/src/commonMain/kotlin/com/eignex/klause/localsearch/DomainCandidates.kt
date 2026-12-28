package com.eignex.klause.localsearch

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.randomValue
import com.eignex.klause.ir.values
import kotlin.random.Random

// A domain past `walkCap` values is not walked: one step needs only a few candidates, its bounds and random draws.
internal inline fun IntDomain.forEachCandidate(
    rng: Random,
    wideDomainDraws: Int = LocalSearchTuning.DEFAULT.wideDomainDraws,
    walkCap: Long = Int.MAX_VALUE.toLong(),
    action: (Long) -> Unit,
) {
    if (spanOrNull(walkCap) != null) {
        val enumerated = values
        for (i in 0 until enumerated.size) action(enumerated.valueAt(i))
        return
    }
    action(min)
    action(max)
    repeat(wideDomainDraws) { action(randomValue(rng)) }
}

// Each candidate that [accept] admits is equally likely, which takes a scan of all of them.
internal inline fun IntDomain.randomCandidate(
    rng: Random,
    wideDomainDraws: Int = LocalSearchTuning.DEFAULT.wideDomainDraws,
    walkCap: Long = Int.MAX_VALUE.toLong(),
    accept: (Long) -> Boolean,
): Long? {
    var pick: Long? = null
    var seen = 0
    forEachCandidate(rng, wideDomainDraws, walkCap) { candidate ->
        if (accept(candidate)) {
            seen++
            if (rng.nextInt(seen) == 0) pick = candidate
        }
    }
    return pick
}

internal inline fun IntDomain.firstCandidate(rng: Random, wideDomainDraws: Int, accept: (Long) -> Boolean): Long? {
    var pick: Long? = null
    forEachCandidate(rng, wideDomainDraws) { if (pick == null && accept(it)) pick = it }
    return pick
}

// A uniform sample of the offered values, at most `capacity` of them.
internal class ValueSample(capacity: Int, private val rng: Random) {
    private val kept = LongArray(capacity)
    private var size = 0
    private var seen = 0

    fun clear() {
        size = 0
        seen = 0
    }

    fun offer(value: Long) {
        seen++
        if (size < kept.size) {
            kept[size++] = value
            return
        }
        val slot = rng.nextInt(seen)
        if (slot < kept.size) kept[slot] = value
    }

    // Whether there was a value to propose.
    fun propose(state: LocalSearchState, variable: Int, sink: MoveSink): Boolean {
        for (i in 0 until size) sink.addChannelingIntSet(state, variable, kept[i])
        return size > 0
    }
}
