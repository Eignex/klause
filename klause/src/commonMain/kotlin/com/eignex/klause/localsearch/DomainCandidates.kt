package com.eignex.klause.localsearch

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.randomValue
import kotlin.random.Random

// A domain past `walkCap` values is not walked: one step needs only a few candidates, its bounds and random draws.
internal inline fun IntDomain.forEachCandidate(
    rng: Random,
    wideDomainDraws: Int = LocalSearchTuning.DEFAULT.wideDomainDraws,
    walkCap: Long = DEFAULT_DOMAIN_WALK_CAP,
    onStep: () -> Unit = {},
    action: (Long) -> Unit,
) {
    val enumerated = spanOrNull(walkCap)
    if (enumerated != null) {
        enumerated.forEachValue { candidate ->
            onStep()
            action(candidate)
        }
        return
    }
    onStep()
    action(min)
    onStep()
    action(max)
    repeat(wideDomainDraws) {
        onStep()
        action(randomValue(rng))
    }
}

internal inline fun IntDomain.forEachCandidate(
    state: LocalSearchState,
    walkCap: Long = DEFAULT_DOMAIN_WALK_CAP,
    action: (Long) -> Unit,
) = forEachCandidate(state.rng, state.tuning.wideDomainDraws, walkCap, { state.checkScoringWork() }, action)

// Each candidate that [accept] admits is equally likely, which takes a scan of all of them.
internal inline fun IntDomain.randomCandidate(
    rng: Random,
    wideDomainDraws: Int = LocalSearchTuning.DEFAULT.wideDomainDraws,
    walkCap: Long = DEFAULT_DOMAIN_WALK_CAP,
    onStep: () -> Unit = {},
    accept: (Long) -> Boolean,
): Long? {
    var pick: Long? = null
    var seen = 0
    forEachCandidate(rng, wideDomainDraws, walkCap, onStep) { candidate ->
        if (accept(candidate)) {
            seen++
            if (rng.nextInt(seen) == 0) pick = candidate
        }
    }
    return pick
}

internal inline fun IntDomain.randomCandidate(
    state: LocalSearchState,
    walkCap: Long = DEFAULT_DOMAIN_WALK_CAP,
    accept: (Long) -> Boolean,
): Long? = randomCandidate(state.rng, state.tuning.wideDomainDraws, walkCap, { state.checkScoringWork() }, accept)

internal inline fun IntDomain.firstCandidate(
    rng: Random,
    wideDomainDraws: Int = LocalSearchTuning.DEFAULT.wideDomainDraws,
    walkCap: Long = DEFAULT_DOMAIN_WALK_CAP,
    onStep: () -> Unit = {},
    accept: (Long) -> Boolean,
): Long? {
    forEachCandidate(rng, wideDomainDraws, walkCap, onStep) { candidate ->
        if (accept(candidate)) return candidate
    }
    return null
}

internal inline fun IntDomain.firstCandidate(
    state: LocalSearchState,
    walkCap: Long = DEFAULT_DOMAIN_WALK_CAP,
    accept: (Long) -> Boolean,
): Long? = firstCandidate(state.rng, state.tuning.wideDomainDraws, walkCap, { state.checkScoringWork() }, accept)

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
