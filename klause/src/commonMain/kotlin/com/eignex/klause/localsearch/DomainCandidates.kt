package com.eignex.klause.localsearch

import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.randomValue
import com.eignex.klause.ir.values
import kotlin.random.Random

// A domain past 2^31 values cannot be walked, and one step needs only a few candidates: its bounds and random draws.
internal inline fun IntDomain.forEachCandidate(
    rng: Random,
    wideDomainDraws: Int = LocalSearchTuning.DEFAULT.wideDomainDraws,
    action: (Long) -> Unit,
) {
    if (spanOrNull() != null) {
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
    accept: (Long) -> Boolean,
): Long? {
    var pick: Long? = null
    var seen = 0
    forEachCandidate(rng, wideDomainDraws) { candidate ->
        if (accept(candidate)) {
            seen++
            if (rng.nextInt(seen) == 0) pick = candidate
        }
    }
    return pick
}
