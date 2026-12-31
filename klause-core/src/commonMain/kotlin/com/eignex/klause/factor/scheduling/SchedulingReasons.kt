package com.eignex.klause.factor.scheduling

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedSub

// The last time a task runs, at most Long.MAX_VALUE: no start and no compulsory part a deduction reads lies later.
@InternalKlauseApi
fun lastTime(start: Long, duration: Long): Long = saturatedAdd(start, duration - 1)

// The earliest start from which a task still runs at `time`. At Long.MIN_VALUE every start reaches it.
@InternalKlauseApi
fun startReaching(time: Long, duration: Long): Long = saturatedSub(time, duration - 1)

// The est-suffix of `set` that maximizes `cap·est + energy`, as its threshold and members.
@InternalKlauseApi
inline fun maxEnvelopeSubset(
    set: IntArray,
    cap: Long,
    est: (Int) -> Long,
    energy: (Int) -> Long,
): Pair<Long, IntArray> {
    val order = argsortBy(set.size) { a, b -> est(set[b]).compareTo(est(set[a])) }
    val sorted = IntArray(set.size) { set[order[it]] }
    var total = 0L
    var best = Long.MIN_VALUE
    var bestEst = 0L
    for (x in sorted) {
        total += energy(x)
        val env = cap * est(x) + total
        if (env > best) {
            best = env
            bestEst = est(x)
        }
    }
    val subset = IntArrayList()
    for (x in sorted) if (est(x) >= bestEst) subset.add(x)
    return bestEst to subset.toIntArray()
}
