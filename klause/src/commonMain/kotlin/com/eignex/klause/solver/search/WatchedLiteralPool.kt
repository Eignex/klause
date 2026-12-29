package com.eignex.klause.solver.search

import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap
import kotlin.jvm.JvmField

// The store owns the watch invariant; the host owns what an implication or a conflict means.
internal interface ClauseWatchHost {
    fun truth(literal: Int): Boolean?

    // 0 when the literal's variable is unassigned.
    fun levelOf(literal: Int): Int

    fun implied(clause: Int, literal: Int): ComponentResult

    fun conflicted(clause: Int): ComponentResult
}

// Pooled clause literals and the watch lists over them. Watched literals sit at positions zero and one, with blocker
// literals packed in watch postings so satisfied clauses skip clause-pool reads. Two-watched-literal scheme of
// Moskewicz, Madigan, Zhao, Zhang and Malik, "Chaff: Engineering an Efficient SAT Solver", DAC 2001,
// https://doi.org/10.1145/378239.379017.
//
// The inline functions take what differs between stores as lambdas, so neither store pays a call or a branch per watch.
internal abstract class WatchedLiteralPool(
    initialLiterals: Int,
    // Literals from 0 up to this have their lists in [denseWatches].
    private val denseLimit: Int,
    initialDense: Int,
) {
    @JvmField
    protected var literalPool = IntArray(initialLiterals)
    protected var denseWatches: Array<LongArrayList?> = arrayOfNulls(initialDense)
        private set
    private var sparseWatches: MutableIntObjectMap<LongArrayList>? = null

    protected fun ensureLiteralCapacity(required: Int) {
        if (required <= literalPool.size) return
        var next = literalPool.size
        while (next < required) {
            val doubled = next * 2
            next = if (doubled > next) doubled else required
        }
        literalPool = literalPool.copyOf(next)
    }

    protected fun watchesOf(literal: Int): LongArrayList? =
        if (literal in denseWatches.indices) denseWatches[literal] else sparseList(literal, create = false)

    protected open fun sparseList(literal: Int, create: Boolean): LongArrayList? {
        if (!create) return sparseWatches?.get(literal)
        val sparse = sparseWatches ?: MutableIntObjectMap<LongArrayList>().also { sparseWatches = it }
        return sparse.getOrPut(literal) { LongArrayList(INITIAL_WATCH_CAPACITY) }
    }

    @JvmField
    protected var slidingCursor = 0

    @Suppress("NOTHING_TO_INLINE") // Stationary clauses read directly in the watch loop.
    protected inline fun physical(index: Int): Int = if (index < slidingCursor) prefixPosition(index) else index

    protected open fun prefixPosition(index: Int): Int = index

    protected fun addWatch(literal: Int, blocker: Int, clause: Int, binary: Boolean) {
        val list = if (literal in 0 until denseLimit) {
            if (literal >= denseWatches.size) {
                val nextSize = maxOf(literal + 1, denseWatches.size * 2, LEARNED_INITIAL_WATCH_TABLE_SIZE)
                    .coerceAtMost(denseLimit)
                denseWatches = denseWatches.copyOf(nextSize)
            }
            denseWatches[literal] ?: LongArrayList(INITIAL_WATCH_CAPACITY).also { denseWatches[literal] = it }
        } else {
            checkNotNull(sparseList(literal, create = true))
        }
        list.add(packWatch(blocker, clause, binary))
    }

    // Among falsified literals the deepest is preferred: it is unassigned first, so the watch stays
    // valid after a backjump.
    protected inline fun orderWatches(start: Int, end: Int, host: ClauseWatchHost, charge: (Long) -> Unit) {
        val slots = minOf(2, end - start)
        for (slot in 0 until slots) {
            var best = start + slot
            var bestRank = watchRank(literalPool[physical(best)], host)
            for (candidate in start + slot + 1 until end) {
                charge(1L)
                val rank = watchRank(literalPool[physical(candidate)], host)
                if (rank > bestRank) {
                    best = candidate
                    bestRank = rank
                }
            }
            val swapped = literalPool[physical(start + slot)]
            literalPool[physical(start + slot)] = literalPool[physical(best)]
            literalPool[physical(best)] = swapped
        }
    }

    // A stopped scan may leave holes between the compacted prefix and the unread suffix.
    // Marking those slots lets a retraction or a list edit invalidate the cursor in constant time.
    protected class WatchScan {
        var list: LongArrayList? = null
        var steps = 0
        var source = 0
        var target = 0
        var offset = 0

        fun pause(watching: LongArrayList, read: Int, write: Int, next: Int = 0): ComponentResult {
            list = watching
            source = read
            target = write
            offset = next
            return ComponentResult.Indeterminate
        }

        fun reset() {
            list = null
            offset = 0
        }
    }

    // Visits the clauses in [watching], the list of [falsified], until one is not consistent. `admit` drops an entry's
    // watch by returning false. `truth` is 1 for a true literal, 0 for a false one and -1 for an unassigned one.
    @Suppress("LongParameterList")
    protected inline fun propagateWatches(
        falsified: Int,
        watching: LongArrayList,
        admit: (Long) -> Boolean,
        truth: (Int) -> Int,
        isFalse: (Int) -> Boolean,
        charge: (Long) -> Unit,
        startOf: (Int) -> Int,
        endOf: (Int, Int) -> Int,
        imply: (Int, Int) -> ComponentResult,
        conflict: (Int) -> ComponentResult,
        scan: WatchScan? = null,
        stopped: () -> Boolean = { false },
    ): ComponentResult {
        val resume = scan?.list === watching
        var source = if (resume) checkNotNull(scan).source else 0
        var target = if (resume) checkNotNull(scan).target else 0
        var offset = if (resume) checkNotNull(scan).offset else 0
        scan?.reset()
        var steps = scan?.steps ?: 0
        var outcome: ComponentResult = ComponentResult.Consistent
        while (source < watching.size) {
            if (scan != null && ++steps > CANCELLATION_POLL_MAX_INTERVAL) {
                if (stopped()) return scan.pause(watching, source, target)
                steps = 1
            }
            val entry = watching[source]
            if ((scan != null && entry == DEAD_WATCH) || !admit(entry)) {
                if (scan != null) watching[source] = DEAD_WATCH
                offset = 0
                source++
                continue
            }
            val blocker = watchBlocker(entry)
            val blockerTruth = truth(blocker)
            val clause = watchClause(entry)
            var retained = entry
            if (blockerTruth != 1 && watchIsBinary(entry)) {
                outcome = if (blockerTruth == 0) conflict(clause) else imply(clause, blocker)
            } else if (blockerTruth != 1) {
                val start = startOf(clause)
                val end = endOf(clause, start)
                if (literalPool[physical(start)] == falsified) {
                    literalPool[physical(start)] = literalPool[physical(start + 1)]
                    literalPool[physical(start + 1)] = falsified
                }
                val other = literalPool[physical(start)]
                val otherTruth = if (other == blocker) blockerTruth else truth(other)
                retained = packWatch(other, clause, binary = false)
                if (otherTruth != 1) {
                    var position = start + maxOf(2, offset)
                    while (position < end) {
                        if (scan != null && ++steps > CANCELLATION_POLL_MAX_INTERVAL) {
                            if (stopped()) return scan.pause(watching, source, target, position - start)
                            steps = 1
                        }
                        charge(1L)
                        if (!isFalse(literalPool[physical(position)])) break
                        position++
                    }
                    if (position < end) {
                        val moved = literalPool[physical(position)]
                        literalPool[physical(start + 1)] = moved
                        literalPool[physical(position)] = falsified
                        charge(2L)
                        addWatch(moved, blocker = other, clause = clause, binary = false)
                        if (scan != null) watching[source] = DEAD_WATCH
                        source++
                        offset = 0
                        continue
                    }
                    outcome = if (otherTruth == 0) conflict(clause) else imply(clause, other)
                }
            }
            if (scan != null && outcome is ComponentResult.Indeterminate) {
                return scan.pause(watching, source, target)
            }
            if (target != source || retained != entry) watching[target] = retained
            if (scan != null && target != source) watching[source] = DEAD_WATCH
            target++
            source++
            offset = 0
            if (outcome !is ComponentResult.Consistent) break
        }
        if (target != source) {
            while (source < watching.size) {
                if (scan != null && ++steps > CANCELLATION_POLL_MAX_INTERVAL) {
                    if (stopped()) return outcome
                    steps = 1
                }
                charge(1L)
                watching[target++] = watching[source]
                if (scan != null) watching[source] = DEAD_WATCH
                source++
            }
            watching.truncateTo(target)
        }
        scan?.steps = steps
        return outcome
    }

    protected fun watchRank(literal: Int, host: ClauseWatchHost): Int = when (host.truth(literal)) {
        true -> Int.MAX_VALUE
        null -> Int.MAX_VALUE - 1
        false -> host.levelOf(literal)
    }

    companion object {
        const val DEAD_WATCH = -1L
        private const val BINARY_WATCH_BIT = Int.MIN_VALUE
        private const val CLAUSE_MASK = Int.MAX_VALUE

        fun packWatch(blocker: Int, clause: Int, binary: Boolean): Long {
            val low = if (binary) clause or BINARY_WATCH_BIT else clause
            return (blocker.toLong() shl 32) or (low.toLong() and 0xFFFF_FFFFL)
        }

        fun watchBlocker(entry: Long): Int = (entry ushr 32).toInt()
        fun watchClause(entry: Long): Int = entry.toInt() and CLAUSE_MASK
        fun watchIsBinary(entry: Long): Boolean = entry.toInt() < 0
    }
}
