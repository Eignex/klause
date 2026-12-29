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

    protected open fun physical(index: Int): Int = index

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
    ): ComponentResult {
        var source = 0
        var target = 0
        var outcome: ComponentResult = ComponentResult.Consistent
        while (source < watching.size) {
            val entry = watching[source++]
            if (!admit(entry)) continue
            val blocker = watchBlocker(entry)
            val blockerTruth = truth(blocker)
            if (blockerTruth == 1) {
                if (target != source - 1) watching[target] = entry
                target++
                continue
            }
            val clause = watchClause(entry)
            if (watchIsBinary(entry)) {
                if (target != source - 1) watching[target] = entry
                target++
                outcome = if (blockerTruth == 0) conflict(clause) else imply(clause, blocker)
                if (outcome !is ComponentResult.Consistent) break
                continue
            }
            val start = startOf(clause)
            val end = endOf(clause, start)
            if (literalPool[physical(start)] == falsified) {
                literalPool[physical(start)] = literalPool[physical(start + 1)]
                literalPool[physical(start + 1)] = falsified
            }
            val other = literalPool[physical(start)]
            val otherTruth = if (other == blocker) blockerTruth else truth(other)
            if (otherTruth == 1) {
                watching[target++] = packWatch(other, clause, binary = false)
                continue
            }
            var replacement = -1
            for (position in start + 2 until end) {
                charge(1L)
                if (!isFalse(literalPool[physical(position)])) {
                    replacement = position
                    break
                }
            }
            if (replacement >= 0) {
                val moved = literalPool[physical(replacement)]
                literalPool[physical(start + 1)] = moved
                literalPool[physical(replacement)] = falsified
                charge(2L)
                addWatch(moved, blocker = other, clause = clause, binary = false)
                continue
            }
            watching[target++] = packWatch(other, clause, binary = false)
            outcome = if (otherTruth == 0) conflict(clause) else imply(clause, other)
            if (outcome !is ComponentResult.Consistent) break
        }
        if (target != source) {
            val remaining = watching.size - source
            if (remaining > 0) {
                charge(remaining.toLong())
                while (source < watching.size) watching[target++] = watching[source++]
            }
            watching.truncateTo(target)
        }
        return outcome
    }

    protected fun watchRank(literal: Int, host: ClauseWatchHost): Int = when (host.truth(literal)) {
        true -> Int.MAX_VALUE
        null -> Int.MAX_VALUE - 1
        false -> host.levelOf(literal)
    }

    companion object {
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
