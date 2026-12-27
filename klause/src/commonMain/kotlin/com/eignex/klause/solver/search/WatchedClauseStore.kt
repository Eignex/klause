package com.eignex.klause.solver.search

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap

// The store owns the watch invariant; the host owns what an implication or a conflict means.
internal interface ClauseWatchHost {
    fun truth(literal: Int): Boolean?

    // 0 when the literal's variable is unassigned.
    fun levelOf(literal: Int): Int

    fun implied(clause: Int, literal: Int): ComponentResult

    fun conflicted(clause: Int): ComponentResult
}

// Watched literals sit at positions zero and one, with blocker literals packed in watch postings so satisfied
// clauses skip clause-pool reads. Two-watched-literal scheme of Moskewicz, Madigan, Zhao, Zhang and Malik,
// "Chaff: Engineering an Efficient SAT Solver", DAC 2001, https://doi.org/10.1145/378239.379017.
internal class WatchedClauseStore(
    initialClauses: Int,
    initialLiterals: Int,
    denseLiteralCapacity: Int = 0,
) {
    private var literalPool = IntArray(initialLiterals.coerceAtLeast(8))
    private var literalSize = 0
    private var clauseStarts = IntArray(initialClauses.coerceAtLeast(8) + 1)
    private var clauseCount = 0
    private val denseWatchers: Array<LongArrayList?>? =
        if (denseLiteralCapacity > 0) arrayOfNulls(denseLiteralCapacity) else null
    private var sparseWatchers: MutableIntObjectMap<LongArrayList>? =
        if (denseLiteralCapacity > 0) null else MutableIntObjectMap()
    private val unitClauses = IntArrayList()

    private fun watchersOf(literal: Int): LongArrayList? {
        val dense = denseWatchers
        if (dense != null && literal in dense.indices) return dense[literal]
        return sparseWatchers?.get(literal)
    }

    private fun addWatcher(literal: Int, blocker: Int, index: Int, binary: Boolean) {
        val dense = denseWatchers
        val list = if (dense != null && literal in dense.indices) {
            dense[literal] ?: LongArrayList(INITIAL_WATCH_CAPACITY).also { dense[literal] = it }
        } else {
            val sparse = sparseWatchers ?: MutableIntObjectMap<LongArrayList>().also { sparseWatchers = it }
            sparse.getOrPut(literal) { LongArrayList(INITIAL_WATCH_CAPACITY) }
        }
        list.add(packWatch(blocker, index, binary))
    }

    // Retains the clause unwatched, or returns -1 when it is empty. Watches depend on the assignment when the
    // clause is first examined, so attaching is a separate step.
    fun add(literals: IntArray): Int {
        if (literals.isEmpty()) return -1
        val index = clauseCount
        ensureClauseCapacity(index + 1)
        ensureLiteralCapacity(literalSize + literals.size)
        literals.copyInto(literalPool, literalSize)
        literalSize += literals.size
        clauseStarts[index + 1] = literalSize
        clauseCount = index + 1
        return index
    }

    private fun watch(index: Int) {
        val start = clauseStarts[index]
        val length = clauseStarts[index + 1] - start
        if (length == 1) {
            unitClauses.add(index)
        } else {
            val l0 = literalPool[start]
            val l1 = literalPool[start + 1]
            val binary = length == 2
            addWatcher(l0, blocker = l1, index = index, binary = binary)
            addWatcher(l1, blocker = l0, index = index, binary = binary)
        }
    }

    private fun ensureClauseCapacity(required: Int) {
        if (required + 1 > clauseStarts.size) {
            var next = clauseStarts.size
            while (next < required + 1) next = maxOf(next * 2, required + 1)
            clauseStarts = clauseStarts.copyOf(next)
        }
    }

    private fun ensureLiteralCapacity(required: Int) {
        if (required <= literalPool.size) return
        var next = literalPool.size
        while (next < required) {
            val doubled = next * 2
            next = if (doubled > next) doubled else required
        }
        literalPool = literalPool.copyOf(next)
    }

    fun attach(index: Int, host: ClauseWatchHost): ComponentResult {
        val start = clauseStarts[index]
        val end = clauseStarts[index + 1]
        orderWatches(start, end, host)
        watch(index)
        val watched = literalPool[start]
        val watchedTruth = host.truth(watched)
        if (watchedTruth == true) return ComponentResult.Consistent
        if (watchedTruth == false) return host.conflicted(index)
        if (end - start > 1 && host.truth(literalPool[start + 1]) != false) return ComponentResult.Consistent
        return host.implied(index, watched)
    }

    // A unit clause is woken by no assignment, so callers run this whenever a retraction may have
    // unassigned a unit literal. Returns the first non-consistent result so the caller can stay pending.
    fun propagateUnits(host: ClauseWatchHost, cancelled: () -> Boolean = { false }): ComponentResult {
        for (i in 0 until unitClauses.size) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return ComponentResult.Indeterminate
            val index = unitClauses[i]
            val literal = literalPool[clauseStarts[index]]
            when (host.truth(literal)) {
                true -> Unit

                false -> return host.conflicted(index)

                null -> {
                    val result = host.implied(index, literal)
                    if (result !is ComponentResult.Consistent) return result
                }
            }
        }
        return ComponentResult.Consistent
    }

    fun propagate(falsified: Int, host: ClauseWatchHost): ComponentResult {
        val watching = watchersOf(falsified) ?: return ComponentResult.Consistent
        var source = 0
        var target = 0
        var outcome: ComponentResult = ComponentResult.Consistent
        while (source < watching.size) {
            val entry = watching[source++]
            val blocker = watchBlocker(entry)
            val blockerTruth = host.truth(blocker)
            if (blockerTruth == true) {
                watching[target++] = entry
                continue
            }
            val index = watchClauseIndex(entry)
            if (watchIsBinary(entry)) {
                watching[target++] = entry
                outcome = if (blockerTruth == false) host.conflicted(index) else host.implied(index, blocker)
                if (outcome !is ComponentResult.Consistent) break
                continue
            }
            val start = clauseStarts[index]
            val end = clauseStarts[index + 1]
            if (literalPool[start] == falsified) {
                literalPool[start] = literalPool[start + 1]
                literalPool[start + 1] = falsified
            }
            val other = literalPool[start]
            val otherTruth = if (other == blocker) blockerTruth else host.truth(other)
            if (otherTruth == true) {
                watching[target++] = packWatch(other, index, binary = false)
                continue
            }
            val replacement = replacementWatch(start, end, host)
            if (replacement >= 0) {
                val moved = literalPool[replacement]
                literalPool[start + 1] = moved
                literalPool[replacement] = falsified
                addWatcher(moved, blocker = other, index = index, binary = false)
                continue
            }
            watching[target++] = packWatch(other, index, binary = false)
            outcome = if (otherTruth == false) {
                host.conflicted(index)
            } else {
                host.implied(index, other)
            }
            if (outcome !is ComponentResult.Consistent) break
        }
        while (source < watching.size) watching[target++] = watching[source++]
        watching.truncateTo(target)
        return outcome
    }

    // Copied because the watch machinery reorders the stored literals.
    fun explanationOf(index: Int): SearchExplanation =
        SearchExplanation(literalPool.copyOfRange(clauseStarts[index], clauseStarts[index + 1]))

    // Among falsified literals the deepest is preferred: it is unassigned first, so the watch stays
    // valid after a backjump.
    private fun orderWatches(start: Int, end: Int, host: ClauseWatchHost) {
        val slots = minOf(2, end - start)
        for (slot in 0 until slots) {
            var best = start + slot
            var bestRank = watchRank(literalPool[best], host)
            for (candidate in start + slot + 1 until end) {
                val rank = watchRank(literalPool[candidate], host)
                if (rank > bestRank) {
                    best = candidate
                    bestRank = rank
                }
            }
            val swapped = literalPool[start + slot]
            literalPool[start + slot] = literalPool[best]
            literalPool[best] = swapped
        }
    }

    private fun watchRank(literal: Int, host: ClauseWatchHost): Int = when (host.truth(literal)) {
        true -> SATISFIED_WATCH_RANK
        null -> UNASSIGNED_WATCH_RANK
        false -> host.levelOf(literal)
    }

    private fun replacementWatch(start: Int, end: Int, host: ClauseWatchHost): Int {
        for (position in start + 2 until end) {
            if (host.truth(literalPool[position]) != false) return position
        }
        return -1
    }

    private companion object {
        const val UNASSIGNED_WATCH_RANK = Int.MAX_VALUE - 1
        const val SATISFIED_WATCH_RANK = Int.MAX_VALUE
        const val BINARY_WATCH_BIT = Int.MIN_VALUE
        const val CLAUSE_INDEX_MASK = Int.MAX_VALUE

        fun packWatch(blocker: Int, index: Int, binary: Boolean): Long {
            val low = if (binary) index or BINARY_WATCH_BIT else index
            return (blocker.toLong() shl 32) or (low.toLong() and 0xFFFF_FFFFL)
        }

        fun watchBlocker(entry: Long): Int = (entry ushr 32).toInt()
        fun watchClauseIndex(entry: Long): Int = entry.toInt() and CLAUSE_INDEX_MASK
        fun watchIsBinary(entry: Long): Boolean = entry.toInt() < 0
    }
}
