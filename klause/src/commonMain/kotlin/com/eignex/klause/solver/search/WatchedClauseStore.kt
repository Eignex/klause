package com.eignex.klause.solver.search

import com.eignex.util.collections.IntArrayList

// Static clauses, retained for the lifetime of the store.
internal class WatchedClauseStore(
    initialClauses: Int,
    initialLiterals: Int,
    denseLiteralCapacity: Int = 0,
) : WatchedLiteralPool(initialLiterals.coerceAtLeast(8), denseLiteralCapacity, denseLiteralCapacity) {
    private var literalSize = 0
    private var clauseStarts = IntArray(initialClauses.coerceAtLeast(8) + 1)
    private var clauseCount = 0
    private val unitClauses = IntArrayList()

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
            addWatch(l0, blocker = l1, clause = index, binary = binary)
            addWatch(l1, blocker = l0, clause = index, binary = binary)
        }
    }

    private fun ensureClauseCapacity(required: Int) {
        if (required + 1 > clauseStarts.size) {
            var next = clauseStarts.size
            while (next < required + 1) next = maxOf(next * 2, required + 1)
            clauseStarts = clauseStarts.copyOf(next)
        }
    }

    fun attach(index: Int, host: ClauseWatchHost): ComponentResult {
        val start = clauseStarts[index]
        val end = clauseStarts[index + 1]
        orderWatches(start, end, host) {}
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
        val watching = watchesOf(falsified) ?: return ComponentResult.Consistent
        return propagateWatches(
            falsified, watching,
            admit = { true },
            truth = { literal -> host.truth(literal)?.let { if (it) 1 else 0 } ?: -1 },
            isFalse = { host.truth(it) == false },
            charge = {},
            startOf = { clauseStarts[it] },
            endOf = { index, _ -> clauseStarts[index + 1] },
            imply = { index, literal -> host.implied(index, literal) },
            conflict = { index -> host.conflicted(index) },
        )
    }

    // Copied because the watch machinery reorders the stored literals.
    fun explanationOf(index: Int): SearchExplanation =
        SearchExplanation(literalPool.copyOfRange(clauseStarts[index], clauseStarts[index + 1]))
}
