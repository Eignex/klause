package com.eignex.klause.solver.search

import com.eignex.util.collections.IntArrayList

// Static clauses, retained for the lifetime of the store.
internal class WatchedClauseStore(denseLiteralCapacity: Int = 0) :
    WatchedLiteralPool(denseLiteralCapacity, denseLiteralCapacity) {
    private val unitClauses = IntArrayList()

    // Retains the clause unwatched, or returns -1 when it is empty. Watches depend on the assignment when the
    // clause is first examined, so attaching is a separate step.
    fun add(literals: IntArray): Int {
        if (literals.isEmpty()) return -1
        clauses.add(literals)
        return clauses.size - 1
    }

    private fun watch(index: Int, literals: IntArray, start: Int, length: Int) {
        if (length == 1) {
            unitClauses.add(index)
        } else {
            val l0 = literals[start]
            val l1 = literals[start + 1]
            val binary = length == 2
            addWatch(l0, blocker = l1, clause = index, binary = binary)
            addWatch(l1, blocker = l0, clause = index, binary = binary)
        }
    }

    fun attach(index: Int, host: ClauseWatchHost): ComponentResult {
        val page = clauses.pageFor(index)
        val slot = index and ClausePages.PAGE_MASK
        val literals = page.slab
        val start = page.offsets[slot]
        val length = page.lengths[slot]
        orderWatches(literals, start, start + length, host) {}
        watch(index, literals, start, length)
        val watched = literals[start]
        val watchedTruth = host.truth(watched)
        if (watchedTruth == true) return ComponentResult.Consistent
        if (watchedTruth == false) return host.conflicted(index)
        if (length > 1 && host.truth(literals[start + 1]) != false) return ComponentResult.Consistent
        return host.implied(index, watched)
    }

    // A unit clause is woken by no assignment, so callers run this whenever a retraction may have
    // unassigned a unit literal. Returns the first non-consistent result so the caller can stay pending.
    fun propagateUnits(host: ClauseWatchHost, cancelled: () -> Boolean = { false }): ComponentResult {
        for (i in 0 until unitClauses.size) {
            if ((i and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return ComponentResult.Indeterminate
            val index = unitClauses[i]
            val literal = clauses.literalAt(index, 0)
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
            visit = {},
            live = { true },
            truth = { literal -> host.truth(literal)?.let { if (it) 1 else 0 } ?: -1 },
            isFalse = { host.truth(it) == false },
            charge = {},
            imply = { index, literal -> host.implied(index, literal) },
            conflict = { index -> host.conflicted(index) },
        )
    }

    // Copied because the watch machinery reorders the stored literals.
    fun explanationOf(index: Int): SearchExplanation = SearchExplanation(clauses[index])
}
