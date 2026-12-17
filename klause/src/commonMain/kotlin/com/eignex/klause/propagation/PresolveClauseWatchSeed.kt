package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem

private const val MAX_FLAT_WATCH_ARRAY = Int.MAX_VALUE - 8

// Base postings share the source clauses for blockers and need only one factor ID per watch.
internal class PresolveClauseWatchSeed private constructor(
    private val factors: Array<Factor>,
    private val offsets: IntArray,
    private val postings: IntArray,
) {
    val constructionWork: Long get() = 2L * factors.size + 2L * postings.size + offsets.size

    fun size(literal: Int): Int = offsets[literal + 1] - offsets[literal]

    fun factorAt(literal: Int, position: Int): Int = postings[offsets[literal] + position]

    fun blockerAt(literal: Int, position: Int): Int {
        val literals = (factors[factorAt(literal, position)] as Clause).literals
        return when {
            literals.size == 1 -> NO_BLOCKER
            literals[0] == literal -> literals[1]
            else -> literals[0]
        }
    }

    inline fun forEach(literal: Int, charge: (Int) -> Unit, visit: (factor: Int, blocker: Int) -> Unit) {
        val end = offsets[literal + 1]
        val start = offsets[literal]
        charge(end - start)
        for (index in start until end) {
            val factor = postings[index]
            val literals = (factors[factor] as Clause).literals
            val blocker = when {
                literals.size == 1 -> NO_BLOCKER
                literals[0] == literal -> literals[1]
                else -> literals[0]
            }
            visit(factor, blocker)
        }
    }

    companion object {
        // A flat index requires both ranges and postings to fit Int-indexed arrays.
        // The paged watcher index also covers bases too large for this layout.
        fun create(problem: Problem): PresolveClauseWatchSeed? {
            val rangeCount = 2L * problem.numBoolVars + 1
            if (rangeCount > MAX_FLAT_WATCH_ARRAY) return null
            val offsets = IntArray(rangeCount.toInt())
            var postingCount = 0L
            for (factor in problem.factors) {
                val literals = (factor as Clause).literals
                offsets[literals[0]]++
                postingCount++
                if (literals.size > 1) {
                    offsets[literals[1]]++
                    postingCount++
                }
            }
            if (postingCount > MAX_FLAT_WATCH_ARRAY) return null
            var end = 0
            for (literal in offsets.indices) {
                end += offsets[literal]
                offsets[literal] = end
            }
            val postings = IntArray(postingCount.toInt())
            // Fill from each range's end to keep factor order and leave its start in offsets.
            for (id in problem.factors.indices.reversed()) {
                val literals = (problem.factors[id] as Clause).literals
                postings[--offsets[literals[0]]] = id
                if (literals.size > 1) postings[--offsets[literals[1]]] = id
            }
            return PresolveClauseWatchSeed(problem.factors, offsets, postings)
        }
    }
}
