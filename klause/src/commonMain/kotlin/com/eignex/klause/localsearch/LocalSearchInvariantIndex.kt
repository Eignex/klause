package com.eignex.klause.localsearch

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.ClauseInvariant
import com.eignex.klause.ir.Factor

/** Uniform pages retain one scorer for runs of factors sharing a stateless invariant. */
internal class LocalSearchInvariantIndex(factorCount: Int) {
    private val dense = arrayOfNulls<Array<Invariant>>(pageCount(factorCount))
    private val uniform = arrayOfNulls<Invariant>(dense.size)
    private val size = factorCount

    val array: Array<out Invariant> by lazy { Array(size) { this[it] } }
    var clauseOnly: Boolean = true
        private set
    private var maxClauseSize: Int = 0
    val narrowClauseCounts: Boolean get() = clauseOnly && maxClauseSize <= UByte.MAX_VALUE.toInt()

    var hasSteppedInvariants: Boolean = false
        private set

    operator fun get(factor: Int): Invariant {
        val page = factor / PROJECTION_BATCH
        return dense[page]?.get(factor % PROJECTION_BATCH) ?: checkNotNull(uniform[page])
    }

    // Factors are appended in source order before the shared projection is published.
    fun append(factor: Int, source: Factor, invariant: Invariant) {
        val page = factor / PROJECTION_BATCH
        val offset = factor % PROJECTION_BATCH
        if (invariant === ClauseInvariant && source is Clause) {
            maxClauseSize = maxOf(maxClauseSize, source.size)
        } else {
            clauseOnly = false
        }
        if (invariant is SteppedIntInvariant) hasSteppedInvariants = true
        val slots = dense[page]
        if (slots != null) {
            slots[offset] = invariant
        } else if (offset == 0) {
            uniform[page] = invariant
        } else {
            val typical = checkNotNull(uniform[page])
            if (invariant !== typical) {
                val length = minOf(PROJECTION_BATCH, size - (factor - offset))
                dense[page] = Array(length) { typical }.also { it[offset] = invariant }
            }
        }
    }

    private companion object {
        fun pageCount(size: Int): Int = if (size == 0) 0 else (size - 1) / PROJECTION_BATCH + 1
    }
}
