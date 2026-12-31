package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.util.collections.IntArrayList

/**
 * Read-only view of live discrete variable domains during search.
 *
 * Engines that inspect live bounds without mutating propagation state read through this view.
 */
interface DomainView {
    /** The problem whose variable coordinates this view indexes. */
    val problem: Problem

    /** Current search decision depth; `0` at the root. */
    val decisionLevel: Int

    /** Current live finite domain of integer variable [v]. */
    fun intDomain(v: Int): IntDomain

    /** Current truth value of Boolean variable [v], or `null` when unassigned. */
    fun boolValue(v: Int): Boolean?
}

/**
 * Read-only view of live discrete domains together with their bound and equality literals,
 * enabling external engines to translate certificates into Boolean premise clauses.
 */
interface DomainPremiseView : DomainView {
    /** Literal representing `[v] == [value]`, or its negation when [positive] is false. */
    fun equalityLit(v: Int, value: Long, positive: Boolean): Int

    /** Literal representing `[v] >= [threshold]`, or its negation when [positive] is false. */
    fun boundGeLit(v: Int, threshold: Long, positive: Boolean): Int

    /** Literal representing `[v] <= [threshold]`, or its negation when [positive] is false. */
    fun boundLeLit(v: Int, threshold: Long, positive: Boolean): Int
}

// Receives premises one at a time: a literal false now, or an integer bound that holds now.
@InternalKlauseApi
interface PremiseSink {
    fun literal(literal: Int)
    fun bound(variable: Int, upper: Boolean, endpoint: Long)
}

// The premises of a deduction no factor owns, kept as a lazy reason payload: literals, each false when the deduction is
// made, then the integer bounds `v <= e` or `v >= e` it reads, each holding then. Bound atoms are allocated only when
// analysis builds the reason, at the endpoint recorded here, so the reason cites each bound at the strength the
// deduction used whatever the domain reads later.
@InternalKlauseApi
class PremiseList : PremiseSink {
    val literals = IntArrayList()
    private val bounds = IntArrayList()

    override fun literal(literal: Int) {
        literals.add(literal)
    }

    override fun bound(variable: Int, upper: Boolean, endpoint: Long) {
        bounds.add((variable shl 1) or (if (upper) 1 else 0))
        bounds.add((endpoint ushr Int.SIZE_BITS).toInt())
        bounds.add(endpoint.toInt())
    }

    fun clear() {
        literals.clear()
        bounds.clear()
    }

    fun payload(): IntArray {
        val out = IntArray(1 + literals.size + bounds.size)
        out[0] = literals.size
        for (i in 0 until literals.size) out[1 + i] = literals[i]
        for (i in 0 until bounds.size) out[1 + literals.size + i] = bounds[i]
        return out
    }
}
