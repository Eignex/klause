package com.eignex.klause.localsearch

import com.eignex.util.collections.IntSwapSet
import kotlin.random.Random

internal class LocalSearchViolations(private val numFactors: Int, dense: IntSwapSet?) {
    private var clauses = if (dense == null) ClauseViolations(numFactors) else null
    var dense: IntSwapSet? = dense
        private set

    val size: Int get() = dense?.size ?: checkNotNull(clauses).size

    fun asSwapSet(): IntSwapSet {
        dense?.let { return it }
        val set = IntSwapSet(numFactors)
        forEach { set.add(it) }
        dense = set
        clauses = null
        return set
    }

    fun isEmpty(): Boolean = size == 0

    fun contains(id: Int): Boolean = dense?.contains(id) ?: checkNotNull(clauses).contains(id)

    fun add(id: Int) {
        dense?.let { it.add(id) } ?: checkNotNull(clauses).update(id, true)
    }

    fun remove(id: Int) {
        dense?.let { it.remove(id) } ?: checkNotNull(clauses).update(id, false)
    }

    fun clear() {
        dense?.clear() ?: checkNotNull(clauses).clear()
    }

    fun random(rng: Random): Int = dense?.random(rng) ?: checkNotNull(clauses).atRank(rng.nextInt(size))

    inline fun forEach(action: (Int) -> Unit) {
        val set = dense
        if (set != null) set.forEach(action) else checkNotNull(clauses).forEach(action)
    }
}
