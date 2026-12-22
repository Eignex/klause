package com.eignex.klause.propagation

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray

// Called when a watched integer event fires on [term] before enqueuing the propagator; false skips the enqueue.
internal fun interface IntEventAdvisor {
    fun advise(state: PropagationState, term: Int): Boolean
}

// The subscribers of one integer event. An advised propagator keeps its advisor and the term the event moves beside
// its factor id, so delivering the event reaches its activity without a store lookup or a term search. The
// parallel columns exist once an advisor subscribes and always span the factor column's capacity.
internal class IntEventPosting {
    val factors = IntArrayList(1)
    private var advisors: Array<IntEventAdvisor?>? = null
    private var terms: IntArray? = null

    val size: Int get() = factors.size
    val capacity: Int get() = factors.borrowBackingArray().size
    val advisorCapacity: Int get() = advisors?.size ?: 0
    val termArray: IntArray? get() = terms

    fun factor(index: Int): Int = factors[index]

    fun advisor(index: Int): IntEventAdvisor? = advisors?.get(index)

    fun term(index: Int): Int = checkNotNull(terms)[index]

    fun add(factor: Int) {
        factors.add(factor)
        if (advisors != null) fitColumns()
    }

    fun add(factor: Int, advisor: IntEventAdvisor, term: Int) {
        factors.add(factor)
        fitColumns()
        checkNotNull(advisors)[size - 1] = advisor
        checkNotNull(terms)[size - 1] = term
    }

    fun removeAtSwap(index: Int) {
        val last = size - 1
        factors.removeAtSwap(index)
        val rows = advisors ?: return
        val positions = checkNotNull(terms)
        rows[index] = rows[last]
        positions[index] = positions[last]
        rows[last] = null
    }

    // Moves the entry at [from] to [to] under the renumbered [factor]; [to] never exceeds [from].
    fun keep(from: Int, to: Int, factor: Int) {
        factors[to] = factor
        val rows = advisors ?: return
        val positions = checkNotNull(terms)
        rows[to] = rows[from]
        positions[to] = positions[from]
    }

    fun truncateTo(newSize: Int) {
        advisors?.fill(null, newSize, size)
        factors.truncateTo(newSize)
    }

    fun trim() {
        factors.trim()
        advisors = advisors?.copyOf(capacity)
        terms = terms?.copyOf(capacity)
    }

    private fun fitColumns() {
        val width = capacity
        val rows = advisors
        if (rows != null && rows.size == width) return
        advisors = rows?.copyOf(width) ?: arrayOfNulls(width)
        terms = terms?.copyOf(width) ?: IntArray(width)
    }
}
