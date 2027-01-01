package com.eignex.klause.propagation

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.storage.borrowBackingArray

// Called when a watched integer event fires on [term] before enqueuing the propagator; false skips the enqueue.
internal fun interface IntEventAdvisor {
    fun advise(state: PropagationState, term: Int): Boolean
}

// The advisor and term move with the factor id so a wake needs no store lookup or term search.
internal class IntEventPosting {
    val factors = IntArrayList(1)
    private var advisors = arrayOfNulls<IntEventAdvisor>(capacity)
    private var terms = IntArray(capacity)

    val size: Int get() = factors.size
    val capacity: Int get() = factors.borrowBackingArray().size

    fun factor(index: Int): Int = factors[index]

    fun advisor(index: Int): IntEventAdvisor = checkNotNull(advisors[index])

    fun term(index: Int): Int = terms[index]

    fun add(factor: Int, advisor: IntEventAdvisor, term: Int) {
        factors.add(factor)
        if (advisors.size != capacity) resize()
        advisors[size - 1] = advisor
        terms[size - 1] = term
    }

    fun removeAtSwap(index: Int) {
        val last = size - 1
        factors.removeAtSwap(index)
        advisors[index] = advisors[last]
        terms[index] = terms[last]
        advisors[last] = null
    }

    // Moves the entry at [from] to [to] under the renumbered [factor]; [to] never exceeds [from].
    fun keep(from: Int, to: Int, factor: Int) {
        factors[to] = factor
        advisors[to] = advisors[from]
        terms[to] = terms[from]
    }

    fun truncateTo(newSize: Int) {
        advisors.fill(null, newSize, size)
        factors.truncateTo(newSize)
    }

    fun trim() {
        factors.trim()
        resize()
    }

    private fun resize() {
        advisors = advisors.copyOf(capacity)
        terms = terms.copyOf(capacity)
    }

    companion object {
        const val COLUMNS = 3L
    }
}
