package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.storage.borrowBackingArray

// The least activity Σ c(i)·b(i) of a word-safe learned row `Σ c(i)·x(i) ≤ bound`, where b(i) is the bound of x(i)
// that minimizes its term. Every write is trailed, so undo restores the activity together with the bounds it sums.
// It starts from the root bounds and unsynced; the first fire sums the live bounds on the trail, and an undo past that
// fire leaves it unsynced again instead of summing bounds tighter than the restored ones. Root bounds keep every
// partial sum within a word, as [LearnedIntegerPropagator] verifies at admission.
internal class LearnedRowActivity private constructor(
    private val state: PropagationState,
    private val coeffs: LongArray,
    private val vars: IntArray,
    private val sortedVars: IntArray,
    private val sortedTerms: IntArray,
) : Trailed {
    private val seen = LongArray(vars.size)

    // The activity of the bounds last summed; exact for the live bounds once [synced].
    var minimum = 0L
        private set

    var synced = false
        private set

    // The widest root term bounds every live term, so slack at least this wide leaves nothing to tighten.
    private var widest = 0L

    private val priorTerm = IntArrayList()
    private val priorBound = LongArrayList()
    private val priorMinimum = LongArrayList()

    init {
        for (index in vars.indices) {
            val domain = state.rootDomains[vars[index]]
            val coefficient = coeffs[index]
            seen[index] = minimizingBound(coefficient, domain.min, domain.max)
            minimum += coefficient * seen[index]
            val width = (if (coefficient < 0L) -coefficient else coefficient) * (domain.max - domain.min)
            if (width > widest) widest = width
        }
    }

    // Whether no bound of the row can tighten at [bound] with the summed activity.
    fun slackCovers(bound: Long): Boolean {
        val slack = bound - minimum
        // Overflow of the difference means the activity lies below the bound by more than any term spans.
        return minimum <= bound && (slack >= widest || ((bound xor minimum) and (bound xor slack)) < 0L)
    }

    fun termOf(variable: Int): Int {
        var low = 0
        var high = sortedVars.size - 1
        while (low <= high) {
            state.work++
            val middle = (low + high) ushr 1
            val value = sortedVars[middle]
            when {
                value < variable -> low = middle + 1
                value > variable -> high = middle - 1
                else -> return sortedTerms[middle]
            }
        }
        return -1
    }

    // Sum term [term] at its live minimizing bound; false when that bound did not move.
    fun advance(term: Int): Boolean {
        val domain = state.intDomains[vars[term]]
        return move(term, minimizingBound(coeffs[term], domain.min, domain.max))
    }

    // Sum every term at its live bound. An interrupted sync stays unsynced with each moved term summed exactly.
    fun sync() {
        for (term in vars.indices) {
            state.checkFiniteWork()
            advance(term)
        }
        if (synced) return
        log(SYNC, 0L)
        synced = true
    }

    private fun move(term: Int, bound: Long): Boolean {
        val previous = seen[term]
        if (previous == bound) return false
        log(term, previous)
        seen[term] = bound
        minimum += coeffs[term] * (bound - previous)
        return true
    }

    private fun log(term: Int, bound: Long) {
        if (!state.undoLogging) return
        priorTerm.add(term)
        priorBound.add(bound)
        priorMinimum.add(minimum)
        state.logReversible(this)
    }

    override fun restore() {
        val last = priorTerm.size - 1
        val term = priorTerm[last]
        if (term == SYNC) synced = false else seen[term] = priorBound[last]
        minimum = priorMinimum[last]
        priorTerm.truncateTo(last)
        priorBound.truncateTo(last)
        priorMinimum.truncateTo(last)
    }

    fun sharingMemory(sample: SharingMemoryObservation, protected: Boolean) {
        sample.owned(this, 2L * Long.SIZE_BYTES + 1L, protected)
        sample.owned(seen, seen.size.toLong() * Long.SIZE_BYTES, protected)
        sample.owned(sortedVars, sortedVars.size.toLong() * Int.SIZE_BYTES, protected)
        sample.owned(sortedTerms, sortedTerms.size.toLong() * Int.SIZE_BYTES, protected)
        val terms = priorTerm.borrowBackingArray()
        val bounds = priorBound.borrowBackingArray()
        val minima = priorMinimum.borrowBackingArray()
        sample.owned(terms, terms.size.toLong() * Int.SIZE_BYTES, protected)
        sample.owned(bounds, bounds.size.toLong() * Long.SIZE_BYTES, protected)
        sample.owned(minima, minima.size.toLong() * Long.SIZE_BYTES, protected)
    }

    companion object {
        private const val SYNC = -1

        private fun minimizingBound(coefficient: Long, min: Long, max: Long): Long = if (coefficient > 0L) min else max

        // The activity of a row over distinct [vars], or null when a variable repeats.
        fun of(state: PropagationState, coeffs: LongArray, vars: IntArray): LearnedRowActivity? {
            val order = vars.indices.sortedBy { vars[it] }
            state.work += vars.size.toLong()
            val sortedVars = IntArray(vars.size) { vars[order[it]] }
            for (index in 1 until sortedVars.size) if (sortedVars[index] == sortedVars[index - 1]) return null
            return LearnedRowActivity(state, coeffs, vars, sortedVars, IntArray(vars.size) { order[it] })
        }
    }
}
