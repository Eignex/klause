package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.storage.borrowBackingArray

// The least activity Σ c(i)·b(i) of a word-safe row `Σ c(i)·x(i) ≤ bound`, where b(i) is the bound of x(i) that
// minimizes its term. Every write is trailed, so undo restores the activity together with the bounds it sums.
// It starts from baseline bounds; while unsynced, the first fire sums the live bounds on the trail, and an undo past
// that fire leaves it unsynced again instead of summing bounds tighter than the restored ones. Baseline bounds must
// keep every partial sum within a word. The widest baseline term bounds every live term, so slack at least [widest]
// leaves nothing to tighten.
internal open class MinimumRowActivity(
    private val state: PropagationState,
    private val coeffs: LongArray,
    private val vars: IntArray,
    private val seen: LongArray,
    initialMinimum: Long,
    private val widest: Long,
    initialSynced: Boolean,
) : Trailed {
    // The activity of the bounds last summed; exact for the live bounds once [synced].
    var minimum = initialMinimum
        private set

    var synced = initialSynced
        private set

    private val priorTerm = IntArrayList()
    private val priorBound = LongArrayList()
    private val priorMinimum = LongArrayList()

    // Whether no bound of the row can tighten at [bound] with the summed activity.
    fun slackCovers(bound: Long): Boolean {
        val slack = bound - minimum
        // Overflow of the difference means the activity lies below the bound by more than any term spans.
        return minimum <= bound && (slack >= widest || ((bound xor minimum) and (bound xor slack)) < 0L)
    }

    // Sum term [term] at its live minimizing bound; false when that bound did not move.
    fun advance(term: Int): Boolean {
        val variable = vars[term]
        val coefficient = coeffs[term]
        val bound = if (variable >= 0) {
            val domain = state.intDomains[variable]
            minimizingBound(coefficient, domain.min, domain.max)
        } else {
            val b = rowBoolVar(variable)
            if (state.boolAssignedAt(b)) {
                if (state.boolValueAt(b)) 1L else 0L
            } else {
                if (coefficient > 0L) 0L else 1L
            }
        }
        return move(term, bound)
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

    final override fun restore() {
        val last = priorTerm.size - 1
        val term = priorTerm[last]
        if (term == SYNC) synced = false else seen[term] = priorBound[last]
        minimum = priorMinimum[last]
        priorTerm.truncateTo(last)
        priorBound.truncateTo(last)
        priorMinimum.truncateTo(last)
    }

    open fun sharingMemory(sample: SharingMemoryObservation, protected: Boolean) {
        sample.owned(this, 2L * Long.SIZE_BYTES + 1L, protected)
        sample.owned(seen, seen.size.toLong() * Long.SIZE_BYTES, protected)
        val terms = priorTerm.borrowBackingArray()
        val bounds = priorBound.borrowBackingArray()
        val minima = priorMinimum.borrowBackingArray()
        sample.owned(terms, terms.size.toLong() * Int.SIZE_BYTES, protected)
        sample.owned(bounds, bounds.size.toLong() * Long.SIZE_BYTES, protected)
        sample.owned(minima, minima.size.toLong() * Long.SIZE_BYTES, protected)
    }

    companion object {
        private const val SYNC = -1

        // The unsynced activity over root bounds, whose word fit [LearnedIntegerPropagator] verifies at admission.
        fun overRoot(state: PropagationState, coeffs: LongArray, vars: IntArray): MinimumRowActivity {
            val seen = LongArray(vars.size)
            var minimum = 0L
            var widest = 0L
            state.work += vars.size.toLong()
            for (index in vars.indices) {
                val domain = state.rowRootDomain(vars[index])
                val coefficient = coeffs[index]
                seen[index] = minimizingBound(coefficient, domain.min, domain.max)
                minimum += coefficient * seen[index]
                val width = (if (coefficient < 0L) -coefficient else coefficient) * (domain.max - domain.min)
                if (width > widest) widest = width
            }
            return MinimumRowActivity(state, coeffs, vars, seen, minimum, widest, initialSynced = false)
        }
    }
}

internal fun minimizingBound(coefficient: Long, min: Long, max: Long): Long = if (coefficient > 0L) min else max
