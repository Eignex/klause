package com.eignex.klause.propagation

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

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

    // Whether no bound of the row can tighten at [bound] with the summed activity.
    fun slackCovers(bound: Long): Boolean {
        val slack = bound - minimum
        // Overflow of the difference means the activity lies below the bound by more than any term spans.
        return minimum <= bound && (slack >= widest || ((bound xor minimum) and (bound xor slack)) < 0L)
    }

    fun advanceInt(term: Int): Boolean {
        val domain = state.intDomains[vars[term]]
        return move(term, minimizingBound(coeffs[term], domain.min, domain.max))
    }

    // The Boolean watch fires only for the assignment that raises the least activity.
    fun advanceBool(term: Int): Boolean = move(term, if (coeffs[term] < 0L) 0L else 1L)

    // Sum every term at its live bound. An interrupted sync stays unsynced with each moved term summed exactly.
    fun sync() {
        for (term in vars.indices) {
            state.checkFiniteWork()
            val variable = vars[term]
            if (variable >= 0) {
                advanceInt(term)
            } else {
                val b = rowBoolVar(variable)
                val value = if (state.boolAssignedAt(b)) state.boolValueAt(b) else coeffs[term] <= 0L
                move(term, if (value) 1L else 0L)
            }
        }
        if (synced) return
        log(SYNC, 0L)
        synced = true
    }

    private fun move(term: Int, bound: Long): Boolean {
        val previous = seen[term]
        if (previous == bound) return false
        log(term, previous)
        changeBound(term, previous, bound)
        return true
    }

    // Undo runs in reverse order, so the current bound is the one installed by the matching move.
    private fun changeBound(term: Int, previous: Long, bound: Long) {
        minimum += coeffs[term] * (bound - previous)
        seen[term] = bound
    }

    private fun log(term: Int, bound: Long) {
        if (!state.undoLogging) return
        priorTerm.add(term)
        priorBound.add(bound)
        state.logReversible(this)
    }

    final override fun restore() {
        val last = priorTerm.size - 1
        val term = priorTerm[last]
        if (term == SYNC) synced = false else changeBound(term, seen[term], priorBound[last])
        priorTerm.truncateTo(last)
        priorBound.truncateTo(last)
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
