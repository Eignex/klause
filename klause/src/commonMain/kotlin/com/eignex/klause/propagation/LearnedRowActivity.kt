package com.eignex.klause.propagation

import com.eignex.klause.util.SharingMemoryObservation

// The least activity Σ c(i)·b(i) of a word-safe learned row `Σ c(i)·x(i) ≤ bound`, where b(i) is the bound of x(i)
// that minimizes its term. It starts from the root bounds and unsynced; the first fire sums the live bounds.
// Backtracking only loosens bounds and every tightening reaches [advance], so a synced sum never falls below the
// live one: slack it leaves is there, and only a row it shows as tight needs [refresh]. Undo therefore leaves the
// sum alone, which spares the many rows with slack to spare a trail entry per moved bound. Root bounds keep every
// partial sum within a word, as [LearnedIntegerPropagator] verifies at admission.
internal class LearnedRowActivity(
    private val state: PropagationState,
    private val coeffs: LongArray,
    private val vars: IntArray,
) {
    private val seen = LongArray(vars.size)

    // The activity of the bounds last summed: at least the live activity once [synced], equal to it while [exact].
    var minimum = 0L
        private set

    var synced = false
        private set

    private var summedAt = 0L

    // Whether no undo has loosened a bound since every term was last summed.
    val exact: Boolean get() = synced && summedAt == state.undoEpoch

    // The widest root term bounds every live term, so slack at least this wide leaves nothing to tighten.
    private var widest = 0L

    init {
        state.work += vars.size.toLong()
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

    // Sum term [term] at its live minimizing bound; false when that bound did not move.
    fun advance(term: Int): Boolean {
        val domain = state.intDomains[vars[term]]
        val bound = minimizingBound(coeffs[term], domain.min, domain.max)
        val previous = seen[term]
        if (previous == bound) return false
        seen[term] = bound
        minimum += coeffs[term] * (bound - previous)
        return true
    }

    // Sum every term at its live bound within one event delivery, which has no cancellation point.
    fun refresh() {
        state.work += vars.size.toLong()
        for (term in vars.indices) advance(term)
        summedAt = state.undoEpoch
    }

    // Sum every term at its live bound. An interrupted sync leaves the row as it was, each moved term summed exactly.
    fun sync() {
        for (term in vars.indices) {
            state.checkFiniteWork()
            advance(term)
        }
        summedAt = state.undoEpoch
        synced = true
    }

    fun sharingMemory(sample: SharingMemoryObservation, protected: Boolean) {
        sample.owned(this, 3L * Long.SIZE_BYTES + 1L, protected)
        sample.owned(seen, seen.size.toLong() * Long.SIZE_BYTES, protected)
    }

    private companion object {
        private fun minimizingBound(coefficient: Long, min: Long, max: Long): Long = if (coefficient > 0L) min else max
    }
}
