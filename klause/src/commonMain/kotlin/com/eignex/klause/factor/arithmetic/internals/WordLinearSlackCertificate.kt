package com.eignex.klause.factor.arithmetic.internals

import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.arrays.binarySearchInt

internal class WordLinearSlackCertificate(terms: Int) {
    private val maxEntries = terms / (Int.SIZE_BITS - terms.countLeadingZeroBits() + 3)
    private var epoch = -1L
    private var margin = -1L
    private var trail = 0

    fun remember(state: PropagationState, margin: Long) {
        if (!state.undoLogging) return
        if (state.integerRowTrailEpoch == -1L) state.integerRowTrailEpoch = 0L
        this.margin = margin
        trail = state.undoTop
        epoch = state.integerRowTrailEpoch
    }

    fun invalidate() {
        margin = -1L
    }

    fun covers(state: PropagationState, coeffs: LongArray, vars: IntArray): Boolean {
        val end = state.undoTop
        if (margin < 0 || !state.undoLogging || epoch != state.integerRowTrailEpoch || end < trail ||
            end - trail > maxEntries
        ) return false

        // Narrowing cannot increase the widest term. Repeated changes to one bound overestimate the growth
        // in minimum activity, so a failed certificate only falls back to the full pass.
        var left = margin
        for (index in trail until end) {
            val before = state.undo.domain[index] ?: continue
            val variable = state.undo.varId[index]
            val term = vars.binarySearchInt(variable)
            if (term < 0) continue
            val coefficient = coeffs[term]
            val current = state.intDomains[variable]
            val delta = if (coefficient > 0) coefficient * (current.min - before.min) else
                coefficient * (current.max - before.max)
            if (delta < 0 || delta > left) return false
            left -= delta
        }
        trail = end
        margin = left
        return true
    }

    fun sharingMemory(sample: SharingMemoryObservation, protected: Boolean) {
        sample.owned(this, 2L * Long.SIZE_BYTES + 2 * Int.SIZE_BYTES, protected)
    }
}
