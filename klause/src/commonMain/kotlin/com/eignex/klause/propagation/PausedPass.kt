package com.eignex.klause.propagation

// Keeps a propagation pass that outlives the work one grant pays for. The pass is a sequence whose last element is
// its answer and whose null elements are pauses. Undo drops the pass, which has read a state that is gone.
internal class PausedPass : Trailed {
    // The pass to go on with, or null when the next one starts afresh.
    var steps: Iterator<Boolean?>? = null
        private set

    // Runs the pass to its answer, or keeps it and interrupts the propagation.
    fun advance(state: PropagationState, steps: Iterator<Boolean?>): Boolean {
        val result = steps.next()
        if (result != null) {
            drop()
            return result
        }
        // The trail holds the slot instead of the pass, so it never owns the arrays of the pass.
        if (this.steps == null && state.undoLogging) state.logReversible(this)
        this.steps = steps
        throw FinitePropagationInterrupted()
    }

    fun drop() {
        steps = null
    }

    override fun restore() = drop()
}

// Retries an operation of a pass in each new grant until one covers it. Suspending inside the inline operation keeps
// the cursors of a sort around it. A bound committed before the interruption is safe to state again.
internal suspend inline fun <T> SequenceScope<Boolean?>.funded(operation: () -> T): T {
    while (true) {
        try {
            return operation()
        } catch (_: FinitePropagationInterrupted) {
            yield(null)
        }
    }
}
