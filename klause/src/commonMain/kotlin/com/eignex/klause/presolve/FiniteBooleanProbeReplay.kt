package com.eignex.klause.presolve

import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.recordBooleanProbeImplications
import com.eignex.klause.util.ExecutionControl

// Probing can lend its Boolean implications to the next graph analysis for the same baked root.
internal class FiniteBooleanProbeReplay {
    private var completed: Recording? = null

    fun clear() {
        completed = null
    }

    fun publish(recording: Recording) {
        if (recording.complete) completed = recording
    }

    fun take(problem: BakedProblem, maxCandidates: Int): Recording? {
        val recording = completed
        completed = null
        return recording?.takeIf { it.problem === problem && it.maxCandidates == maxCandidates }
    }

    private class Consequences(
        val variable: Int,
        val positiveKeys: IntArray,
        val positiveValues: BooleanArray,
        val negativeKeys: IntArray,
        val negativeValues: BooleanArray,
    )

    class Recording(
        val problem: BakedProblem,
        val maxCandidates: Int,
        private val candidateCount: Int,
    ) {
        private val consequences = ArrayList<Consequences>(candidateCount)
        private var recorded = 0
        private var remainingKeys = problem.numBoolVars.toLong() + problem.numFactors

        val complete: Boolean get() = recorded == candidateCount

        fun record(variable: Int, positive: PropagationResult.Implied, negative: PropagationResult.Implied): Boolean {
            val keys = positive.boolKeys.size.toLong() + negative.boolKeys.size
            // Dense implications can be quadratic even when the underlying formula is sparse.
            if (keys > remainingKeys) return false
            remainingKeys -= keys
            recorded++
            if (keys > 0) consequences.add(Consequences(
                variable, positive.boolKeys, positive.boolValues, negative.boolKeys, negative.boolValues,
            ))
            return true
        }

        fun forEachImplication(cancellation: ExecutionControl, addEdge: (Int, Int) -> Unit) {
            for (record in consequences) {
                if (cancellation()) return
                recordBooleanProbeImplications(
                    record.variable, true, record.positiveKeys, record.positiveValues, cancellation, addEdge,
                )
                if (cancellation()) return
                recordBooleanProbeImplications(
                    record.variable, false, record.negativeKeys, record.negativeValues, cancellation, addEdge,
                )
            }
        }
    }
}
