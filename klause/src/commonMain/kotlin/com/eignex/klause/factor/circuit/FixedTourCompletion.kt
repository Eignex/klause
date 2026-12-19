package com.eignex.klause.factor.circuit

import com.eignex.klause.ir.values
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.PROPAGATION_PREPARATION_BATCH_SIZE
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.seedAssumptions
import com.eignex.klause.propagation.setIntAsDecision
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.SingleIntObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter

internal class FixedTourCompletion(
    private val projection: PropagationProblem,
    private val objective: SingleIntObjective,
) {
    @Suppress("LongParameterList")
    fun complete(
        successorVariables: IntArray,
        successors: IntArray,
        center: Assignment,
        assumptions: Assumptions,
        retainedInts: IntArray,
        cancellation: ExecutionControl,
        accounting: WorkMeter?,
    ): Sample? {
        val restrictions = assumptions.deductions
        val conditioning = assumptions.numBools.toLong() + assumptions.numInts + restrictions.intMinKeys.size +
            restrictions.intMaxKeys.size + restrictions.intHoleVarIds.size + restrictions.intSetKeys.size +
            restrictions.intSetValues.size + successorVariables.size + retainedInts.size
        if (conditioning > CONDITIONING_WORK) return null
        val state = prepare(cancellation, accounting) ?: return null
        state.cancelFloor = 0
        state.workLimit = PROPAGATION_WORK
        val problem = projection.problem
        try {
            if (!state.seeded || !state.seedAssumptions(assumptions)) return null
            for (node in successorVariables.indices) {
                if (!state.setInt(successorVariables[node], successors[node].toLong())) return null
            }
            for (v in retainedInts) {
                if (!state.setInt(v, center.intValue(v))) return null
            }
            return TourTrial(state, objective, cancellation).complete(center)
        } finally {
            accounting?.charge(
                conditioning + state.work + problem.numFactors + problem.numBoolVars + problem.numIntVars,
            )
        }
    }

    private fun prepare(cancellation: ExecutionControl, accounting: WorkMeter?): PropagationState? {
        val steps = PropagationState.preparation(projection, pbLearning = false)
        while (!cancellation()) {
            val state = steps.next()
            accounting?.charge(PROPAGATION_PREPARATION_BATCH_SIZE.toLong())
            if (state != null) return state
        }
        return null
    }
}

private class TourTrial(
    private val state: PropagationState,
    private val objective: SingleIntObjective,
    cancellation: ExecutionControl,
) {
    private val stop = cancellation or ExecutionControl { state.work >= state.workLimit }
    private var choices = 0

    fun complete(center: Assignment): Sample? {
        if (!propagate(allFactors = true)) return null
        state.undoLogging = true
        // Fix the discrete selectors before shrinking the objective envelope. A loose selector may
        // keep a guarded lower bound inactive even when the route determines every visit's value.
        val occurrences = state.projection.intOccurrences
        for (v in state.intDomains.indices) {
            if (cancelled()) return null
            val domain = state.intDomains[v]
            if (v == objective.varId || occurrences[v].isEmpty() || domain.valueCount !in 2..SELECTOR_VALUES) continue
            val value = bestChoice(v, center.intValue(v)) ?: return null
            if (!state.setIntAsDecision(v, value) || !propagate()) return null
        }
        if (!state.setIntAsDecision(objective.varId, objectiveBound()) || !propagate()) return null
        return finish(center)
    }

    private fun bestChoice(variable: Int, preferred: Long): Long? {
        val mark = state.mark()
        var value: Long? = null
        var bound = objectiveBound()
        val values = state.intDomains[variable].values
        for (index in 0 until values.size) {
            val candidate = values.valueAt(index)
            if (cancelled() || ++choices > SELECTOR_PROBES) return null
            if (state.setIntAsDecision(variable, candidate) && propagate()) {
                val next = objectiveBound()
                if (value == null || better(next, bound) || (next == bound && candidate == preferred)) {
                    value = candidate
                    bound = next
                }
            }
            state.undoTo(mark)
        }
        return value
    }

    private fun finish(center: Assignment): Sample? {
        // Preserve the center in coordinates the fixed tour and objective leave undetermined.
        val ints = LongArray(state.intDomains.size)
        for (v in ints.indices) {
            if (cancelled()) return null
            val domain = state.intDomains[v]
            val preferred = center.intValue(v)
            val value = if (preferred in domain) preferred else domain.min
            if (!state.setInt(v, value)) return null
            ints[v] = value
        }
        val bools = BooleanArray(state.boolValues.size)
        for (v in bools.indices) {
            if (cancelled()) return null
            val value = state.boolValues[v] ?: center.boolValue(v)
            if (!state.pinBool(v, value)) return null
            bools[v] = value
        }
        if (!propagate()) return null
        return Sample(bools, ints)
    }

    private fun objectiveBound(): Long {
        val domain = state.intDomains[objective.varId]
        return if (objective.ascending) domain.min else domain.max
    }

    private fun better(next: Long, current: Long): Boolean =
        if (objective.ascending) next < current else next > current

    private fun propagate(allFactors: Boolean = false): Boolean =
        !cancelled() && state.runToFixpoint(allFactors, cancellation = stop, skipExpensiveBake = true) == null &&
            !cancelled()

    private fun cancelled(): Boolean = state.runCancelled || stop()
}

private const val PROPAGATION_WORK = 500_000L
private const val CONDITIONING_WORK = 65_536L
private const val SELECTOR_VALUES = 16L
private const val SELECTOR_PROBES = 96
