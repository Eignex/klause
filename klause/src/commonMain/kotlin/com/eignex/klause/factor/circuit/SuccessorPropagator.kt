package com.eignex.klause.factor.circuit

import com.eignex.klause.factor.circuit.internals.CandidateArcs
import com.eignex.klause.factor.circuit.internals.SuccessorReason
import com.eignex.klause.factor.circuit.internals.excludeClaimedSuccessors
import com.eignex.klause.factor.circuit.internals.withChangedArcs
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.collections.IntArrayList

// The steps that propagators over a successor array share. Each deduction and failure cites literals of its own.
internal abstract class SuccessorPropagator(protected val succ: IntArray, protected val n: Int) : Propagator {

    final override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(succ)
    final override val consumesIntEventDelta: Boolean = true

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? = state.propagatorFailures[this]

    final override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        return state.withChangedArcs(factorId, succ) { arcs -> propagate(state, arcs) }
    }

    protected abstract fun propagate(state: PropagationState, arcs: CandidateArcs): Boolean

    // Cites the value that the successor of i is fixed to.
    protected abstract fun SuccessorReason.fixed(i: Int): SuccessorReason

    protected abstract fun SuccessorReason.build(): IntArray?

    protected fun explain(state: PropagationState) = SuccessorReason(state, succ)

    protected fun fail(reason: SuccessorReason): Boolean {
        reason.state.propagatorFailures[this] = reason.build()
        return false
    }

    // Removes a value of i's domain; at a bound, the move also cites the bound it left.
    protected fun exclude(state: PropagationState, i: Int, value: Long, ant: IntArray?): Boolean {
        val v = succ[i]
        val d = state.intDomains[v]
        if (d.min == d.max) return fail(explain(state).addAll(ant).fixed(i))
        if (value == d.min) {
            val own = explain(state).addAll(ant).lower(v).build()
            return state.tightenIntMin(v, d.min + 1, own) || fail(explain(state).addAll(own).upper(v))
        }
        if (value == d.max) {
            val own = explain(state).addAll(ant).upper(v).build()
            return state.tightenIntMax(v, d.max - 1, own) || fail(explain(state).addAll(own).lower(v))
        }
        return state.excludeIntValue(v, value, ant) || fail(explain(state).addAll(ant).fixed(i))
    }

    protected fun excludeClaimed(
        state: PropagationState,
        claimed: IntArray,
        targets: IntArrayList = IntArrayList(),
    ): Boolean = excludeClaimedSuccessors(state, succ, claimed, targets) { variable, target, owner, competitor ->
        val reason = explain(state).fixed(owner)
        state.excludeIntValue(variable, target, reason.build()) || fail(reason.fixed(competitor))
    }
}
