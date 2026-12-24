package com.eignex.klause.factor.circuit

import com.eignex.klause.factor.circuit.internals.CandidateArcs
import com.eignex.klause.factor.circuit.internals.SuccessorReason
import com.eignex.klause.factor.circuit.internals.changedArcs
import com.eignex.klause.factor.circuit.internals.excludeClaimedSuccessors
import com.eignex.klause.factor.circuit.internals.shortFixedCycle
import com.eignex.klause.factor.circuit.internals.tightenSuccToRange
import com.eignex.klause.factor.circuit.internals.walkPredChain
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator

// Every deduction cites only the edges and bounds it rests on: a clause citing every successor describes one
// partial tour and prunes almost nothing else.
internal class SubcircuitPropagator(private val succ: IntArray, private val n: Int) : Propagator {

    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(succ)
    override val consumesIntEventDelta: Boolean = true

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? = state.propagatorFailures[this]

    // Each pass is its own method so an on-stack replacement compile covers one loop, not the whole body.
    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        val arcs = state.changedArcs(factorId, succ) ?: return true
        if (!tightenSuccToRange(state, succ, n)) return false
        if (n == 1) return true
        val claimed = IntArray(n) { -1 }
        val pred = IntArray(n) { -1 }
        if (!claimFixed(state, claimed, pred)) return false
        if (!excludeClaimed(state, claimed)) return false
        val mandatory = BooleanArray(n)
        val includedCount = markMandatory(state, mandatory)
        if (!noShortFixedCycle(state, mandatory, includedCount)) return false
        if (!shaveChainClosures(state, pred, mandatory, includedCount)) return false
        return stronglyConnectedSubcircuit(state, arcs)
    }

    // Record which successor claims each fixed target, and each target's predecessor; two claims on one target fail.
    private fun claimFixed(state: PropagationState, claimed: IntArray, pred: IntArray): Boolean {
        for (i in succ.indices) {
            val d = state.intDomains[succ[i]]
            if (d.min != d.max) continue
            val target = d.min.toInt()
            val other = claimed[target]
            if (other != -1) return fail(explain(state).fixed(i).fixed(other))
            claimed[target] = i
            if (target != i) pred[target] = i
        }
        return true
    }

    // Mark the nodes whose own index has left their successor's domain, so they must lie on the cycle; returns
    // how many there are.
    private fun markMandatory(state: PropagationState, mandatory: BooleanArray): Int {
        var includedCount = 0
        for (i in succ.indices) {
            val d = state.intDomains[succ[i]]
            if (i.toLong() !in d) {
                mandatory[i] = true
                includedCount++
            }
        }
        return includedCount
    }

    // Fail on a cycle of fixed successors shorter than the nodes that must be on it.
    private fun noShortFixedCycle(state: PropagationState, mandatory: BooleanArray, includedCount: Int): Boolean {
        val cycle = shortFixedCycle(state, succ, limit = includedCount, selfLoops = false) ?: return true
        val onCycle = BooleanArray(n)
        val reason = explain(state)
        for (node in cycle) {
            onCycle[node] = true
            reason.fixed(node)
        }
        return fail(reason.mandatoryOutside(mandatory, onCycle))
    }

    // Exclude closing a fixed chain into a cycle too short for the nodes that must be on it.
    private fun shaveChainClosures(
        state: PropagationState,
        pred: IntArray,
        mandatory: BooleanArray,
        includedCount: Int,
    ): Boolean {
        for (i in succ.indices) {
            val v = succ[i]
            val d = state.intDomains[v]
            if (d.min == d.max) continue
            val c = walkPredChain(pred, i, n)
            val start = c.head
            if (start == i || includedCount <= c.length) continue
            val atMin = start.toLong() == d.min
            if (start.toLong() !in d) continue
            // Closing the chain start → … → i now would leave a node that must be on the cycle off it.
            val onChain = BooleanArray(n)
            val reason = explain(state)
            var node = i
            onChain[node] = true
            while (node != start) {
                node = pred[node]
                onChain[node] = true
                reason.fixed(node)
            }
            reason.mandatoryOutside(mandatory, onChain)
            if (atMin) {
                val ant = reason.lower(v).build()
                if (!state.tightenIntMin(v, d.min + 1, ant)) return fail(explain(state).addAll(ant).upper(v))
            } else if (start.toLong() == d.max) {
                val ant = reason.upper(v).build()
                if (!state.tightenIntMax(v, d.max - 1, ant)) return fail(explain(state).addAll(ant).lower(v))
            } else if (!state.excludeIntValue(v, start.toLong(), reason.build())) {
                return fail(reason.fixed(i))
            }
        }
        return true
    }

    private fun excludeClaimed(state: PropagationState, claimed: IntArray): Boolean =
        excludeClaimedSuccessors(state, succ, claimed) { variable, target, owner, competitor ->
            val reason = explain(state).fixed(owner)
            if (state.excludeIntValue(variable, target, reason.build())) true else fail(reason.fixed(competitor))
        }

    private fun fail(reason: SuccessorReason): Boolean {
        reason.state.propagatorFailures[this] = reason.build()
        return false
    }

    private fun explain(state: PropagationState) = SuccessorReason(state, succ)

    private fun SuccessorReason.fixed(i: Int): SuccessorReason = lower(succ[i]).upper(succ[i])

    private fun SuccessorReason.build(): IntArray? = literalsOrNull()

    // One node outside excluded cannot opt out, so the cycle must visit it.
    private fun SuccessorReason.mandatoryOutside(mandatory: BooleanArray, excluded: BooleanArray): SuccessorReason {
        // A node opted in by its root domain costs no literal.
        fun cost(k: Int) = if (k.toLong() in state.rootDomains[succ[k]]) 1 else 0
        var chosen = -1
        for (k in 0 until n) {
            if (mandatory[k] && !excluded[k] && (chosen == -1 || cost(k) < cost(chosen))) chosen = k
        }
        check(chosen >= 0) { "no mandatory node outside the cycle" }
        return lacks(chosen, chosen)
    }

    // Every mandatory node must reach, and be reached by, every other over non-self candidate arcs, with
    // optional nodes as intermediate stops. A mandatory node the root cannot reach fails on the set R the
    // root does reach, explained by the two opt-outs and every arc out of R; the backward case mirrors it.
    private fun stronglyConnectedSubcircuit(state: PropagationState, arcs: CandidateArcs): Boolean {
        val mandatory = BooleanArray(n)
        var mandCount = 0
        var root = -1
        for (i in 0 until n) {
            if (i.toLong() !in state.intDomains[succ[i]]) {
                mandatory[i] = true
                mandCount++
                if (root < 0) root = i
            }
        }
        if (mandCount < 2) return true
        arcs.indexReversed(state)
        for (forward in booleanArrayOf(true, false)) {
            val reached = arcs.reached(state, root, forward)
            val missed = (0 until n).firstOrNull { mandatory[it] && !reached[it] } ?: continue
            val reason = explain(state).lacks(root, root).lacks(missed, missed)
            return fail(if (forward) reason.closed(reached) else reason.unentered(reached))
        }
        return true
    }
}
