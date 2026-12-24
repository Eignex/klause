package com.eignex.klause.factor.circuit

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.circuit.internals.CandidateArcs
import com.eignex.klause.factor.circuit.internals.SuccessorReason
import com.eignex.klause.factor.circuit.internals.changedArcs
import com.eignex.klause.factor.circuit.internals.excludeClaimedSuccessors
import com.eignex.klause.factor.circuit.internals.reachedNodes
import com.eignex.klause.factor.circuit.internals.shortFixedCycle
import com.eignex.klause.factor.circuit.internals.tightenSuccToRange
import com.eignex.klause.factor.circuit.internals.walkPredChain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.collections.IntArrayList

internal class CircuitPropagator(private val succ: IntArray, private val n: Int) : Propagator {

    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(succ)
    override val consumesIntEventDelta: Boolean = true

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this]
            ?: shortFixedCycle(state, succ, limit = n, selfLoops = true)?.let { explain(state).fixedOn(it).build() }
            ?: collectHoleAndBoundAntecedents(state, succ)

    private fun fail(reason: SuccessorReason): Boolean {
        reason.state.propagatorFailures[this] = reason.build() ?: IntArray(0)
        return false
    }

    private fun explain(state: PropagationState) = SuccessorReason(state, succ)

    private fun SuccessorReason.fixed(i: Int): SuccessorReason =
        add(Lit.make(state.atomVarEq(succ[i], state.intDomains[succ[i]].min), false))

    private fun SuccessorReason.fixedOn(nodes: IntArray): SuccessorReason = apply { for (i in nodes) fixed(i) }

    private fun SuccessorReason.build(): IntArray? = if (state.currentLevel == 0) null else literals()

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        val arcs = state.changedArcs(factorId, succ) ?: return true
        if (!tightenSuccToRange(state, succ, n)) return false
        if (n == 1) {
            val v = succ[0]
            val d = state.intDomains[v]
            if (0L !in d) return false
            if (d.min != 0L && !state.tightenIntMin(v, 0L)) return false
            if (d.max != 0L && !state.tightenIntMax(v, 0L)) return false
            return true
        }
        // No node succeeds itself in a full circuit: a fact, so a self-loop bound move cites only the bound it left.
        for (i in succ.indices) {
            val v = succ[i]
            val d = state.intDomains[v]
            if (d.min == i.toLong() && d.min < d.max) {
                val ant = explain(state).lower(v).build()
                if (!state.tightenIntMin(v, d.min + 1, ant)) return fail(explain(state).addAll(ant).upper(v))
            } else if (d.max == i.toLong() && d.min < d.max) {
                val ant = explain(state).upper(v).build()
                if (!state.tightenIntMax(v, d.max - 1, ant)) return fail(explain(state).addAll(ant).lower(v))
            } else if (d.min == d.max && d.min == i.toLong()) {
                return fail(explain(state).fixed(i))
            } else if (i.toLong() in d && !state.excludeIntValue(v, i.toLong(), explain(state).build())) {
                return fail(explain(state).fixed(i))
            }
        }
        val pred = IntArray(n) { -1 }
        for (i in succ.indices) {
            val v = succ[i]
            val d = state.intDomains[v]
            if (d.min == d.max) {
                val target = d.min.toInt()
                if (pred[target] != -1) return fail(explain(state).fixed(i).fixed(pred[target]))
                pred[target] = i
            }
        }
        if (!excludeClaimed(state, pred)) return false
        shortFixedCycle(state, succ, limit = n, selfLoops = true)?.let { return fail(explain(state).fixedOn(it)) }
        for (i in succ.indices) {
            val v = succ[i]
            val d = state.intDomains[v]
            if (d.min == d.max) continue
            val c = walkPredChain(pred, i, n)
            // The fixed edges of the chain ending at i: they claim every node on it but its head.
            val chain = explain(state)
            var k = pred[i]
            var steps = 0
            while (k != -1 && steps < n) {
                chain.fixed(k)
                k = pred[k]
                steps++
            }
            if (c.cycleDetected) return fail(chain)
            val start = c.head
            val chainNodes = c.length
            val ant = chain.build()
            if (chainNodes == n) {
                // Every other node is claimed, so i closes the circuit at its head.
                if (start.toLong() !in d || !state.tightenIntMin(v, start.toLong(), ant) ||
                    !state.tightenIntMax(v, start.toLong(), ant)
                ) {
                    return fail(explain(state).addAll(ant).lacks(i, start))
                }
            } else {
                // Moving to the chain's head would close a cycle short of n.
                if (start.toLong() == d.min && d.min < d.max) {
                    val own = explain(state).addAll(ant).lower(v).build()
                    if (!state.tightenIntMin(v, d.min + 1, own)) return fail(explain(state).addAll(own).upper(v))
                } else if (start.toLong() == d.max && d.min < d.max) {
                    val own = explain(state).addAll(ant).upper(v).build()
                    if (!state.tightenIntMax(v, d.max - 1, own)) return fail(explain(state).addAll(own).lower(v))
                } else if (d.min == d.max && d.min == start.toLong()) {
                    return fail(explain(state).addAll(ant).fixed(i))
                } else if (!state.excludeIntValue(v, start.toLong(), ant)) {
                    return fail(explain(state).addAll(ant).fixed(i))
                }
            }
        }
        if (n >= 2 && !stronglyConnected(state, arcs)) return false
        if (n >= 2 && !dominatorFilter(state)) return false
        return true
    }

    private fun excludeClaimed(state: PropagationState, claimed: IntArray): Boolean =
        excludeClaimedSuccessors(state, succ, claimed) { variable, target, owner, competitor ->
            val reason = explain(state).fixed(owner)
            if (state.excludeIntValue(variable, target, reason.build())) true else fail(reason.fixed(competitor))
        }

    // Node 0 is split into a virtual source with node 0's candidate successors. If y dominates x, then
    // succ(x) = y closes a subtour `y ⇝ x → y` bypassing the source, so y is removed from succ(x).
    // Dominators by Cooper, Harvey and Kennedy, "A Simple, Fast Dominance Algorithm", Softw. Pract. Exper.
    // 2001, https://www.cs.tufts.edu/comp/150FP/archive/keith-cooper/dom14.pdf.
    private fun dominatorFilter(state: PropagationState): Boolean {
        val total = n + 1
        val source = n
        val succAdj = Array(total) { IntArrayList() }
        val predAdj = Array(total) { IntArrayList() }
        for (i in 0 until n) {
            val from = if (i == 0) source else i
            state.intDomains[succ[i]].values.forEach { yLong ->
                if (yLong in 0 until n) {
                    val y = yLong.toInt()
                    succAdj[from].add(y)
                    predAdj[y].add(from)
                }
            }
        }
        val idom = computeDominators(succAdj, predAdj, total, source)
        // Source cannot reach every node: no arc leaves what it reaches.
        for (v in 0 until n) if (idom[v] == -1) return fail(explain(state).closed(reachedAvoiding(succAdj, source, -1)))
        // y dominates x when, without y, the source reaches nothing past the arcs it lacks: those are the reason.
        val cut = HashMap<Int, IntArray?>()
        for (x in 1 until n) {
            val dvals = IntArrayList()
            state.intDomains[succ[x]].values.forEach { y -> if (y in 0 until n) dvals.add(y.toInt()) }
            for (k in 0 until dvals.size) {
                val y = dvals[k]
                if (y != x && dominates(idom, source, y, x)) {
                    val ant = cut.getOrPut(y) {
                        explain(state).closed(reachedAvoiding(succAdj, source, y), also = y).build()
                    }
                    if (!state.excludeIntValue(succ[x], y.toLong(), ant)) {
                        return fail(explain(state).addAll(ant).lower(succ[x]).upper(succ[x]))
                    }
                }
            }
        }
        return true
    }

    // The nodes the source's arcs reach without passing `avoid`, node 0 standing in for the source; -1 avoids none.
    private fun reachedAvoiding(succAdj: Array<IntArrayList>, source: Int, avoid: Int): BooleanArray =
        reachedNodes(n, root = 0) { u, frontier ->
            val targets = succAdj[if (u == 0) source else u]
            for (j in 0 until targets.size) if (targets[j] != avoid) frontier.visit(targets[j])
        }

    // idom(source) = source; -1 for nodes the source cannot reach.
    private fun computeDominators(
        succAdj: Array<IntArrayList>,
        predAdj: Array<IntArrayList>,
        total: Int,
        source: Int,
    ): IntArray {
        // Postorder of the source-reachable subgraph, and each node's reverse-postorder index.
        val order = IntArrayList()
        val visited = BooleanArray(total)
        val stack = IntArrayList()
        val iter = IntArray(total)
        stack.add(source)
        visited[source] = true
        while (!stack.isEmpty()) {
            val u = stack[stack.size - 1]
            val neigh = succAdj[u]
            if (iter[u] < neigh.size) {
                val w = neigh[iter[u]]
                iter[u]++
                if (!visited[w]) {
                    visited[w] = true
                    stack.add(w)
                }
            } else {
                order.add(u)
                stack.removeAtSwap(stack.size - 1)
            }
        }
        val rpoNum = IntArray(total) { -1 }
        val m = order.size
        for (p in 0 until m) rpoNum[order[p]] = m - 1 - p
        val idom = IntArray(total) { -1 }
        idom[source] = source
        var changed = true
        while (changed) {
            changed = false
            for (p in m - 1 downTo 0) {
                val b = order[p]
                if (b == source) continue
                var newIdom = -1
                val preds = predAdj[b]
                for (q in 0 until preds.size) {
                    val pNode = preds[q]
                    if (idom[pNode] == -1) continue
                    newIdom = if (newIdom == -1) pNode else intersect(idom, rpoNum, pNode, newIdom)
                }
                if (newIdom != -1 && idom[b] != newIdom) {
                    idom[b] = newIdom
                    changed = true
                }
            }
        }
        return idom
    }

    private fun intersect(idom: IntArray, rpoNum: IntArray, a: Int, b: Int): Int {
        // Climb toward the root, which has the smallest reverse-postorder number: advance whichever
        // finger sits deeper (larger rpoNum). The inverse comparison spins at the root forever.
        var x = a
        var y = b
        while (x != y) {
            while (rpoNum[x] > rpoNum[y]) x = idom[x]
            while (rpoNum[y] > rpoNum[x]) y = idom[y]
        }
        return x
    }

    private fun dominates(idom: IntArray, source: Int, y: Int, x: Int): Boolean {
        var c = x
        while (c != source && c != y) c = idom[c]
        return c == y
    }

    // The candidate-successor digraph must be strongly connected, tested as forward and reverse
    // reachability from node 0. Per-arc SCC pruning reduces to this check: an arc between two SCCs
    // exists only when the graph is already not strongly connected.
    private fun stronglyConnected(state: PropagationState, arcs: CandidateArcs): Boolean {
        val forward = arcs.reached(state, root = 0, forward = true)
        if (!forward.all { it }) return fail(explain(state).closed(forward))
        arcs.indexReversed(state)
        val backward = arcs.reached(state, root = 0, forward = false)
        if (!backward.all { it }) return fail(explain(state).unentered(backward))
        return true
    }
}
