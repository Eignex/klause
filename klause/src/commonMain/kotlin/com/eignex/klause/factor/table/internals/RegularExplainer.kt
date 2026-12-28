package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.exclusionLiteral
import com.eignex.klause.propagation.inDomainAt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Reasons for Regular deductions as cuts of the layered automaton graph over the domains at a past undo-log
// position. An edge `q -s-> q'` from layer `i` is live while `s` is in `seq(i)`'s domain. A symbol leaves `seq(i)`
// when each of its edges starts at a state the start cannot reach or ends at one that cannot reach acceptance.
// Unreachability is explained by the state's edges on that side: a cut edge cites its one literal, else the state
// at its far end is unreachable in turn. Each state is explained once per reason.
internal class RegularExplainer(
    private val seq: IntArray,
    private val numStates: Int,
    private val alphabetSize: Int,
    private val transitions: LongArray,
    private val q0: Int,
    private val accepting: IntArray,
) {
    private val n = seq.size

    // Per target state, its incoming edges packed as `source * (alphabetSize + 1) + symbol`.
    private val incoming: Array<IntArray> by lazy {
        val lists = Array(numStates + 1) { IntArrayList() }
        for (p in 1..numStates) {
            for (s in 1..alphabetSize) {
                val q = next(p, s)
                if (q != 0) lists[q].add(p * (alphabetSize + 1) + s)
            }
        }
        Array(numStates + 1) { lists[it].toIntArray() }
    }

    private fun next(q: Int, s: Int): Int {
        val t = transitions[(q - 1) * alphabetSize + (s - 1)].toInt()
        return if (t in 1..numStates) t else 0
    }

    fun prune(state: PropagationState, pos: Int, atTrail: Int): IntArray {
        val cut = Cut(state, atTrail, pos)
        val v = seq[pos]
        for (s in 1..alphabetSize) {
            state.checkFiniteWork()
            if (!state.inDomainAt(v, s.toLong(), atTrail)) continue
            var live = false
            for (q in 1..numStates) {
                state.checkFiniteWork()
                val t = next(q, s)
                if (t != 0 && cut.fwd[pos][q] && cut.bwd[pos + 1][t]) {
                    live = true
                    break
                }
            }
            if (live) continue
            for (q in 1..numStates) {
                state.checkFiniteWork()
                val t = next(q, s)
                if (t == 0) continue
                if (!cut.fwd[pos][q]) cut.unreachable(pos, q) else cut.dead(pos + 1, t)
            }
        }
        return cut.literals()
    }

    fun conflict(state: PropagationState, atTrail: Int): IntArray {
        val cut = Cut(state, atTrail, n)
        for (q in accepting) {
            state.checkFiniteWork()
            if (q in 1..numStates) cut.unreachable(n, q)
        }
        return cut.literals()
    }

    internal class Scratch(val length: Int, val states: Int) {
        val fwd = Array(length + 1) { BooleanArray(states + 1) }
        val bwd = Array(length + 1) { BooleanArray(states + 1) }
        val explainedFwd = Array(length + 1) { BooleanArray(states + 1) }
        val explainedBwd = Array(length + 1) { BooleanArray(states + 1) }
        val seen = IntHashSet()
        val out = IntArrayList()
        val stack = IntArrayList()

        fun clear() {
            for (i in 0..length) {
                fwd[i].fill(false)
                bwd[i].fill(false)
                explainedFwd[i].fill(false)
                explainedBwd[i].fill(false)
            }
            seen.clear()
            out.clear()
        }
    }

    private inner class Cut(private val state: PropagationState, private val atTrail: Int, pos: Int) {
        private val scratch = state.regularCutScratch?.takeIf { it.length == n && it.states == numStates }
            ?.also {
                state.regularCutScratch = null
                it.clear()
            } ?: Scratch(n, numStates)
        val fwd = scratch.fwd
        val bwd = scratch.bwd
        private val stack = scratch.stack

        init {
            // A prune needs only the prefix before its target and the suffix after it. A conflict
            // starts at the accepting states and walks the prefix alone.
            markReachable(pos)
            if (pos < n) markCanAccept(pos)
        }

        // The two sweeps are separate methods so each compiles apart: in one initializer, on-stack replacement of
        // any loop recompiles all of it.
        private fun markReachable(pos: Int) {
            if (q0 in 1..numStates) fwd[0][q0] = true
            for (i in 0 until pos) {
                for (s in 1..alphabetSize) {
                    state.checkFiniteWork()
                    if (!state.inDomainAt(seq[i], s.toLong(), atTrail)) continue
                    for (q in 1..numStates) {
                        state.checkFiniteWork()
                        if (fwd[i][q]) next(q, s).let { if (it != 0) fwd[i + 1][it] = true }
                    }
                }
            }
        }

        private fun markCanAccept(pos: Int) {
            for (q in accepting) if (q in 1..numStates) bwd[n][q] = true
            for (i in n - 1 downTo (pos + 1)) {
                for (s in 1..alphabetSize) {
                    state.checkFiniteWork()
                    if (!state.inDomainAt(seq[i], s.toLong(), atTrail)) continue
                    for (q in 1..numStates) {
                        state.checkFiniteWork()
                        val t = next(q, s)
                        if (t != 0 && bwd[i + 1][t]) bwd[i][q] = true
                    }
                }
            }
        }

        fun unreachable(layer: Int, q: Int) {
            push(scratch.explainedFwd, layer, q)
            while (stack.size > 0) {
                state.checkFiniteWork()
                val packed = stack.last()
                stack.truncateTo(stack.size - 1)
                val i = packed / (numStates + 1)
                val t = packed % (numStates + 1)
                if (i == 0) continue // only the start state begins reachable
                for (edge in incoming[t]) {
                    state.checkFiniteWork()
                    val p = edge / (alphabetSize + 1)
                    val s = edge % (alphabetSize + 1)
                    if (!fwd[i - 1][p]) {
                        push(scratch.explainedFwd, i - 1, p)
                    } else {
                        cite(i - 1, s)
                    }
                }
            }
        }

        fun dead(layer: Int, q: Int) {
            push(scratch.explainedBwd, layer, q)
            while (stack.size > 0) {
                state.checkFiniteWork()
                val packed = stack.last()
                stack.truncateTo(stack.size - 1)
                val i = packed / (numStates + 1)
                val p = packed % (numStates + 1)
                if (i == n) continue // a non-accepting state at the end accepts nothing
                for (s in 1..alphabetSize) {
                    state.checkFiniteWork()
                    val t = next(p, s)
                    if (t == 0) continue
                    if (!bwd[i + 1][t]) push(scratch.explainedBwd, i + 1, t) else cite(i, s)
                }
            }
        }

        private fun push(explained: Array<BooleanArray>, layer: Int, q: Int) {
            if (explained[layer][q]) return
            explained[layer][q] = true
            stack.add(layer * (numStates + 1) + q)
        }

        // The edge's far end is reachable on its side, so its symbol had left position `pos`'s domain.
        private fun cite(pos: Int, s: Int) {
            val lit = state.exclusionLiteral(seq[pos], s.toLong(), atTrail)
            if (lit != Lit.NONE && scratch.seen.add(lit)) scratch.out.add(lit)
        }

        fun literals(): IntArray {
            val result = scratch.out.toIntArray()
            if ((n + 1L) * (numStates + 1L) <= REGULAR_MAX_RETAINED_CELLS &&
                result.size <= REGULAR_MAX_RETAINED_CELLS
            ) {
                state.regularCutScratch = scratch
            }
            return result
        }
    }
}
