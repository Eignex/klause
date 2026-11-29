package com.eignex.klause.factor.global.internals

import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevIntArray
import com.eignex.klause.propagation.RevLongArray
import com.eignex.util.collections.IntArrayList

// In a feasible flow the only residual choice entering a variable is from its assigned value.
// Each path a → variable → b can therefore be contracted to a → b, preserving reachability
// among values and the sink. A choice differing from the assigned value needs the reverse path.
internal class GccCoverResidual private constructor(
    state: PropagationState,
    private val variables: Int,
    private val values: Int,
    private val firstCountEdge: Int,
) {
    private val nodes = values + 1
    private val words = (nodes + 63) ushr 6
    private val choices = RevLongArray(state, variables * words)
    private val chosen = RevIntArray(state, variables, -1)
    private val reach = LongArray(nodes * words)
    private val members = LongArray(nodes * words)
    private val component = IntArray(nodes)
    private val unsupported = IntArrayList()

    fun initialize(flow: GccFlowBuilder, edges: IntArray) {
        for (i in 0 until variables) {
            for (k in 0 until values) {
                val edge = edges[i * values + k]
                if (edge < 0) continue
                val word = i * words + (k ushr 6)
                choices[word] = choices[word] or bit(k)
                if (flow.flowOf(edge) > 0) chosen[i] = k
            }
        }
    }

    // Choice pairs sit between the source-to-variable pairs and the first count arc.
    fun observes(edge: Int): Boolean = edge and 1 == 1 && edge >= 2 * variables && edge < firstCountEdge

    fun recordChoiceFlow(tail: Int, head: Int, flow: Int) {
        val i = head - 2
        val k = tail - 2 - variables
        if (flow > 0) chosen[i] = k else if (chosen[i] == k) chosen[i] = -1
    }

    fun exclude(i: Int, k: Int) {
        val word = i * words + (k ushr 6)
        choices[word] = choices[word] and bit(k).inv()
    }

    fun chosenValue(i: Int): Int = chosen[i]

    fun componentOf(k: Int): Int = component[k]

    fun computeComponents(flow: GccFlowBuilder, countEdges: IntArray) {
        reach.fill(0L)
        for (i in 0 until variables) {
            val row = chosen[i] * words
            val start = i * words
            for (w in 0 until words) reach[row + w] = reach[row + w] or choices[start + w]
        }
        for (k in 0 until values) {
            val edge = countEdges[k]
            if (flow.hasResidual(edge)) addArc(k, values)
            if (flow.hasResidual(edge xor 1)) addArc(values, k)
        }
        closeReachability()
        labelComponents()
    }

    private fun closeReachability() {
        for (through in 0 until nodes) {
            val fromThrough = through * words
            val word = through ushr 6
            val mask = bit(through)
            for (start in reach.indices step words) {
                if (reach[start + word] and mask == 0L || start == fromThrough) continue
                for (w in 0 until words) reach[start + w] = reach[start + w] or reach[fromThrough + w]
            }
        }
    }

    private fun labelComponents() {
        component.fill(-1)
        members.fill(0L)
        for (v in 0 until nodes) {
            if (component[v] >= 0) continue
            component[v] = v
            addMember(v, v)
            for (k in v + 1 until nodes) {
                if (reachable(v, k) && reachable(k, v)) {
                    component[k] = v
                    addMember(v, k)
                }
            }
        }
    }

    fun unsupportedChoices(i: Int): IntArrayList {
        unsupported.clear()
        val allowed = component[chosen[i]] * words
        val start = i * words
        for (w in 0 until words) {
            var missing = choices[start + w] and members[allowed + w].inv()
            while (missing != 0L) {
                unsupported.add(w * 64 + missing.countTrailingZeroBits())
                missing = missing and (missing - 1L)
            }
        }
        return unsupported
    }

    private fun addArc(a: Int, b: Int) {
        val word = a * words + (b ushr 6)
        reach[word] = reach[word] or bit(b)
    }

    private fun reachable(a: Int, b: Int): Boolean = reach[a * words + (b ushr 6)] and bit(b) != 0L

    private fun addMember(a: Int, b: Int) {
        val word = a * words + (b ushr 6)
        members[word] = members[word] or bit(b)
    }

    private fun bit(k: Int): Long = 1L shl (k and 63)

    companion object {
        fun create(
            state: PropagationState,
            variables: Int,
            values: Int,
            firstCountEdge: Int,
        ): GccCoverResidual? {
            val nodes = values + 1L
            val words = (nodes + 63L) / 64L
            val choiceCells = variables.toLong() * values
            // The packed projection is useful when its closure and all choice rows are cheaper than
            // scanning the dense choice slots. The full graph also handles large covers with few variables.
            val denseWorkInWords = choiceCells / words
            val fits = nodes * nodes < denseWorkInWords - 2L * variables
            return if (fits) GccCoverResidual(state, variables, values, firstCountEdge) else null
        }
    }
}
