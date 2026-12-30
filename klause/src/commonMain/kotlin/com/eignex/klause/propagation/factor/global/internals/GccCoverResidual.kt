package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.propagation.FinitePropagationWork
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
    private val edges: IntArray,
) {
    private val nodes = values + 1
    private val words = (nodes + 63) ushr 6
    private val choices = RevLongArray(state, variables * words)
    private val chosen = RevIntArray(state, variables, -1)
    private val variableWords = (variables + 63) ushr 6
    private val assigned = RevLongArray(state, values * variableWords)
    private val unreachedValues = LongArray(words)
    private val reach = LongArray(nodes * words)
    private val members = LongArray(nodes * words)
    private val component = IntArray(nodes)
    private val unsupported = IntArrayList()

    fun initialize(flow: GccFlowBuilder) {
        for (i in 0 until variables) {
            for (k in 0 until values) {
                val edge = edges[i * values + k]
                if (edge < 0) continue
                val word = i * words + (k ushr 6)
                choices[word] = choices[word] or bit(k)
                if (flow.flowOf(edge) > 0) setAssignment(i, k, carried = true)
            }
        }
    }

    // Choice pairs sit between the source-to-variable pairs and the first count arc.
    fun observes(edge: Int): Boolean = edge and 1 == 1 && edge >= 2 * variables && edge < firstCountEdge

    fun recordChoiceFlow(tail: Int, head: Int, flow: Int) {
        val i = head - 2
        val k = tail - 2 - variables
        setAssignment(i, k, carried = flow > 0)
    }

    private fun setAssignment(i: Int, k: Int, carried: Boolean) {
        val word = k * variableWords + (i ushr 6)
        if (carried) {
            assigned[word] = assigned[word] or bit(i)
            chosen[i] = k
        } else {
            assigned[word] = assigned[word] and bit(i).inv()
            if (chosen[i] == k) chosen[i] = -1
        }
    }

    fun exclude(i: Int, k: Int) {
        val word = i * words + (k ushr 6)
        choices[word] = choices[word] and bit(k).inv()
    }

    fun chosenValue(i: Int): Int = chosen[i]

    fun componentOf(k: Int): Int = component[k]

    // A full assignment saturates every supply. The shared sink and the drain can still route
    // between values when count capacities grow. Visit their arcs in the order of the full graph.
    @Suppress("LongParameterList")
    fun findRepair(
        flow: GccFlowBuilder,
        replay: GccAssignmentReplay,
        source: Int,
        target: Int,
        excluded: Int,
        parent: IntArray,
        queue: IntArray,
        work: FinitePropagationWork,
    ): Boolean {
        val firstValue = 2 + variables
        val drain = firstValue + values + 1
        var head = 0
        var tail = 1
        queue[0] = source
        unreachedValues.fill(-1L)

        fun markValueReached(node: Int) {
            val k = node - firstValue
            if (k in 0 until values) {
                val word = k ushr 6
                unreachedValues[word] = unreachedValues[word] and bit(k).inv()
            }
        }

        fun discover(node: Int, edge: Int) {
            if (parent[node] != -1 || edge == excluded || edge == (excluded xor 1)) return
            parent[node] = edge
            queue[tail++] = node
            markValueReached(node)
        }

        fun visitCount(node: Int, edge: Int) {
            work.check()
            if (flow.hasResidual(edge)) discover(node, edge)
        }

        markValueReached(source)
        while (head < tail && parent[target] < 0) {
            val node = queue[head++]
            when {
                node == 1 -> {
                    for (k in 0 until values) visitCount(firstValue + k, replay.aboveMinimum[k] xor 1)
                    visitCount(drain, replay.remainingTotal)
                }

                node == drain -> {
                    visitCount(1, replay.remainingTotal xor 1)
                    for (k in 0 until values) visitCount(firstValue + k, replay.minimum[k] xor 1)
                }

                node < firstValue -> visitUnreachedChoices(node - 2, work) { k, edge ->
                    discover(firstValue + k, edge)
                }

                else -> {
                    val k = node - firstValue
                    visitAssigned(k, work) { i -> discover(2 + i, edges[i * values + k] xor 1) }
                    visitCount(1, replay.aboveMinimum[k])
                    visitCount(drain, replay.minimum[k])
                }
            }
        }
        work.checkNow()
        return parent[target] >= 0
    }

    private inline fun visitUnreachedChoices(i: Int, work: FinitePropagationWork, visit: (Int, Int) -> Unit) {
        val from = chosen[i]
        val row = i * words
        for (w in 0 until words) {
            work.check()
            var remaining = choices[row + w] and unreachedValues[w]
            if (w == (from ushr 6)) remaining = remaining and bit(from).inv()
            while (remaining != 0L) {
                val k = w * 64 + remaining.countTrailingZeroBits()
                visit(k, edges[i * values + k])
                remaining = remaining and (remaining - 1L)
            }
        }
    }

    private inline fun visitAssigned(k: Int, work: FinitePropagationWork, visit: (Int) -> Unit) {
        val row = k * variableWords
        for (w in 0 until variableWords) {
            work.check()
            var remaining = assigned[row + w]
            while (remaining != 0L) {
                visit(w * 64 + remaining.countTrailingZeroBits())
                remaining = remaining and (remaining - 1L)
            }
        }
    }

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
            edges: IntArray,
        ): GccCoverResidual? {
            val nodes = values + 1L
            val words = (nodes + 63L) / 64L
            val choiceCells = variables.toLong() * values
            // The packed projection is useful when its closure and all choice rows are cheaper than
            // scanning the dense choice slots. The full graph also handles large covers with few variables.
            val denseWorkInWords = choiceCells / words
            val fits = nodes * nodes < denseWorkInWords - 2L * variables
            return if (fits) GccCoverResidual(state, variables, values, firstCountEdge, edges) else null
        }
    }
}
