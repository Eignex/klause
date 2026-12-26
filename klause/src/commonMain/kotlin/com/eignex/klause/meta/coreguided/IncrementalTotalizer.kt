package com.eignex.klause.meta.coreguided

import com.eignex.klause.ir.Lit
import com.eignex.util.collections.IntArrayList

// Incremental totalizer (Martins et al., "Incremental Cardinality Constraints for MaxSAT", CP 2014,
// https://doi.org/10.1007/978-3-319-10428-7_39) encoding `sum(inputs) >= k => output[k - 1]` with pure clauses.
// Outputs and clauses are materialized lazily one bound at a time so OLL search keeps pure clausal propagation.
internal class IncrementalTotalizer(
    inputs: IntArray,
    private val allocateBool: () -> Int,
    private val addClause: (IntArray) -> Unit,
) {
    private class Node(
        val left: Node?,
        val right: Node?,
        val capacity: Int,
        val outputs: IntArrayList = IntArrayList(),
        var encodedBound: Int = 0,
    )

    private val root: Node

    init {
        require(inputs.size >= 2) { "totalizer needs at least two inputs" }
        root = buildTree(inputs, 0, inputs.size)
    }

    val size: Int get() = root.capacity

    // Ensures `outputs[bound - 1]` exists and all implication clauses up to `bound` have been emitted.
    suspend fun SequenceScope<Unit>.extendTo(bound: Int): Int {
        require(bound in 2..root.capacity) { "totalizer bound $bound outside 2..${root.capacity}" }
        ensureBound(root, bound, isRoot = true)
        return root.outputs[bound - 1]
    }

    private fun buildTree(inputs: IntArray, start: Int, end: Int): Node {
        val len = end - start
        if (len == 1) {
            return Node(null, null, 1, IntArrayList(1).apply { add(inputs[start]) }, encodedBound = 1)
        }
        val mid = start + (len ushr 1)
        return Node(buildTree(inputs, start, mid), buildTree(inputs, mid, end), len)
    }

    private suspend fun SequenceScope<Unit>.ensureBound(node: Node, target: Int, isRoot: Boolean) {
        val limit = minOf(target, node.capacity)
        if (node.encodedBound >= limit) return
        val left = node.left ?: return
        val right = node.right ?: return
        ensureBound(left, limit, isRoot = false)
        ensureBound(right, limit, isRoot = false)
        while (node.outputs.size < limit) {
            val index = node.outputs.size
            // The core clause itself enforces `sum >= 1`, so the root omits output 1.
            node.outputs.add(if (isRoot && index == 0) Lit.NONE else Lit.make(allocateBool(), true))
        }
        val prev = node.encodedBound
        val startSum = if (isRoot) maxOf(2, prev + 1) else prev + 1
        val leftLimit = minOf(limit, left.capacity)
        val rightLimit = minOf(limit, right.capacity)
        for (sum in startSum..limit) {
            val out = node.outputs[sum - 1]
            if (sum <= rightLimit) {
                addClause(intArrayOf(Lit.negate(right.outputs[sum - 1]), out))
            }
            if (sum <= leftLimit) {
                addClause(intArrayOf(Lit.negate(left.outputs[sum - 1]), out))
            }
            val aMin = maxOf(1, sum - rightLimit)
            val aMax = minOf(leftLimit, sum - 1)
            for (a in aMin..aMax) {
                val b = sum - a
                addClause(intArrayOf(Lit.negate(left.outputs[a - 1]), Lit.negate(right.outputs[b - 1]), out))
            }
            val minMonotone = if (isRoot) 3 else 2
            if (sum >= minMonotone) {
                addClause(intArrayOf(Lit.negate(out), node.outputs[sum - 2]))
            }
            yield(Unit)
        }
        node.encodedBound = limit
    }
}
