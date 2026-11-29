package com.eignex.klause.factor.tree

import com.eignex.klause.factor.litVars
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.FactorKind
import com.eignex.klause.ir.KeySink
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.MixedVars
import com.eignex.klause.ir.StructuralKey
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.ir.hashRemappedKey
import com.eignex.klause.ir.materializeKey

internal class RootedTree(
    val from: IntArray,
    val to: IntArray,
    val root: Int,
    val nodes: IntArray,
    val edges: IntArray,
) : Factor {
    init {
        require(nodes.isNotEmpty()) { "rooted tree needs a vertex" }
        require(from.size == edges.size && to.size == edges.size) { "rooted tree edge arrays differ in length" }
        require(from.all { it in nodes.indices } && to.all { it in nodes.indices }) { "invalid tree endpoint" }
    }

    override val variables = MixedVars(spanInts = intArrayOf(root), boolVars = (nodes + edges).litVars())

    override val structuralKeyWeight: Int = (1L + nodes.size + 3L * edges.size).coerceAtMost(Int.MAX_VALUE.toLong())
        .toInt()

    override val linearForm = LinearForm.Relaxation(buildList {
        add(LinearRow.ofInts(intArrayOf(root), longArrayOf(1), LinearOp.GE, 1))
        add(LinearRow.ofInts(intArrayOf(root), longArrayOf(1), LinearOp.LE, nodes.size.toLong()))
        add(LinearRow.ofBools(nodes + IntArray(edges.size) { Lit.negate(edges[it]) }, LinearOp.EQ, edges.size + 1L))
        for (edge in edges.indices) {
            val absent = Lit.negate(edges[edge])
            if (from[edge] == to[edge]) {
                add(LinearRow.ofBools(intArrayOf(absent), LinearOp.GE, 1L))
            } else {
                add(LinearRow.ofBools(intArrayOf(absent, nodes[from[edge]]), LinearOp.GE, 1L))
                add(LinearRow.ofBools(intArrayOf(absent, nodes[to[edge]]), LinearOp.GE, 1L))
            }
        }
    })

    override fun remap(mapping: VarRemap): RootedTree =
        RootedTree(from, to, mapping.int(root), mapping.lits(nodes), mapping.lits(edges))

    override fun structuralKey(): StructuralKey = materializeKey(FactorKind.ROOTED_TREE, ::writeKey)

    override fun remapStructuralHash(mapping: VarRemap): Int =
        hashRemappedKey(FactorKind.ROOTED_TREE, mapping, ::writeKey)

    private fun writeKey(sink: KeySink) {
        sink.intVar(root)
        sink.constInts(from)
        sink.constInts(to)
        sink.boolLits(nodes)
        sink.boolLits(edges)
    }
}
