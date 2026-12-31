package com.eignex.klause.theory.smt

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.LiteralSplitComponent
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.theory.euf.CongruenceClosureComponent
import com.eignex.klause.util.pollStop
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// Ensures every Bool-sorted congruence node belongs to either ccTrue or ccFalse before a leaf is accepted.
internal class BoolDomainComponent(
    private val cc: CongruenceClosureComponent,
) : LiteralSplitComponent(SearchBranchKind.Finite) {
    private var ccTrue = -1
    private var ccFalse = -1
    private val nodes = IntArrayList()
    private val lits = IntArrayList()
    private val nodeToLit = MutableIntIntMap()

    fun configure(trueNode: Int, falseNode: Int) {
        ccTrue = trueNode
        ccFalse = falseNode
    }

    fun register(ccNode: Int, boolLit: Int) {
        if (nodeToLit.getOrDefault(ccNode, -1) >= 0) return
        nodeToLit.put(ccNode, boolLit)
        nodes.add(ccNode)
        lits.add(boolLit)
    }

    fun boolLitOf(ccNode: Int): Int = nodeToLit.getOrDefault(ccNode, -1)

    override fun check(context: SearchContext): ComponentCheck {
        val cancellation = context.executionControls.cancellation
        for (i in 0 until nodes.size) {
            if (cancellation.pollStop()) return ComponentCheck.Indeterminate
            val node = nodes[i]
            if (cc.areEqual(node, ccTrue) || cc.areEqual(node, ccFalse)) continue
            val lit = lits[i]
            if (context.boolValue(lit ushr 1) == null) {
                splitOn(lit)
                context.requestPropagation()
                return ComponentCheck.Feasible
            }
        }
        return ComponentCheck.Feasible
    }
}
