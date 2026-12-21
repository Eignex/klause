package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.FALSE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.TRUE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.UNASSIGNED
import com.eignex.util.collections.IntArrayDeque

internal class PolynomialBooleanPropagation(
    private val nodes: List<FormulaNode>,
    private val root: Int,
    private val arithmetic: PolynomialArithmetic,
    private val skipConfirmedParents: Boolean = false,
    trackWitnesses: Boolean = false,
) {
    private val values = IntArray(nodes.size) { UNASSIGNED }
    private val levels = IntArray(nodes.size)
    private val parents = List(nodes.size) {
        arithmetic.step()
        ArrayList<Int>()
    }
    private val leaves = ArrayList<Int>()
    private var nextLeaf = 0
    private val trail = ArrayList<Int>()
    private val pending = IntArrayDeque()
    private val queued = BooleanArray(nodes.size)
    private val choices = ArrayList<Choice>()
    private val witnesses = if (trackWitnesses) PolynomialBooleanWitness(nodes, values, parents, arithmetic) else null

    val trailSize: Int get() = trail.size
    val currentLevel: Int get() = choices.size
    val hasPending: Boolean get() = pending.isNotEmpty()
    var numericChanges: Long = 0
        private set

    fun value(index: Int): Int = values[index]

    fun decisionLevel(index: Int): Int = levels[index]

    fun trailAt(position: Int): Int = trail[position]

    fun witnessed(index: Int): Boolean = checkNotNull(witnesses).witnessed(index)

    fun decide(): Boolean {
        val leaf = unassignedLeaf() ?: return false
        arithmetic.step()
        choices.add(Choice(leaf, trail.size, nextLeaf))
        check(assign(leaf, FALSE))
        return true
    }

    fun initialize(): Boolean {
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            when (node) {
                is FormulaNode.Not -> addParent(node.child, index)
                is FormulaNode.Junction -> for (child in node.children) addParent(child, index)
                is FormulaNode.BooleanVariable -> leaves.add(index)
                else -> Unit
            }
            enqueue(index)
        }
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node is FormulaNode.Atom) leaves.add(index)
            if (node is FormulaNode.Constant && !assign(index, if (node.value) TRUE else FALSE)) return false
        }
        return assign(root, TRUE)
    }

    private fun addParent(child: Int, parent: Int) {
        arithmetic.step()
        parents[child].add(parent)
    }

    private fun enqueue(index: Int) {
        arithmetic.step()
        if (!queued[index]) {
            queued[index] = true
            pending.addLast(index)
        }
    }

    fun assign(index: Int, value: Int): Boolean {
        arithmetic.step()
        if (values[index] != UNASSIGNED) return values[index] == value
        values[index] = value
        levels[index] = choices.size
        witnesses?.changed(index)
        if (nodes[index] is FormulaNode.Atom) numericChanges++
        trail.add(index)
        enqueue(index)
        for (parent in parents[index]) {
            if (skipConfirmedParents) {
                arithmetic.step()
                val parentValue = values[parent]
                if (parentValue != UNASSIGNED) {
                    val confirmed = when (nodes[parent]) {
                        is FormulaNode.Junction -> parentValue == value
                        is FormulaNode.Not -> parentValue != value
                        else -> false
                    }
                    if (confirmed) continue
                }
            }
            enqueue(parent)
        }
        return true
    }

    fun propagate(): Boolean {
        while (pending.isNotEmpty()) {
            arithmetic.step()
            val index = pending.removeFirst()
            queued[index] = false
            when (val node = nodes[index]) {
                is FormulaNode.Not -> {
                    val child = values[node.child]
                    if (child != UNASSIGNED && !assign(index, TRUE - child)) return false
                    val value = values[index]
                    if (value != UNASSIGNED && !assign(node.child, TRUE - value)) return false
                }
                is FormulaNode.Junction -> if (!propagate(index, node)) return false
                else -> Unit
            }
        }
        return true
    }

    private fun propagate(index: Int, node: FormulaNode.Junction): Boolean {
        val decisive = if (node.conjunction) FALSE else TRUE
        val identity = TRUE - decisive
        var unknowns = 0
        var lastUnknown = -1
        var decided = false
        for (child in node.children) {
            arithmetic.step()
            when (values[child]) {
                decisive -> decided = true
                UNASSIGNED -> {
                    unknowns++
                    lastUnknown = child
                }
            }
        }
        if (decided && !assign(index, decisive)) return false
        if (!decided && unknowns == 0 && !assign(index, identity)) return false
        if (values[index] == identity) {
            for (child in node.children) if (!assign(child, identity)) return false
        } else if (values[index] == decisive && !decided && unknowns == 1) {
            if (!assign(lastUnknown, decisive)) return false
        }
        return true
    }

    private fun unassignedLeaf(): Int? {
        while (nextLeaf < leaves.size) {
            arithmetic.step()
            val index = leaves[nextLeaf]
            if (values[index] == UNASSIGNED) return index
            nextLeaf++
        }
        return null
    }

    fun backtrack(): Boolean {
        while (choices.isNotEmpty()) {
            arithmetic.step()
            val choice = choices.last()
            nextLeaf = minOf(nextLeaf, choice.leafCursor)
            while (pending.isNotEmpty()) {
                arithmetic.step()
                queued[pending.removeLast()] = false
            }
            while (trail.size > choice.mark) {
                arithmetic.step()
                val index = trail.removeAt(trail.lastIndex)
                values[index] = UNASSIGNED
                witnesses?.changed(index)
                if (nodes[index] is FormulaNode.Atom) numericChanges++
            }
            if (!choice.triedTrue) {
                choice.triedTrue = true
                return assign(choice.node, TRUE)
            }
            choices.removeAt(choices.lastIndex)
        }
        return false
    }

    private class Choice(val node: Int, val mark: Int, val leafCursor: Int, var triedTrue: Boolean = false)
}
