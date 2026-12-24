package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.FALSE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.TRUE
import com.eignex.klause.theory.qfnra.PolynomialFormula.Companion.UNASSIGNED
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList

internal class PolynomialBooleanPropagation(
    private val nodes: List<FormulaNode>,
    private val root: Int,
    private val arithmetic: PolynomialArithmetic,
    private val skipConfirmedParents: Boolean = false,
    private val trackWitnesses: Boolean = false,
) {
    private val values = IntArray(nodes.size) { UNASSIGNED }
    private val levels = IntArray(nodes.size)
    private val parentOffsets = IntArray(nodes.size + 1)
    private var parentTargets = IntArray(0)
    private val leaves = IntArrayList()
    private var nextLeaf = 0
    private val trail = IntArrayList()
    private val pending = IntArrayDeque()
    private val queued = BooleanArray(nodes.size)
    private val choices = ArrayList<Choice>()
    private var witnesses: PolynomialBooleanWitness? = null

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
        buildParents()
        if (trackWitnesses) {
            witnesses = PolynomialBooleanWitness(nodes, values, parentOffsets, parentTargets, arithmetic)
        }
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node is FormulaNode.Atom) leaves.add(index)
            if (node is FormulaNode.Constant && !assign(index, if (node.value) TRUE else FALSE)) return false
        }
        return assign(root, TRUE)
    }

    // Constant predicates have the same truth at every point.
    fun assignConstantAtoms(atoms: List<PolynomialAtom>): Boolean {
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val atom = atoms[node.atom]
            if (atom.polynomial.mainVariable != null) continue
            val sign = atom.polynomial.terms.firstOrNull()?.coefficient?.signum() ?: 0
            if (!assign(index, if (atom.holds(sign)) TRUE else FALSE)) return false
        }
        return true
    }

    // The atoms with a value, each stated so that it holds.
    fun assignedAtoms(atoms: List<PolynomialAtom>): List<PolynomialAtom> {
        val result = ArrayList<PolynomialAtom>()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val value = values[index]
            if (value == UNASSIGNED) continue
            val atom = atoms[node.atom]
            result.add(if (value == TRUE) atom else atom.complemented())
        }
        return result
    }

    private fun buildParents() {
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            when (node) {
                is FormulaNode.Not -> parentOffsets[node.child + 1]++
                is FormulaNode.Junction -> for (child in node.children) {
                    arithmetic.step()
                    parentOffsets[child + 1]++
                }
                is FormulaNode.BooleanVariable -> leaves.add(index)
                else -> Unit
            }
            enqueue(index)
        }
        for (i in 1..nodes.size) {
            arithmetic.step()
            parentOffsets[i] += parentOffsets[i - 1]
        }
        val targets = IntArray(parentOffsets[nodes.size])
        val cursor = parentOffsets.copyOf(nodes.size)
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            when (node) {
                is FormulaNode.Not -> targets[cursor[node.child]++] = index
                is FormulaNode.Junction -> for (child in node.children) {
                    arithmetic.step()
                    targets[cursor[child]++] = index
                }
                else -> Unit
            }
        }
        parentTargets = targets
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
        for (pos in parentOffsets[index] until parentOffsets[index + 1]) {
            val parent = parentTargets[pos]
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
                val last = trail.size - 1
                val index = trail[last]
                trail.truncateTo(last)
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
