package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.lowering.polynomialDistinctEncoding
import com.eignex.klause.lowering.polynomialSelectionEncoding
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.numbers.BigFraction

internal data class PolynomialAtom(val polynomial: Polynomial, val relation: PolynomialRelation) {
    fun complemented(): PolynomialAtom = copy(relation = when (relation) {
        PolynomialRelation.EQ -> PolynomialRelation.NE
        PolynomialRelation.NE -> PolynomialRelation.EQ
        PolynomialRelation.LT -> PolynomialRelation.GE
        PolynomialRelation.LE -> PolynomialRelation.GT
        PolynomialRelation.GT -> PolynomialRelation.LE
        PolynomialRelation.GE -> PolynomialRelation.LT
    })

    fun holds(sign: Int): Boolean = when (relation) {
        PolynomialRelation.EQ -> sign == 0
        PolynomialRelation.NE -> sign != 0
        PolynomialRelation.LT -> sign < 0
        PolynomialRelation.LE -> sign <= 0
        PolynomialRelation.GT -> sign > 0
        PolynomialRelation.GE -> sign >= 0
    }
}

internal class PolynomialFormula private constructor(
    private val nodes: List<FormulaNode>,
    private val root: Int,
    val atoms: List<PolynomialAtom>,
    val booleanVariables: List<Int>,
) {
    val isConstantFalse: Boolean get() = (nodes[root] as? FormulaNode.Constant)?.value == false

    fun booleanRegions(
        arithmetic: PolynomialArithmetic,
        progress: PolynomialQueryProgress? = null,
        arithmeticPruning: Boolean = true,
        onConflict: ((List<PolynomialAtom>) -> Unit)? = null,
    ): Iterator<PolynomialBooleanRegion?> = PolynomialBooleanRegions(nodes, root, atoms, arithmetic, progress,
        onConflict, arithmeticPruning).prepare()

    fun withAtoms(replacements: List<PolynomialAtom>, arithmetic: PolynomialArithmetic): PolynomialFormula {
        require(replacements.size == atoms.size)
        return PolynomialFormula(nodes, root, replacements.toList(), booleanVariables).sharePredicates(arithmetic)
    }

    fun reduceBooleanDefinitions(arithmetic: PolynomialArithmetic): PolynomialFormula? {
        arithmetic.step()
        if (booleanVariables.isEmpty() || atoms.isEmpty()) return null
        val definitions = polynomialBooleanDefinitions(nodes, root, atoms, arithmetic)
        if (definitions.isEmpty()) return null
        return sharePredicates(arithmetic, definitions)
    }

    private fun sharePredicates(
        arithmetic: PolynomialArithmetic,
        definitions: Map<Int, PolynomialBooleanDefinition> = emptyMap(),
    ): PolynomialFormula = arithmetic.execution.operation {
        val sharing = PolynomialPredicateSharing(nodes, atoms, arithmetic, definitions)
        val rewrittenRoot = sharing.rewrite(root)
        val sharedRoot = sharing.compact(rewrittenRoot)
        PolynomialFormula(sharing.nodes, sharedRoot, sharing.atoms, sharing.booleanVariables())
    }

    fun forcedAtoms(arithmetic: PolynomialArithmetic): List<PolynomialAtom>? {
        val state = PolynomialBooleanPropagation(nodes, root, arithmetic, skipConfirmedParents = true)
        if (!state.initialize()) return null
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val atom = atoms[node.atom]
            if (atom.polynomial.mainVariable != null) continue
            val sign = atom.polynomial.terms.firstOrNull()?.coefficient?.signum() ?: 0
            if (!state.assign(index, if (atom.holds(sign)) TRUE else FALSE)) return null
        }
        if (!state.propagate()) return null
        val result = ArrayList<PolynomialAtom>()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val value = state.value(index)
            if (value == UNASSIGNED) continue
            val atom = atoms[node.atom]
            result.add(if (value == TRUE) atom else atom.complemented())
        }
        return result
    }

    fun refuteBooleans(
        arithmetic: PolynomialArithmetic,
        maximumAtoms: Int,
        maximumTerms: Int,
        maximumBits: Int,
    ): Boolean {
        if (booleanVariables.isEmpty() && (nodes[root] as? FormulaNode.Constant)?.value != false) return false
        return refutePolynomialBooleans(nodes, root, atoms, arithmetic, maximumAtoms, maximumTerms, maximumBits)
    }

    fun conjunctiveAtoms(
        arithmetic: PolynomialArithmetic,
        maximumAtoms: Int,
        atomIndices: MutableList<Int>? = null,
    ): List<PolynomialAtom>? {
        val result = ArrayList<PolynomialAtom>()
        val indices = if (atomIndices != null) ArrayList<Int>() else null
        val pending = IntArrayDeque()
        val visited = HashSet<Int>()
        pending.addLast(root)
        while (pending.isNotEmpty()) {
            arithmetic.step()
            val index = pending.removeLast()
            if (!visited.add(index)) continue
            when (val node = nodes[index]) {
                is FormulaNode.Constant -> if (!node.value) return null
                is FormulaNode.Atom -> {
                    result.add(atoms[node.atom])
                    if (indices != null) {
                        arithmetic.step()
                        indices.add(node.atom)
                    }
                }
                is FormulaNode.Not -> {
                    val child = nodes[node.child] as? FormulaNode.Atom ?: return null
                    val atom = atoms[child.atom]
                    if (indices != null) {
                        arithmetic.step()
                        indices.add(child.atom)
                    }
                    result.add(atom.complemented())
                }
                is FormulaNode.Junction -> {
                    if (!node.conjunction) return null
                    for (child in node.children.indices.reversed()) {
                        arithmetic.step()
                        pending.addLast(node.children[child])
                    }
                }
                is FormulaNode.BooleanVariable -> return null
            }
            if (result.size > maximumAtoms) return null
        }
        if (indices != null) {
            repeat(indices.size) { arithmetic.step() }
            atomIndices?.addAll(indices)
        }
        return result
    }

    fun witnessAtoms(arithmetic: PolynomialArithmetic, maximumAtoms: Int): List<PolynomialAtom>? {
        val result = ArrayList<PolynomialAtom>()
        val pending = IntArrayDeque()
        val visited = HashSet<Int>()
        pending.addLast(root)
        while (pending.isNotEmpty()) {
            arithmetic.step()
            val index = pending.removeLast()
            if (!visited.add(index)) continue
            when (val node = nodes[index]) {
                is FormulaNode.Constant -> if (!node.value) return null
                is FormulaNode.Atom -> result.add(atoms[node.atom])
                is FormulaNode.Not -> {
                    val child = nodes[node.child] as? FormulaNode.Atom ?: continue
                    val atom = atoms[child.atom]
                    result.add(atom.complemented())
                }
                is FormulaNode.Junction -> if (node.conjunction) {
                    for (child in node.children.indices.reversed()) {
                        arithmetic.step()
                        pending.addLast(node.children[child])
                    }
                }
                is FormulaNode.BooleanVariable -> Unit
            }
            if (result.size > maximumAtoms) return null
        }
        return result
    }

    fun completeBooleans(
        boolCount: Int,
        atomValues: IntArray,
        arithmetic: PolynomialArithmetic,
    ): BooleanArray? {
        if (booleanVariables.isEmpty()) {
            return if (truth(EMPTY_INT_ARRAY, atomValues, arithmetic) == TRUE) {
                BooleanArray(boolCount) {
                    arithmetic.step()
                    false
                }
            } else null
        }
        val initial = evaluateFixedAtoms(atomValues, arithmetic)
        return when (initial[root]) {
            TRUE -> BooleanArray(boolCount) {
                arithmetic.step()
                false
            }
            FALSE -> null
            else -> solveResidualBooleans(extractResidual(initial, arithmetic), boolCount, arithmetic)
        }
    }

    private fun evaluateFixedAtoms(atomValues: IntArray, arithmetic: PolynomialArithmetic): IntArray {
        val values = IntArray(nodes.size)
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            values[index] = when (node) {
                is FormulaNode.Constant -> if (node.value) TRUE else FALSE
                is FormulaNode.BooleanVariable -> UNASSIGNED
                is FormulaNode.Atom -> atomValues[node.atom]
                is FormulaNode.Not -> when (values[node.child]) {
                    FALSE -> TRUE
                    TRUE -> FALSE
                    else -> UNASSIGNED
                }
                is FormulaNode.Junction -> evaluateJunction(node, values, arithmetic)
            }
        }
        return values
    }

    private fun evaluateJunction(
        node: FormulaNode.Junction,
        values: IntArray,
        arithmetic: PolynomialArithmetic,
    ): Int {
        val decisive = if (node.conjunction) FALSE else TRUE
        var result = TRUE - decisive
        for (child in node.children) {
            arithmetic.step()
            val value = values[child]
            if (value == decisive) return decisive
            if (value == UNASSIGNED) result = UNASSIGNED
        }
        return result
    }

    private fun markUnassigned(initial: IntArray, arithmetic: PolynomialArithmetic): BooleanArray {
        val needed = BooleanArray(nodes.size)
        val pending = IntArrayDeque()
        needed[root] = true
        pending.addLast(root)
        while (pending.isNotEmpty()) {
            arithmetic.step()
            when (val node = nodes[pending.removeLast()]) {
                is FormulaNode.Not -> if (!needed[node.child]) {
                    needed[node.child] = true
                    pending.addLast(node.child)
                }
                is FormulaNode.Junction -> for (child in node.children) {
                    arithmetic.step()
                    if (initial[child] == UNASSIGNED && !needed[child]) {
                        needed[child] = true
                        pending.addLast(child)
                    }
                }
                else -> Unit
            }
        }
        return needed
    }

    private fun extractResidual(initial: IntArray, arithmetic: PolynomialArithmetic): ResidualFormula {
        val needed = markUnassigned(initial, arithmetic)
        val remap = IntArray(nodes.size)
        val residualNodes = ArrayList<FormulaNode>()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (!needed[index]) continue
            remap[index] = when (node) {
                is FormulaNode.BooleanVariable -> {
                    residualNodes.add(node)
                    residualNodes.lastIndex
                }
                is FormulaNode.Not -> {
                    residualNodes.add(FormulaNode.Not(remap[node.child]))
                    residualNodes.lastIndex
                }
                is FormulaNode.Junction -> compactJunction(node, initial, remap, residualNodes, arithmetic)
                is FormulaNode.Constant, is FormulaNode.Atom -> error("decided node cannot remain unassigned")
            }
        }
        return ResidualFormula(residualNodes, remap[root])
    }

    private fun compactJunction(
        node: FormulaNode.Junction,
        initial: IntArray,
        remap: IntArray,
        residualNodes: MutableList<FormulaNode>,
        arithmetic: PolynomialArithmetic,
    ): Int {
        var count = 0
        var single = -1
        for (child in node.children) {
            arithmetic.step()
            if (initial[child] == UNASSIGNED) {
                count++
                single = child
            }
        }
        if (count == 1) return remap[single]
        val children = IntArray(count)
        var write = 0
        for (child in node.children) {
            arithmetic.step()
            if (initial[child] == UNASSIGNED) children[write++] = remap[child]
        }
        residualNodes.add(FormulaNode.Junction(children, node.conjunction))
        return residualNodes.lastIndex
    }

    private fun solveResidualBooleans(
        residual: ResidualFormula,
        boolCount: Int,
        arithmetic: PolynomialArithmetic,
    ): BooleanArray? {
        val state = PolynomialBooleanPropagation(
            residual.nodes, residual.root, arithmetic, skipConfirmedParents = true, trackWitnesses = true,
        )
        if (!state.initialize()) return null
        while (true) {
            arithmetic.step()
            if (!state.propagate()) {
                if (!state.backtrack()) return null
                continue
            }
            if (state.witnessed(residual.root)) {
                val result = BooleanArray(boolCount) {
                    arithmetic.step()
                    false
                }
                for ((index, node) in residual.nodes.withIndex()) {
                    arithmetic.step()
                    if (node is FormulaNode.BooleanVariable && state.value(index) == TRUE) {
                        result[node.variable] = true
                    }
                }
                return result
            }
            check(state.decide())
        }
    }

    private class ResidualFormula(val nodes: List<FormulaNode>, val root: Int)

    fun truth(bools: IntArray, atomValues: IntArray, arithmetic: PolynomialArithmetic): Int {
        val values = IntArray(nodes.size)
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            values[index] = when (node) {
                is FormulaNode.Constant -> if (node.value) TRUE else FALSE
                is FormulaNode.BooleanVariable -> bools[node.variable]
                is FormulaNode.Atom -> atomValues[node.atom]
                is FormulaNode.Not -> when (values[node.child]) {
                    FALSE -> TRUE
                    TRUE -> FALSE
                    else -> UNASSIGNED
                }
                is FormulaNode.Junction -> {
                    val decisive = if (node.conjunction) FALSE else TRUE
                    var result = if (node.conjunction) TRUE else FALSE
                    for (child in node.children) {
                        arithmetic.step()
                        val value = values[child]
                        if (value == decisive) {
                            result = decisive
                            break
                        }
                        if (value == UNASSIGNED) result = UNASSIGNED
                    }
                    result
                }
            }
        }
        return values[root]
    }

    companion object {
        const val UNASSIGNED: Int = -1
        const val FALSE: Int = 0
        const val TRUE: Int = 1
        private val EMPTY_INT_ARRAY = IntArray(0)

        fun conjunction(atoms: List<PolynomialAtom>, arithmetic: PolynomialArithmetic): PolynomialFormula {
            val nodes = ArrayList<FormulaNode>()
            val children = IntArray(atoms.size) { index ->
                arithmetic.step()
                nodes.add(FormulaNode.Atom(index))
                index
            }
            arithmetic.step()
            nodes.add(FormulaNode.Junction(children, true))
            return PolynomialFormula(nodes, nodes.lastIndex, atoms.toList(), emptyList()).sharePredicates(arithmetic)
        }

        fun normalize(
            formula: PolynomialRealFormula,
            arithmetic: PolynomialArithmetic,
            fixed: Map<Int, BigFraction> = emptyMap(),
            sharePredicates: Boolean = true,
        ): PolynomialFormula {
            val expressions = PolynomialNormalizer(arithmetic, fixed)
            val indices = HashMap<PolynomialRealFormula, Int>()
            val nodes = mutableListOf<FormulaNode>()
            val atoms = mutableListOf<PolynomialAtom>()
            val booleans = LinkedHashSet<Int>()
            val expansions = HashMap<PolynomialRealFormula, PolynomialRealFormula>()
            val pending = ArrayDeque<Pair<PolynomialRealFormula, Boolean>>()
            pending.addLast(formula to false)
            while (pending.isNotEmpty()) {
                arithmetic.step()
                val (node, combine) = pending.removeLast()
                if (node in indices) continue
                val children = when (node) {
                    is PolynomialRealFormula.Not -> listOf(node.operand)
                    is PolynomialRealFormula.And -> node.operands
                    is PolynomialRealFormula.Or -> node.operands
                    is PolynomialDistinct -> listOf(expansions.getOrPut(node) {
                        polynomialDistinctEncoding(node, arithmetic::step)
                    })
                    is PolynomialSelection -> listOf(expansions.getOrPut(node) {
                        polynomialSelectionEncoding(node, arithmetic::step)
                    })
                    else -> emptyList()
                }
                if (!combine && children.isNotEmpty()) {
                    pending.addLast(node to true)
                    for (child in children.asReversed()) pending.addLast(child to false)
                    continue
                }
                val normalized = when (node) {
                    is PolynomialRealFormula.Constant -> FormulaNode.Constant(node.value)
                    is PolynomialRealFormula.BooleanVariable -> {
                        booleans.add(node.id.index)
                        FormulaNode.BooleanVariable(node.id.index)
                    }
                    is PolynomialRealFormula.Atom -> {
                        val polynomial = arithmetic.subtract(
                            expressions.normalize(node.left), expressions.normalize(node.right),
                        )
                        atoms.add(PolynomialAtom(polynomial, node.relation))
                        FormulaNode.Atom(atoms.lastIndex)
                    }
                    is PolynomialRealFormula.Not -> FormulaNode.Not(indices.getValue(node.operand))
                    is PolynomialDistinct, is PolynomialSelection -> FormulaNode.Junction(
                        intArrayOf(indices.getValue(children.single())), true,
                    )
                    is PolynomialRealFormula.And -> FormulaNode.Junction(
                        children.map {
                            arithmetic.step()
                            indices.getValue(it)
                        }.toIntArray(), true,
                    )
                    is PolynomialRealFormula.Or -> FormulaNode.Junction(
                        children.map {
                            arithmetic.step()
                            indices.getValue(it)
                        }.toIntArray(), false,
                    )
                }
                indices[node] = nodes.size
                nodes.add(normalized)
            }
            val variables = booleans.sortedWith(Comparator { left, right ->
                arithmetic.step()
                left.compareTo(right)
            })
            val normalized = PolynomialFormula(nodes, indices.getValue(formula), atoms, variables)
            return if (sharePredicates) normalized.sharePredicates(arithmetic) else normalized
        }
    }
}

internal sealed interface FormulaNode {
    data class Constant(val value: Boolean) : FormulaNode
    data class BooleanVariable(val variable: Int) : FormulaNode
    data class Atom(val atom: Int) : FormulaNode
    data class Not(val child: Int) : FormulaNode
    class Junction(val children: IntArray, val conjunction: Boolean) : FormulaNode
}

private class PolynomialNormalizer(
    private val arithmetic: PolynomialArithmetic,
    private val fixed: Map<Int, BigFraction>,
) {
    private val normalized = HashMap<PolynomialExpression, Polynomial>()

    fun normalize(expression: PolynomialExpression): Polynomial {
        val pending = ArrayDeque<Pair<PolynomialExpression, Boolean>>()
        pending.addLast(expression to false)
        while (pending.isNotEmpty()) {
            arithmetic.step()
            val (node, combine) = pending.removeLast()
            if (node in normalized) continue
            if (node is PolynomialExpression.Power && node.exponent == 0) {
                normalized[node] = Polynomial.ONE
                continue
            }
            val children = when (node) {
                is PolynomialExpression.Sum -> node.operands
                is PolynomialExpression.Product -> node.operands
                is PolynomialExpression.Power -> listOf(node.base)
                else -> emptyList()
            }
            if (!combine && children.isNotEmpty()) {
                pending.addLast(node to true)
                for (child in children.asReversed()) pending.addLast(child to false)
                continue
            }
            normalized[node] = when (node) {
                is PolynomialExpression.Constant -> Polynomial.constant(
                    BigFraction.of(node.numerator, node.denominator),
                )
                is PolynomialExpression.Variable -> fixed[node.id.index]?.let(Polynomial::constant)
                    ?: Polynomial.variable(node.id.index)
                is PolynomialExpression.Power -> arithmetic.power(normalized.getValue(node.base), node.exponent)
                is PolynomialExpression.Sum -> {
                    var value = Polynomial.ZERO
                    for (child in children) value = arithmetic.add(value, normalized.getValue(child))
                    value
                }
                is PolynomialExpression.Product -> {
                    var value = Polynomial.ONE
                    for (child in children) value = arithmetic.multiply(value, normalized.getValue(child))
                    value
                }
            }
        }
        return normalized.getValue(expression)
    }
}
