package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialTerm
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.children
import com.eignex.klause.ir.holds
import com.eignex.klause.lowering.polynomialDistinctEncoding
import com.eignex.klause.lowering.polynomialSelectionEncoding
import com.eignex.klause.util.foldGraph
import com.eignex.klause.util.postOrder
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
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

    fun holds(sign: Int): Boolean = relation.holds(sign)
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
    ): Iterator<PolynomialBooleanRegion?> = booleanRegionSearch(
        arithmetic, progress, arithmeticPruning, onConflict,
    ).prepare()

    fun booleanRegionSearch(
        arithmetic: PolynomialArithmetic,
        progress: PolynomialQueryProgress? = null,
        arithmeticPruning: Boolean = true,
        onConflict: ((List<PolynomialAtom>) -> Unit)? = null,
    ): PolynomialBooleanRegions = PolynomialBooleanRegions(
        nodes, root, atoms, arithmetic, progress, onConflict, arithmeticPruning,
    )

    // Prepares an assumption-tracked CDCL formula over this base formula plus explicit condition assumptions.
    fun conditionedAssumptions(
        condition: PolynomialCondition,
        arithmetic: PolynomialArithmetic,
    ): ConditionedPolynomialAssumptions {
        val extendedNodes = ArrayList<FormulaNode>(nodes.size + condition.lower.size + condition.upper.size)
        val extendedAtoms = ArrayList<PolynomialAtom>(atoms.size + condition.lower.size + condition.upper.size)
        for (node in nodes) {
            arithmetic.step()
            extendedNodes.add(node)
        }
        for (atom in atoms) {
            arithmetic.step()
            extendedAtoms.add(atom)
        }
        val boolNodes = HashMap<Int, Int>()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node is FormulaNode.BooleanVariable) boolNodes[node.variable] = index
        }
        val assumptionLits = IntArrayList()
        val assumptionKinds = IntArrayList()
        val assumptionIds = IntArrayList()
        val atomNodes = IntArrayList()
        for ((id, truth) in condition.bools) {
            arithmetic.step()
            val nodeIndex = boolNodes[id] ?: continue
            assumptionLits.add(PolynomialBooleanPropagation.lit(nodeIndex, if (truth) TRUE else FALSE))
            assumptionKinds.add(ASSUMPTION_BOOL)
            assumptionIds.add(id)
        }
        fun addBoundAssumptions(bounds: Map<Int, BigFraction>, relation: PolynomialRelation, kind: Int) {
            for ((col, value) in bounds) {
                arithmetic.step()
                val polynomial = arithmetic.subtract(
                    Polynomial.variable(col),
                    Polynomial.constant(value),
                )
                val atomId = extendedAtoms.size
                extendedAtoms.add(PolynomialAtom(polynomial, relation))
                val nodeIndex = extendedNodes.size
                extendedNodes.add(FormulaNode.Atom(atomId))
                assumptionLits.add(PolynomialBooleanPropagation.lit(nodeIndex, TRUE))
                assumptionKinds.add(kind)
                assumptionIds.add(col)
                atomNodes.add(nodeIndex)
            }
        }
        addBoundAssumptions(condition.lower, PolynomialRelation.GE, ASSUMPTION_LOWER)
        addBoundAssumptions(condition.upper, PolynomialRelation.LE, ASSUMPTION_UPPER)
        return ConditionedPolynomialAssumptions(
            formula = PolynomialFormula(extendedNodes, root, extendedAtoms, booleanVariables),
            nodes = extendedNodes,
            root = root,
            atoms = extendedAtoms,
            assumptionLits = assumptionLits.toIntArray(),
            assumptionKinds = assumptionKinds.toIntArray(),
            assumptionIds = assumptionIds.toIntArray(),
            assumptionAtomNodes = atomNodes.toIntArray(),
            conditionBools = condition.bools,
        )
    }

    fun withAtoms(replacements: List<PolynomialAtom>, arithmetic: PolynomialArithmetic): PolynomialFormula {
        require(replacements.size == atoms.size)
        return PolynomialFormula(nodes, root, replacements.toList(), booleanVariables).sharePredicates(arithmetic)
    }

    @Suppress("LongMethod", "LongParameterList")
    fun conjoinCondition(
        condition: PolynomialCondition,
        boolCount: Int,
        realCount: Int,
        arithmetic: PolynomialArithmetic,
        fixed: Map<Int, BigFraction> = emptyMap(),
        booleanDefinitions: Map<Int, PolynomialBooleanDefinition> = emptyMap(),
        substitute: ((Polynomial) -> Polynomial)? = null,
    ): PolynomialFormula {
        val polyCache = if (fixed.isEmpty()) null else HashMap<Polynomial, Polynomial>()
        fun specialize(polynomial: Polynomial): Polynomial {
            if (fixed.isEmpty()) return polynomial
            polyCache?.get(polynomial)?.let { return it }
            var current = polynomial
            for (variable in polynomial.variables) {
                arithmetic.step()
                val value = fixed[variable] ?: continue
                current = arithmetic.substitute(current, variable, Polynomial.constant(value))
            }
            polyCache?.put(polynomial, current)
            return current
        }
        val nextAtoms = ArrayList<PolynomialAtom>(atoms.size + condition.lower.size + condition.upper.size)
        for (atom in atoms) {
            arithmetic.step()
            nextAtoms.add(if (fixed.isEmpty()) atom else PolynomialAtom(specialize(atom.polynomial), atom.relation))
        }
        val nextNodes = ArrayList<FormulaNode>(
            nodes.size + condition.bools.size * 2 + condition.lower.size + condition.upper.size + 1,
        )
        nextNodes.addAll(nodes)
        val conjuncts = IntArrayList()
        conjuncts.add(root)
        val booleans = LinkedHashSet<Int>(booleanVariables)
        val existingBoolNodes = HashMap<Int, Int>()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node is FormulaNode.BooleanVariable) existingBoolNodes[node.variable] = index
        }
        for ((id, value) in condition.bools) {
            arithmetic.step()
            require(id in 0 until boolCount) { "conditioned Boolean id out of range" }
            val definition = booleanDefinitions[id]
            if (definition != null) {
                val defined = if (value == definition.sameTruth) definition.atom else definition.atom.complemented()
                var polynomial = defined.polynomial
                if (substitute != null) polynomial = substitute(polynomial)
                polynomial = specialize(polynomial)
                nextAtoms.add(PolynomialAtom(polynomial, defined.relation))
                nextNodes.add(FormulaNode.Atom(nextAtoms.lastIndex))
                conjuncts.add(nextNodes.lastIndex)
                continue
            }
            booleans.add(id)
            var nodeIndex = existingBoolNodes[id] ?: run {
                nextNodes.add(FormulaNode.BooleanVariable(id))
                nextNodes.lastIndex.also { existingBoolNodes[id] = it }
            }
            if (!value) {
                nextNodes.add(FormulaNode.Not(nodeIndex))
                nodeIndex = nextNodes.lastIndex
            }
            conjuncts.add(nodeIndex)
        }
        fun addBound(id: Int, value: BigFraction, relation: PolynomialRelation) {
            arithmetic.step()
            require(id in 0 until realCount) { "conditioned real id out of range" }
            var polynomial = Polynomial.of(
                listOf(
                    PolynomialTerm(Monomial.of(mapOf(id to 1)), BigFraction.ONE),
                    PolynomialTerm(Monomial.ONE, value.negated()),
                ),
            )
            if (substitute != null) polynomial = substitute(polynomial)
            polynomial = specialize(polynomial)
            nextAtoms.add(PolynomialAtom(polynomial, relation))
            nextNodes.add(FormulaNode.Atom(nextAtoms.lastIndex))
            conjuncts.add(nextNodes.lastIndex)
        }
        for ((id, value) in condition.lower) {
            if (condition.upper[id] == value) {
                addBound(id, value, PolynomialRelation.EQ)
            } else {
                addBound(id, value, PolynomialRelation.GE)
            }
        }
        for ((id, value) in condition.upper) {
            if (condition.lower[id] == value) continue
            addBound(id, value, PolynomialRelation.LE)
        }
        arithmetic.step()
        val newRoot = if (conjuncts.size == 1) {
            root
        } else {
            nextNodes.add(FormulaNode.Junction(IntArray(conjuncts.size) { conjuncts[it] }, true))
            nextNodes.lastIndex
        }
        val sortedBooleans = booleans.sortedWith(Comparator { left, right ->
            arithmetic.step()
            left.compareTo(right)
        })
        return PolynomialFormula(nextNodes, newRoot, nextAtoms, sortedBooleans).sharePredicates(arithmetic)
    }

    fun reduceBooleanDefinitions(arithmetic: PolynomialArithmetic): PolynomialFormula? =
        reduceBooleanDefinitionsWithMap(arithmetic)?.first

    fun reduceBooleanDefinitionsWithMap(
        arithmetic: PolynomialArithmetic,
    ): Pair<PolynomialFormula, Map<Int, PolynomialBooleanDefinition>>? {
        arithmetic.step()
        if (booleanVariables.isEmpty() || atoms.isEmpty()) return null
        val definitions = polynomialBooleanDefinitions(nodes, root, atoms, arithmetic)
        if (definitions.isEmpty()) return null
        return sharePredicates(arithmetic, definitions) to definitions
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
        val state = PolynomialBooleanPropagation(nodes, root, arithmetic)
        if (!state.initialize()) return null
        if (!state.assignConstantAtoms(atoms)) return null
        if (!state.propagate()) return null
        return state.assignedAtoms(atoms)
    }

    // Returns the highest-impact unassigned Boolean variable id after unit propagation,
    // `NO_BOOLEAN_DECISION` when none remain, or `BOOLEAN_DECISION_CONFLICT` on conflict.
    @Suppress("ReturnCount")
    fun unassignedBooleanDecision(arithmetic: PolynomialArithmetic): Int {
        if (booleanVariables.isEmpty()) return NO_BOOLEAN_DECISION
        val state = PolynomialBooleanPropagation(nodes, root, arithmetic)
        if (!state.initialize() || !state.assignConstantAtoms(atoms) || !state.propagate()) {
            return BOOLEAN_DECISION_CONFLICT
        }
        val refCounts = IntArray(nodes.size)
        for (node in nodes) {
            arithmetic.step()
            when (node) {
                is FormulaNode.Not -> refCounts[node.child]++
                is FormulaNode.Junction -> for (c in node.children) refCounts[c]++
                else -> Unit
            }
        }
        var bestVar = NO_BOOLEAN_DECISION
        var bestCount = -1
        for (i in nodes.indices) {
            arithmetic.step()
            val node = nodes[i] as? FormulaNode.BooleanVariable ?: continue
            if (state.value(i) != UNASSIGNED) continue
            val count = refCounts[i]
            if (count > bestCount || (count == bestCount && (bestVar < 0 || node.variable < bestVar))) {
                bestCount = count
                bestVar = node.variable
            }
        }
        return bestVar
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
        val indices = if (atomIndices != null) ArrayList<Int>() else null
        val result = conjuncts(arithmetic, maximumAtoms, indices, partial = false) ?: return null
        if (indices != null) {
            repeat(indices.size) { arithmetic.step() }
            atomIndices?.addAll(indices)
        }
        return result
    }

    fun witnessAtoms(arithmetic: PolynomialArithmetic, maximumAtoms: Int): List<PolynomialAtom>? =
        conjuncts(arithmetic, maximumAtoms, indices = null, partial = true)

    // The atoms every model satisfies. A `partial` answer skips the parts that are not atoms of the top conjunction;
    // otherwise such a part leaves no answer.
    private fun conjuncts(
        arithmetic: PolynomialArithmetic,
        maximumAtoms: Int,
        indices: MutableList<Int>?,
        partial: Boolean,
    ): List<PolynomialAtom>? {
        val result = ArrayList<PolynomialAtom>()
        val pending = IntArrayDeque()
        val visited = HashSet<Int>()
        pending.addLast(root)
        while (pending.isNotEmpty()) {
            arithmetic.step()
            val index = pending.removeLast()
            if (!visited.add(index)) continue
            val node = nodes[index]
            val atom = node as? FormulaNode.Atom
                ?: (node as? FormulaNode.Not)?.let { nodes[it.child] as? FormulaNode.Atom }
            when {
                node is FormulaNode.Constant -> if (!node.value) return null
                atom != null -> {
                    if (indices != null) {
                        arithmetic.step()
                        indices.add(atom.atom)
                    }
                    result.add(if (atom === node) atoms[atom.atom] else atoms[atom.atom].complemented())
                }
                node is FormulaNode.Junction && node.conjunction -> {
                    for (child in node.children.indices.reversed()) {
                        arithmetic.step()
                        pending.addLast(node.children[child])
                    }
                }
                !partial -> return null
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
            return if (truth(EMPTY_INT_ARRAY, atomValues, arithmetic) == TRUE) allFalse(boolCount, arithmetic) else null
        }
        val initial = evaluate(atomValues, arithmetic) { UNASSIGNED }
        return when (initial[root]) {
            TRUE -> allFalse(boolCount, arithmetic)
            FALSE -> null
            else -> solveResidualBooleans(extractResidual(initial, arithmetic), boolCount, arithmetic)
        }
    }

    private fun allFalse(boolCount: Int, arithmetic: PolynomialArithmetic) = BooleanArray(boolCount) {
        arithmetic.step()
        false
    }

    fun truth(bools: IntArray, atomValues: IntArray, arithmetic: PolynomialArithmetic): Int =
        evaluate(atomValues, arithmetic) { bools[it] }[root]

    private inline fun evaluate(
        atomValues: IntArray,
        arithmetic: PolynomialArithmetic,
        boolValue: (Int) -> Int,
    ): IntArray {
        val values = IntArray(nodes.size)
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            values[index] = when (node) {
                is FormulaNode.Constant -> if (node.value) TRUE else FALSE
                is FormulaNode.BooleanVariable -> boolValue(node.variable)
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
            residual.nodes, residual.root, arithmetic, trackWitnesses = true,
        )
        if (!state.solveBoolean()) return null
        val result = allFalse(boolCount, arithmetic)
        for ((index, node) in residual.nodes.withIndex()) {
            arithmetic.step()
            if (node is FormulaNode.BooleanVariable && state.value(index) == TRUE) {
                result[node.variable] = true
            }
        }
        return result
    }

    private class ResidualFormula(val nodes: List<FormulaNode>, val root: Int)

    companion object {
        const val UNASSIGNED: Int = -1
        const val FALSE: Int = 0
        const val TRUE: Int = 1
        const val ASSUMPTION_BOOL: Int = 0
        const val ASSUMPTION_LOWER: Int = 1
        const val ASSUMPTION_UPPER: Int = 2
        const val NO_BOOLEAN_DECISION: Int = -1
        const val BOOLEAN_DECISION_CONFLICT: Int = -2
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
            val nodes = mutableListOf<FormulaNode>()
            val atoms = mutableListOf<PolynomialAtom>()
            val booleans = LinkedHashSet<Int>()
            val expansions = HashMap<PolynomialRealFormula, PolynomialRealFormula>()
            val root = foldGraph(formula, { arithmetic.step() }, { node ->
                when (node) {
                    is PolynomialDistinct -> listOf(expansions.getOrPut(node) {
                        polynomialDistinctEncoding(node, arithmetic::step)
                    })
                    is PolynomialSelection -> listOf(expansions.getOrPut(node) {
                        polynomialSelectionEncoding(node, arithmetic::step)
                    })
                    else -> node.children()
                }
            }) { node, operands ->
                nodes += when (node) {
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
                    is PolynomialRealFormula.Not -> FormulaNode.Not(operands.single())
                    is PolynomialDistinct, is PolynomialSelection -> FormulaNode.Junction(
                        intArrayOf(operands.single()), true,
                    )
                    is PolynomialRealFormula.And -> FormulaNode.Junction(
                        operands.onEach { arithmetic.step() }.toIntArray(), true,
                    )
                    is PolynomialRealFormula.Or -> FormulaNode.Junction(
                        operands.onEach { arithmetic.step() }.toIntArray(), false,
                    )
                }
                nodes.lastIndex
            }
            val variables = booleans.sortedWith(Comparator { left, right ->
                arithmetic.step()
                left.compareTo(right)
            })
            val normalized = PolynomialFormula(nodes, root, atoms, variables)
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

    fun normalize(expression: PolynomialExpression): Polynomial =
        normalized.postOrder(expression, { arithmetic.step() }, { node ->
            if (node is PolynomialExpression.Power && node.exponent == 0) emptyList() else node.children()
        }) { node, operands ->
            when (node) {
                is PolynomialExpression.Constant -> Polynomial.constant(
                    BigFraction.of(node.numerator, node.denominator),
                )
                is PolynomialExpression.Variable -> fixed[node.id.index]?.let(Polynomial::constant)
                    ?: Polynomial.variable(node.id.index)
                is PolynomialExpression.Power ->
                    if (node.exponent == 0) Polynomial.ONE else arithmetic.power(operands.single(), node.exponent)
                is PolynomialExpression.Sum -> operands.fold(Polynomial.ZERO, arithmetic::add)
                is PolynomialExpression.Product -> operands.fold(Polynomial.ONE, arithmetic::multiply)
            }
        }
}

internal data class PolynomialConflictCore(
    val bools: Set<Int> = emptySet(),
    val lower: Set<Int> = emptySet(),
    val upper: Set<Int> = emptySet(),
) {
    companion object {
        val EMPTY = PolynomialConflictCore()
    }
}

internal sealed interface ForcedAssumptionState {
    data class Conflict(val core: PolynomialConflictCore) : ForcedAssumptionState
    class Consistent(
        val state: PolynomialBooleanPropagation,
        val atoms: List<PolynomialAtom>,
        val atomNodes: IntArray,
    ) : ForcedAssumptionState
}

internal class ConditionedPolynomialAssumptions(
    val formula: PolynomialFormula,
    val nodes: List<FormulaNode>,
    val root: Int,
    val atoms: List<PolynomialAtom>,
    val assumptionLits: IntArray,
    val assumptionKinds: IntArray,
    val assumptionIds: IntArray,
    val assumptionAtomNodes: IntArray,
    val conditionBools: Map<Int, Boolean>,
) {
    fun coreFromIndices(indices: IntArray): PolynomialConflictCore {
        if (indices.isEmpty()) return PolynomialConflictCore.EMPTY
        val bools = LinkedHashSet<Int>()
        val lower = LinkedHashSet<Int>()
        val upper = LinkedHashSet<Int>()
        for (i in indices.indices) {
            val idx = indices[i]
            val id = assumptionIds[idx]
            when (assumptionKinds[idx]) {
                PolynomialFormula.ASSUMPTION_BOOL -> bools.add(id)
                PolynomialFormula.ASSUMPTION_LOWER -> lower.add(id)
                PolynomialFormula.ASSUMPTION_UPPER -> upper.add(id)
            }
        }
        return PolynomialConflictCore(bools, lower, upper)
    }

    fun coreForAtomIndices(
        consistent: ForcedAssumptionState.Consistent,
        coreAtomIndices: IntArray?,
    ): PolynomialConflictCore {
        if (coreAtomIndices == null) {
            return coreFromIndices(IntArray(assumptionLits.size) { it })
        }
        val coreNodes = IntArray(coreAtomIndices.size) { consistent.atomNodes[coreAtomIndices[it]] }
        return coreFromIndices(consistent.state.assumptionCoreForNodes(coreNodes))
    }

    fun regionSearch(
        arithmetic: PolynomialArithmetic,
        progress: PolynomialQueryProgress? = null,
        onConflict: ((List<PolynomialAtom>) -> Unit)? = null,
    ): PolynomialBooleanRegions = PolynomialBooleanRegions(
        nodes = nodes,
        root = root,
        atoms = atoms,
        arithmetic = arithmetic,
        progress = progress,
        onConflict = onConflict,
        assumptions = assumptionLits,
        assumptionAtomNodes = assumptionAtomNodes,
        extraConditionBools = conditionBools,
    )

    fun forcedAtomsWithAssumptions(arithmetic: PolynomialArithmetic): ForcedAssumptionState {
        val state = PolynomialBooleanPropagation(
            nodes = nodes,
            root = root,
            arithmetic = arithmetic,
            assumptions = assumptionLits,
        )
        if (!state.initialize() || !state.assignConstantAtoms(atoms)) {
            return ForcedAssumptionState.Conflict(PolynomialConflictCore.EMPTY)
        }
        while (true) {
            arithmetic.step()
            val conflict = state.propagateConflict()
            if (conflict != PolynomialBooleanPropagation.NO_CONFLICT) {
                if (!state.analyzeAndBackjump(conflict)) {
                    return ForcedAssumptionState.Conflict(PolynomialConflictCore.EMPTY)
                }
                continue
            }
            if (state.currentLevel >= assumptionLits.size) break
            when (state.assumeNext()) {
                BooleanDecideOutcome.DECIDED, BooleanDecideOutcome.RESTARTED -> Unit
                BooleanDecideOutcome.ASSUMPTION_CONFLICT ->
                    return ForcedAssumptionState.Conflict(coreFromIndices(state.conflictAssumptionIndices))
                BooleanDecideOutcome.COMPLETE -> break
            }
        }
        val forcedAtoms = ArrayList<PolynomialAtom>()
        val forcedNodes = IntArrayList()
        for ((index, node) in nodes.withIndex()) {
            arithmetic.step()
            if (node !is FormulaNode.Atom) continue
            val value = state.value(index)
            if (value == PolynomialFormula.UNASSIGNED) continue
            val atom = atoms[node.atom]
            forcedAtoms.add(if (value == PolynomialFormula.TRUE) atom else atom.complemented())
            forcedNodes.add(index)
        }
        return ForcedAssumptionState.Consistent(state, forcedAtoms, forcedNodes.toIntArray())
    }

    fun refuteBooleanWithCore(arithmetic: PolynomialArithmetic): PolynomialConflictCore? {
        val state = PolynomialBooleanPropagation(
            nodes = nodes,
            root = root,
            arithmetic = arithmetic,
            assumptions = assumptionLits,
        )
        if (!state.initialize() || !state.assignConstantAtoms(atoms)) return PolynomialConflictCore.EMPTY
        while (true) {
            arithmetic.step()
            val conflict = state.propagateConflict()
            if (conflict != PolynomialBooleanPropagation.NO_CONFLICT) {
                if (!state.analyzeAndBackjump(conflict)) return PolynomialConflictCore.EMPTY
                continue
            }
            when (state.decideNext()) {
                BooleanDecideOutcome.DECIDED, BooleanDecideOutcome.RESTARTED -> Unit
                BooleanDecideOutcome.COMPLETE -> return null
                BooleanDecideOutcome.ASSUMPTION_CONFLICT -> return coreFromIndices(state.conflictAssumptionIndices)
            }
        }
    }
}
