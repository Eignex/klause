package com.eignex.klause.ir

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.graph.foldGraph
import com.eignex.util.graph.graphsEqual

/** Exact comparison of polynomial expressions. */
enum class PolynomialRelation {
    /** Equality. */
    EQ,

    /** Disequality. */
    NE,

    /** Strictly less. */
    LT,

    /** Less or equal. */
    LE,

    /** Strictly greater. */
    GT,

    /** Greater or equal. */
    GE,
}

// The relation that holds exactly when this one does not.
@InternalKlauseApi
fun PolynomialRelation.complement(): PolynomialRelation = when (this) {
    PolynomialRelation.EQ -> PolynomialRelation.NE
    PolynomialRelation.NE -> PolynomialRelation.EQ
    PolynomialRelation.LT -> PolynomialRelation.GE
    PolynomialRelation.LE -> PolynomialRelation.GT
    PolynomialRelation.GT -> PolynomialRelation.LE
    PolynomialRelation.GE -> PolynomialRelation.LT
}

@InternalKlauseApi
fun PolynomialRelation.holds(sign: Int): Boolean = when (this) {
    PolynomialRelation.EQ -> sign == 0
    PolynomialRelation.NE -> sign != 0
    PolynomialRelation.LT -> sign < 0
    PolynomialRelation.LE -> sign <= 0
    PolynomialRelation.GT -> sign > 0
    PolynomialRelation.GE -> sign >= 0
}

/** Immutable Boolean structure over exact polynomial relations in one coordinate scope. */
sealed interface PolynomialRealFormula {
    /** A Boolean constant. */
    data class Constant(
        /** Constant truth value. */
        val value: Boolean,
    ) : PolynomialRealFormula

    /** A Boolean coordinate in the owning scope. */
    data class BooleanVariable(
        /** Typed Boolean coordinate. */
        val id: SourceBoolId,
    ) : PolynomialRealFormula

    /** Exact polynomial comparison. */
    class Atom(
        /** Left expression. */
        val left: PolynomialExpression,
        /** Exact comparison, including strictness. */
        val relation: PolynomialRelation,
        /** Right expression. */
        val right: PolynomialExpression,
    ) : PolynomialRealFormula {
        private val hash = (31 * left.hashCode() + relation.hashCode()) * 31 + right.hashCode()
        override fun hashCode(): Int = hash
        override fun equals(other: Any?): Boolean = this === other || (
            other is Atom &&
                hash == other.hash &&
                relation == other.relation &&
                left == other.left &&
                right == other.right
            )
    }

    /** Logical complement of the complete operand. */
    class Not(
        /** Captured operand. */
        val operand: PolynomialRealFormula,
    ) : PolynomialRealFormula {
        private val hash = 31 * operand.hashCode() + 3
        override fun hashCode(): Int = hash
        override fun equals(other: Any?): Boolean = other is Not && polynomialFormulasEqual(this, other)
    }

    /** Conjunction; an empty conjunction is true. */
    class And(operands: List<PolynomialRealFormula>) : PolynomialRealFormula {
        private val values = operands.toTypedArray()

        /** Captured operands in syntax order. */
        val operands: List<PolynomialRealFormula> get() = values.toList()
        override fun equals(other: Any?): Boolean = other is And && polynomialFormulasEqual(this, other)
        private val hash = 31 * values.contentHashCode() + 1
        override fun hashCode(): Int = hash
    }

    /** Disjunction; an empty disjunction is false. */
    class Or(operands: List<PolynomialRealFormula>) : PolynomialRealFormula {
        private val values = operands.toTypedArray()

        /** Captured operands in syntax order. */
        val operands: List<PolynomialRealFormula> get() = values.toList()
        override fun equals(other: Any?): Boolean = other is Or && polynomialFormulasEqual(this, other)
        private val hash = 31 * values.contentHashCode() + 2
        override fun hashCode(): Int = hash
    }
}

@InternalKlauseApi
class PolynomialSelection(
    val result: SourceRealId,
    val condition: PolynomialRealFormula,
    val whenTrue: PolynomialExpression,
    val whenFalse: PolynomialExpression,
) : PolynomialRealFormula {
    private val hash = ((31 * result.hashCode() + condition.hashCode()) * 31 + whenTrue.hashCode()) *
        31 + whenFalse.hashCode()
    override fun hashCode(): Int = hash
    override fun equals(other: Any?): Boolean = other is PolynomialSelection && polynomialFormulasEqual(this, other)
}

// The formulas a node combines; polynomial operands of atoms and selections are not included.
@InternalKlauseApi
fun PolynomialRealFormula.children(): List<PolynomialRealFormula> = when (this) {
    is PolynomialRealFormula.And -> operands
    is PolynomialRealFormula.Or -> operands
    is PolynomialRealFormula.Not -> listOf(operand)
    is PolynomialSelection -> listOf(condition)
    else -> emptyList()
}

@InternalKlauseApi
fun PolynomialRealFormula.remap(remap: VarRemap): PolynomialRealFormula =
    foldGraph(this, {}, { it.children() }) { node, operands ->
        when (node) {
            is PolynomialRealFormula.Constant -> node
            is PolynomialRealFormula.BooleanVariable -> PolynomialRealFormula.BooleanVariable(
                requireNotNull(remap.bool(node.id)) { "removed polynomial Boolean variable" },
            )
            is PolynomialRealFormula.Atom ->
                PolynomialRealFormula.Atom(node.left.remap(remap), node.relation, node.right.remap(remap))
            is PolynomialDistinct -> PolynomialDistinct(node.operands.map { it.remap(remap) })
            is PolynomialSelection -> PolynomialSelection(
                requireNotNull(remap.real(node.result)) { "removed polynomial selection result" },
                operands.single(), node.whenTrue.remap(remap), node.whenFalse.remap(remap),
            )
            is PolynomialRealFormula.Not -> PolynomialRealFormula.Not(operands.single())
            is PolynomialRealFormula.And -> PolynomialRealFormula.And(operands)
            is PolynomialRealFormula.Or -> PolynomialRealFormula.Or(operands)
        }
    }

@InternalKlauseApi
fun PolynomialRealFormula.requireVariableCounts(
    boolCount: Int,
    realCount: Int,
    checkpoint: () -> Unit = {},
) {
    require(boolCount >= 0 && realCount >= 0) { "negative polynomial variable count" }
    forEachDistinctNode(
        checkpoint,
        onFormula = { node ->
            if (node is PolynomialRealFormula.BooleanVariable) {
                require(node.id.index < boolCount) { "polynomial Boolean id out of range" }
            } else if (node is PolynomialSelection) {
                require(node.result.index < realCount) { "polynomial selection result out of range" }
            }
        },
        onExpression = { node ->
            if (node is PolynomialExpression.Variable) {
                require(node.id.index < realCount) { "polynomial real id out of range" }
            }
        },
    )
}

// Visits every distinct formula and then every distinct expression, with one checkpoint per reference to either.
@InternalKlauseApi
inline fun PolynomialRealFormula.forEachDistinctNode(
    checkpoint: () -> Unit,
    onFormula: (PolynomialRealFormula) -> Unit = {},
    onExpression: (PolynomialExpression) -> Unit,
) {
    val formulas = ArrayDeque<PolynomialRealFormula>()
    val expressions = ArrayDeque<PolynomialExpression>()
    val seenFormulas = HashSet<PolynomialRealFormula>()
    val seenExpressions = HashSet<PolynomialExpression>()
    formulas.addLast(this)
    while (formulas.isNotEmpty()) {
        checkpoint()
        val node = formulas.removeLast()
        if (!seenFormulas.add(node)) continue
        onFormula(node)
        when (node) {
            is PolynomialRealFormula.Atom -> {
                expressions.addLast(node.left)
                expressions.addLast(node.right)
            }
            is PolynomialDistinct -> expressions.addAll(node.operands)
            is PolynomialSelection -> {
                expressions.addLast(node.whenTrue)
                expressions.addLast(node.whenFalse)
            }
            else -> Unit
        }
        formulas.addAll(node.children())
    }
    while (expressions.isNotEmpty()) {
        checkpoint()
        val node = expressions.removeLast()
        if (!seenExpressions.add(node)) continue
        onExpression(node)
        expressions.addAll(node.children())
    }
}

private fun polynomialFormulasEqual(left: PolynomialRealFormula, right: PolynomialRealFormula): Boolean =
    polynomialFormulasEqual(left, right, onTraverse = null)

@InternalKlauseApi
fun polynomialFormulasEqual(
    left: PolynomialRealFormula,
    right: PolynomialRealFormula,
    onTraverse: (() -> Unit)?,
): Boolean = left === right || (
    left.hashCode() == right.hashCode() &&
        graphsEqual(left, right, { it.children() }) { first, second ->
            onTraverse?.invoke()
            sameFormulaNode(first, second, onTraverse)
        }
    )

private fun sameFormulaNode(
    first: PolynomialRealFormula,
    second: PolynomialRealFormula,
    onTraverse: (() -> Unit)?,
): Boolean = when (first) {
    is PolynomialRealFormula.Constant -> first == second
    is PolynomialRealFormula.BooleanVariable -> first == second
    is PolynomialRealFormula.Atom -> sameAtom(first, second, onTraverse)
    is PolynomialDistinct -> first == second
    is PolynomialSelection -> sameSelection(first, second, onTraverse)
    is PolynomialRealFormula.Not -> second is PolynomialRealFormula.Not && first.hashCode() == second.hashCode()
    is PolynomialRealFormula.And -> second is PolynomialRealFormula.And && first.hashCode() == second.hashCode()
    is PolynomialRealFormula.Or -> second is PolynomialRealFormula.Or && first.hashCode() == second.hashCode()
}

private fun sameAtom(
    first: PolynomialRealFormula.Atom,
    second: PolynomialRealFormula,
    onTraverse: (() -> Unit)?,
): Boolean = second is PolynomialRealFormula.Atom &&
    first.hashCode() == second.hashCode() &&
    first.relation == second.relation &&
    polynomialExpressionsEqual(first.left, second.left, onTraverse) &&
    polynomialExpressionsEqual(first.right, second.right, onTraverse)

private fun sameSelection(
    first: PolynomialSelection,
    second: PolynomialRealFormula,
    onTraverse: (() -> Unit)?,
): Boolean = second is PolynomialSelection &&
    first.hashCode() == second.hashCode() &&
    first.result == second.result &&
    polynomialExpressionsEqual(first.whenTrue, second.whenTrue, onTraverse) &&
    polynomialExpressionsEqual(first.whenFalse, second.whenFalse, onTraverse)
