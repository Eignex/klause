package com.eignex.klause.ir

import com.eignex.klause.util.foldGraph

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

internal fun PolynomialRelation.holds(sign: Int): Boolean = when (this) {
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
        override fun equals(other: Any?): Boolean = other is Atom && polynomialFormulasEqual(this, other)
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
        internal val operandCount: Int get() = values.size

        /** Captured operands in syntax order. */
        val operands: List<PolynomialRealFormula> get() = values.toList()
        override fun equals(other: Any?): Boolean = other is And && polynomialFormulasEqual(this, other)
        private val hash = 31 * values.contentHashCode() + 1
        override fun hashCode(): Int = hash
    }

    /** Disjunction; an empty disjunction is false. */
    class Or(operands: List<PolynomialRealFormula>) : PolynomialRealFormula {
        private val values = operands.toTypedArray()
        internal val operandCount: Int get() = values.size

        /** Captured operands in syntax order. */
        val operands: List<PolynomialRealFormula> get() = values.toList()
        override fun equals(other: Any?): Boolean = other is Or && polynomialFormulasEqual(this, other)
        private val hash = 31 * values.contentHashCode() + 2
        override fun hashCode(): Int = hash
    }
}

internal class PolynomialSelection(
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
internal fun PolynomialRealFormula.children(): List<PolynomialRealFormula> = when (this) {
    is PolynomialRealFormula.And -> operands
    is PolynomialRealFormula.Or -> operands
    is PolynomialRealFormula.Not -> listOf(operand)
    is PolynomialSelection -> listOf(condition)
    else -> emptyList()
}

internal fun PolynomialRealFormula.remap(remap: VarRemap): PolynomialRealFormula =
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

internal fun PolynomialRealFormula.requireVariableCounts(
    boolCount: Int,
    realCount: Int,
    checkpoint: () -> Unit = {},
) {
    require(boolCount >= 0 && realCount >= 0) { "negative polynomial variable count" }
    val formulas = ArrayDeque<PolynomialRealFormula>()
    val expressions = ArrayDeque<PolynomialExpression>()
    val seenFormulas = HashSet<PolynomialRealFormula>()
    val seenExpressions = HashSet<PolynomialExpression>()
    formulas.addLast(this)
    while (formulas.isNotEmpty()) {
        checkpoint()
        val node = formulas.removeLast()
        if (!seenFormulas.add(node)) continue
        when (node) {
            is PolynomialRealFormula.Constant -> Unit
            is PolynomialRealFormula.BooleanVariable -> require(node.id.index < boolCount) {
                "polynomial Boolean id out of range"
            }
            is PolynomialRealFormula.Atom -> {
                expressions.addLast(node.left)
                expressions.addLast(node.right)
            }
            is PolynomialDistinct -> expressions.addAll(node.operands)
            is PolynomialSelection -> {
                require(node.result.index < realCount) { "polynomial selection result out of range" }
                formulas.addLast(node.condition)
                expressions.addLast(node.whenTrue)
                expressions.addLast(node.whenFalse)
            }
            is PolynomialRealFormula.Not -> formulas.addLast(node.operand)
            is PolynomialRealFormula.And -> formulas.addAll(node.operands)
            is PolynomialRealFormula.Or -> formulas.addAll(node.operands)
        }
    }
    while (expressions.isNotEmpty()) {
        checkpoint()
        val node = expressions.removeLast()
        if (!seenExpressions.add(node)) continue
        when (node) {
            is PolynomialExpression.Constant -> Unit
            is PolynomialExpression.Variable -> require(node.id.index < realCount) { "polynomial real id out of range" }
            is PolynomialExpression.Sum -> expressions.addAll(node.operands)
            is PolynomialExpression.Product -> expressions.addAll(node.operands)
            is PolynomialExpression.Power -> expressions.addLast(node.base)
        }
    }
}

private fun polynomialFormulasEqual(left: PolynomialRealFormula, right: PolynomialRealFormula): Boolean {
    val work = ArrayDeque<Pair<PolynomialRealFormula, PolynomialRealFormula>>()
    val seen = HashSet<PolynomialNodePair<PolynomialRealFormula>>()
    work.addLast(left to right)
    while (work.isNotEmpty()) {
        val (first, second) = work.removeLast()
        if (first === second || !seen.add(PolynomialNodePair(first, second))) continue
        when (first) {
            is PolynomialRealFormula.Constant -> {
                if (second !is PolynomialRealFormula.Constant || first.value != second.value) return false
            }
            is PolynomialRealFormula.BooleanVariable -> {
                if (second !is PolynomialRealFormula.BooleanVariable || first.id != second.id) return false
            }
            is PolynomialRealFormula.Atom -> {
                if (second !is PolynomialRealFormula.Atom || first.relation != second.relation ||
                    !polynomialExpressionsEqual(first.left, second.left) ||
                    !polynomialExpressionsEqual(first.right, second.right)
                ) return false
            }
            is PolynomialDistinct -> {
                if (second !is PolynomialDistinct || first.operands != second.operands) return false
            }
            is PolynomialSelection -> {
                if (second !is PolynomialSelection || first.result != second.result ||
                    !polynomialExpressionsEqual(first.whenTrue, second.whenTrue) ||
                    !polynomialExpressionsEqual(first.whenFalse, second.whenFalse)
                ) return false
                work.addLast(first.condition to second.condition)
            }
            is PolynomialRealFormula.Not -> {
                if (second !is PolynomialRealFormula.Not) return false
                work.addLast(first.operand to second.operand)
            }
            is PolynomialRealFormula.And, is PolynomialRealFormula.Or -> {
                val firstOperands: List<PolynomialRealFormula>
                val secondOperands: List<PolynomialRealFormula>
                when (first) {
                    is PolynomialRealFormula.And -> {
                        if (second !is PolynomialRealFormula.And) return false
                        firstOperands = first.operands
                        secondOperands = second.operands
                    }
                    is PolynomialRealFormula.Or -> {
                        if (second !is PolynomialRealFormula.Or) return false
                        firstOperands = first.operands
                        secondOperands = second.operands
                    }
                }
                if (firstOperands.size != secondOperands.size) return false
                for (index in firstOperands.indices) work.addLast(firstOperands[index] to secondOperands[index])
            }
        }
    }
    return true
}
