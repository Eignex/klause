package com.eignex.klause.formats

import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SemanticRational
import com.eignex.util.numbers.BigFraction

internal class MipExpressionSections(
    val objective: MipExpressionTree?,
    rows: List<MipExpressionRow>,
) {
    val rows = rows.toList()
    val isEmpty: Boolean get() = objective == null && rows.isEmpty()
}

internal class MipExpressionRow(
    val name: String?,
    val expression: MipExpressionTree,
    val relation: PolynomialRelation,
    val bound: SemanticRational,
)

internal val mipExpressionDomainMargin = BigFraction.ofLong(10_000_000_000L).reciprocal()

internal enum class MipExpressionOpcode(val arity: IntRange) {
    CONSTANT(0..0),
    VARIABLE(0..0),
    PLUS(0..Int.MAX_VALUE),
    MINUS(2..2),
    MULTIPLY(0..Int.MAX_VALUE),
    DIVIDE(2..2),
    UMINUS(1..1),
    SQUARE(1..1),
    SQRT(1..1),
    SIN(1..1),
    COS(1..1),
    TAN(1..1),
    POW(2..2),
    EXP(1..1),
    LOG(1..1),
    LOG2(1..1),
    LOG10(1..1),
    LOGISTIC(1..1),
    TANH(1..1),
    SIGNPOW(2..2),
}

internal sealed interface MipExpressionData {
    data class Constant(val value: BigFraction) : MipExpressionData
    data class Variable(val name: String) : MipExpressionData
    data object None : MipExpressionData
}

internal fun mipExpressionOpcode(name: String, error: (String) -> Nothing): MipExpressionOpcode =
    MipExpressionOpcode.entries.firstOrNull { it.name.equals(name, ignoreCase = true) }
        ?: error("unsupported nonlinear expression opcode '$name'")

internal class MipExpressionTree private constructor(private val nodes: List<Node>) {
    private data class Node(
        val opcode: MipExpressionOpcode,
        val data: MipExpressionData,
        val children: Int,
        val insidePower: Boolean,
    )

    fun <T : Any> fold(
        constant: (BigFraction) -> T,
        variable: (String, Boolean) -> T,
        apply: (MipExpressionOpcode, List<T>) -> T,
    ): T {
        val values = ArrayDeque<T>()
        for (node in nodes.asReversed()) {
            val value = when (val data = node.data) {
                is MipExpressionData.Constant -> constant(data.value)
                is MipExpressionData.Variable -> variable(data.name, node.insidePower)
                MipExpressionData.None -> apply(node.opcode, List(node.children) { values.removeLast() })
            }
            values.addLast(value)
        }
        return values.single()
    }

    class Capture {
        private class Pending(
            val index: Int,
            val opcode: MipExpressionOpcode,
            val data: MipExpressionData,
            val insidePower: Boolean,
        ) {
            var children = 0
        }

        private val nodes = ArrayList<Pending>()
        private val ancestors = ArrayDeque<Pending>()
        private var incomplete = 0

        fun acceptsParent(parent: Int): Boolean {
            if (nodes.isEmpty()) return parent == -1
            for (ancestor in ancestors.asReversed()) {
                if (ancestor.index == parent) return ancestor.children < ancestor.opcode.arity.last
                if (!validArity(ancestor)) return false
            }
            return false
        }

        fun isComplete(): Boolean = nodes.isNotEmpty() && incomplete == 0

        fun add(opcode: MipExpressionOpcode, data: MipExpressionData, parent: Int, error: (String) -> Nothing) {
            val validData = when (opcode) {
                MipExpressionOpcode.CONSTANT -> data is MipExpressionData.Constant
                MipExpressionOpcode.VARIABLE -> data is MipExpressionData.Variable
                else -> data == MipExpressionData.None
            }
            if (!validData) error("invalid nonlinear expression data for ${opcode.name}")
            if (nodes.isEmpty()) {
                if (parent != -1) error("nonlinear expression root must have parent -1")
            } else {
                while (ancestors.isNotEmpty() && ancestors.last().index != parent) {
                    validateArity(ancestors.removeLast(), error)
                }
                val ancestor = ancestors.lastOrNull() ?: error("nonlinear expression parent $parent is not an ancestor")
                if (ancestor.children == ancestor.opcode.arity.last) {
                    error("too many operands for nonlinear expression opcode ${ancestor.opcode.name}")
                }
                ancestor.children++
                if (ancestor.children == ancestor.opcode.arity.first) incomplete--
            }
            val ancestor = ancestors.lastOrNull()
            val insidePower = ancestor != null && (ancestor.opcode == MipExpressionOpcode.POW || ancestor.insidePower)
            val node = Pending(nodes.size, opcode, data, insidePower)
            if (opcode.arity.first != 0) incomplete++
            nodes.add(node)
            ancestors.addLast(node)
        }

        fun finish(error: (String) -> Nothing): MipExpressionTree {
            if (nodes.isEmpty()) error("missing nonlinear expression tree")
            for (node in ancestors) validateArity(node, error)
            return MipExpressionTree(nodes.map { Node(it.opcode, it.data, it.children, it.insidePower) })
        }

        private fun validateArity(node: Pending, error: (String) -> Nothing) {
            if (!validArity(node)) {
                error("invalid operand count for nonlinear expression opcode ${node.opcode.name}")
            }
        }

        private fun validArity(node: Pending): Boolean = node.children in node.opcode.arity
    }
}
