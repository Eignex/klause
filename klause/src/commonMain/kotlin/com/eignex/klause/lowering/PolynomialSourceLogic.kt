package com.eignex.klause.lowering

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourcePredicate
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.unaryMinus

internal fun List<PolynomialRealFormula>.liftLogicalSource(
    capture: (PolynomialExpression) -> PolynomialQuadraticLifting.Affine,
    isRealColumn: (Int) -> Boolean,
    stop: ExecutionControl,
): List<LinearSourceExtension.Logical> {
    val lifted = map { it.liftLogicalRow(capture, isRealColumn, stop) }
    if (lifted.none { it.hasRealComparison(isRealColumn) }) return lifted
    // The strict real lane needs every logical atom to have a linear projection.
    return lifted.map { it.withLinearDistinct(stop) }
}

private fun PolynomialRealFormula.liftLogicalRow(
    capture: (PolynomialExpression) -> PolynomialQuadraticLifting.Affine,
    isRealColumn: (Int) -> Boolean,
    stop: ExecutionControl,
): LinearSourceExtension.Logical {
    val nodes = ArrayList<LinearSourcePredicate>()
    val indices = HashMap<PolynomialRealFormula, Int>()
    val work = ArrayDeque<Pair<PolynomialRealFormula, Boolean>>()
    work.addLast(this to false)
    while (work.isNotEmpty()) {
        stop.polynomialSourceCheckpoint(1L)
        val (formula, ready) = work.removeLast()
        if (formula in indices) continue
        val children = formula.logicalChildren()
        if (!ready && children.isNotEmpty()) {
            work.addLast(formula to true)
            for (child in children.asReversed()) work.addLast(child to false)
            continue
        }
        val node = when (formula) {
            is PolynomialRealFormula.Constant -> LinearSourcePredicate.Fixed(formula.value)
            is PolynomialRealFormula.Not -> LinearSourcePredicate.Not(indices.getValue(formula.operand))
            is PolynomialRealFormula.And, is PolynomialRealFormula.Or ->
                LinearSourcePredicate.Junction(children.map(indices::getValue), formula is PolynomialRealFormula.And)
            is PolynomialRealFormula.Atom -> {
                val difference = PolynomialRealLowering.sum(listOf(formula.left,
                    PolynomialRealLowering.negate(formula.right, stop)), stop)
                LinearSourcePredicate.Comparison(capture(difference).logicalOperand(stop), formula.relation)
            }
            is PolynomialDistinct -> {
                val operands = formula.operands.map { capture(it).logicalOperand(stop) }
                if (operands.any { operand -> operand.terms.any { isRealColumn(it.column) } }) {
                    linearDistinct(operands, nodes, stop)
                } else {
                    LinearSourcePredicate.Distinct(operands)
                }
            }
            else -> error("unsupported logical source node")
        }
        indices[formula] = nodes.size
        nodes += node
    }
    return LinearSourceExtension.Logical(nodes, indices.getValue(this))
}

private fun PolynomialRealFormula.logicalChildren(): List<PolynomialRealFormula> = when (this) {
    is PolynomialRealFormula.Not -> listOf(operand)
    is PolynomialRealFormula.And -> operands
    is PolynomialRealFormula.Or -> operands
    else -> emptyList()
}

private fun PolynomialQuadraticLifting.Affine.logicalOperand(stop: ExecutionControl): LinearSourcePredicate.Affine =
    LinearSourcePredicate.Affine(terms(stop), constant)

internal fun LinearSourceExtension.Logical.withLinearDistinct(stop: ExecutionControl): LinearSourceExtension.Logical {
    if (nodes.none { it is LinearSourcePredicate.Distinct }) return this
    val result = ArrayList<LinearSourcePredicate>(nodes.size)
    val mapped = IntArray(nodes.size)
    for ((index, node) in nodes.withIndex()) {
        stop.polynomialSourceCheckpoint(1L)
        val replacement = when (node) {
            is LinearSourcePredicate.Not -> LinearSourcePredicate.Not(mapped[node.operand])
            is LinearSourcePredicate.Junction -> {
                stop.polynomialSourceCheckpoint(node.operands.size.toLong())
                LinearSourcePredicate.Junction(node.operands.map { mapped[it] }, node.conjunction)
            }
            is LinearSourcePredicate.Distinct -> linearDistinct(node.operands, result, stop)
            else -> node
        }
        mapped[index] = result.size
        result += replacement
    }
    return LinearSourceExtension.Logical(result, mapped[root])
}

internal fun QuadraticSourceDefinition.Selection.logicalLink(): LinearSourceExtension.Logical {
    val nodes = condition.nodes.toMutableList()
    fun equal(branch: Int): LinearSourcePredicate.Comparison {
        val terms = listOf(LinearSourceTerm(result, SemanticRational.ONE),
            LinearSourceTerm(branch, SemanticRational.ofLong(-1L)))
        return LinearSourcePredicate.Comparison(
            LinearSourcePredicate.Affine(terms, BigFraction.ZERO), PolynomialRelation.EQ,
        )
    }
    val falseTest = nodes.size.also { nodes += LinearSourcePredicate.Not(condition.root) }
    val trueEqual = nodes.size.also { nodes += equal(whenTrue) }
    val falseEqual = nodes.size.also { nodes += equal(whenFalse) }
    val trueCase = nodes.size.also {
        nodes += LinearSourcePredicate.Junction(listOf(condition.root, trueEqual), conjunction = true)
    }
    val falseCase = nodes.size.also {
        nodes += LinearSourcePredicate.Junction(listOf(falseTest, falseEqual), conjunction = true)
    }
    val root = nodes.size
    nodes += LinearSourcePredicate.Junction(listOf(trueCase, falseCase), conjunction = false)
    return LinearSourceExtension.Logical(nodes, root)
}

private fun linearDistinct(
    operands: List<LinearSourcePredicate.Affine>,
    nodes: MutableList<LinearSourcePredicate>,
    stop: ExecutionControl,
): LinearSourcePredicate {
    val comparisons = ArrayList<Int>()
    for (first in operands.indices) {
        val left = operands[first]
        for (second in first + 1 until operands.size) {
            val right = operands[second]
            stop.polynomialSourceCheckpoint(1L + left.terms.size + right.terms.size)
            val negated = right.terms.map { term ->
                val coefficient = term.coefficient
                term.copy(coefficient = SemanticRational.of(-coefficient.numerator, coefficient.denominator))
            }
            comparisons += nodes.size
            nodes += LinearSourcePredicate.Comparison(
                LinearSourcePredicate.Affine(left.terms + negated, left.constant - right.constant),
                PolynomialRelation.NE,
            )
        }
    }
    return LinearSourcePredicate.Junction(comparisons, conjunction = true)
}
