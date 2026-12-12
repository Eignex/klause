package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.real.ExactRealValue
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalDistinct
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.lowering.PolynomialRealLowering.Companion.constant
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.algebraicFixing
import com.eignex.util.numbers.BigFraction

internal fun polynomialProposal(
    source: TranscendentalFormula,
    arithmetic: TranscendentalArithmetic,
): PolynomialRealFormula {
    val atoms = ArrayList<PolynomialRealFormula>()
    val pending = ArrayDeque<TranscendentalFormula>()
    pending.addLast(source)
    while (pending.isNotEmpty()) {
        arithmetic.step()
        when (val node = pending.removeLast()) {
            is TranscendentalFormula.And -> pending.addAll(node.operands)
            is TranscendentalDistinct -> {
                val values = node.operands.map { polynomial(it, arithmetic) }
                if (values.all { it != null }) atoms.add(PolynomialDistinct(values.filterNotNull()))
            }
            is TranscendentalFormula.Atom -> {
                val left = polynomial(node.left, arithmetic)
                val right = polynomial(node.right, arithmetic)
                if (left != null && right != null) atoms.add(PolynomialRealFormula.Atom(left, node.relation, right))
            }
            is TranscendentalFormula.BooleanVariable -> atoms.add(PolynomialRealFormula.BooleanVariable(node.id))
            is TranscendentalFormula.Constant -> atoms.add(PolynomialRealFormula.Constant(node.value))
            else -> Unit
        }
    }
    return PolynomialRealFormula.And(atoms)
}

internal class PolynomialObjectiveCutoff(val formula: PolynomialRealFormula, val coordinates: Int)

internal fun algebraicObjectiveCutoff(
    cutoff: TranscendentalFormula.Atom,
    source: TranscendentalFormula,
    sourceCoordinates: Int,
    arithmetic: TranscendentalArithmetic,
): PolynomialObjectiveCutoff? {
    require(cutoff.relation == PolynomialRelation.LT || cutoff.relation == PolynomialRelation.GT)
    val applications = cutoff.comparedApplications()
    val roots = AlgebraicCutoffRoots(sourceCoordinates, arithmetic)
    val required by lazy { source.requiredAtoms(arithmetic::step) { true }.toHashSet() }
    fun operand(expression: TranscendentalExpression): PolynomialExpression? {
        var evaluated = expression
        while (evaluated is TranscendentalExpression.Conditional) {
            arithmetic.step()
            val selected = when (val condition = evaluated.condition) {
                is TranscendentalFormula.Constant -> condition.value
                is TranscendentalFormula.Atom -> if (condition in required) true else break
                is TranscendentalFormula.Not -> {
                    val atom = condition.operand as? TranscendentalFormula.Atom ?: break
                    if (atom in required) false else break
                }
                else -> break
            }
            evaluated = if (selected) evaluated.whenTrue else evaluated.whenFalse
        }
        return polynomial(evaluated, arithmetic, roots::coordinate)
    }
    val left = operand(applications?.left ?: cutoff.left) ?: return null
    val right = operand(applications?.right ?: cutoff.right) ?: return null
    if (roots.count == sourceCoordinates) return null
    val relations = roots.relations
    if (applications?.function == TranscendentalFunction.LOG) {
        val zero = constant(BigFraction.ZERO)
        relations += PolynomialRealFormula.Atom(left, PolynomialRelation.GT, zero)
        relations += PolynomialRealFormula.Atom(right, PolynomialRelation.GT, zero)
    }
    // Equal arguments cannot strictly improve any defined application of the same function.
    val relation = if (applications?.increasing == false) PolynomialRelation.NE else cutoff.relation
    relations += PolynomialRealFormula.Atom(left, relation, right)
    return PolynomialObjectiveCutoff(PolynomialRealFormula.And(relations), roots.count)
}

private class AlgebraicCutoffRoots(first: Int, private val arithmetic: TranscendentalArithmetic) {
    private val roots = HashMap<AlgebraicReal, PolynomialExpression.Variable>()
    val relations = ArrayList<PolynomialRealFormula>()
    var count: Int = first
        private set

    fun coordinate(value: ExactRealValue): PolynomialExpression? {
        val root = value.algebraic ?: return null
        root.rational?.let { return constant(it) }
        return roots.getOrPut(root) {
            if (count == Int.MAX_VALUE) throw TranscendentalResourceLimit()
            val coordinate = PolynomialExpression.Variable(SourceRealId(count++))
            relations += algebraicFixing(coordinate, root, arithmetic::step)
            coordinate
        }
    }
}

internal fun polynomialRegion(
    atoms: List<PolynomialAtom>,
    sourceVariables: Int,
    arithmetic: TranscendentalArithmetic,
): PolynomialRealFormula? {
    val source = atoms.filter { atom ->
        arithmetic.step()
        atom.polynomial.variables.all { it < sourceVariables }
    }
    if (source.none { atom ->
            atom.polynomial.terms.any { term ->
                arithmetic.step()
                val monomial = term.monomial
                monomial.variableCount > 1 || monomial.variables.any { monomial.exponent(it) > 1 }
            }
        }) return null
    val zero = constant(BigFraction.ZERO)
    return PolynomialRealFormula.And(source.map { atom ->
        val terms = atom.polynomial.terms.map { term ->
            arithmetic.step()
            val factors = term.monomial.variables.map { variable ->
                arithmetic.step()
                PolynomialExpression.Power(PolynomialExpression.Variable(SourceRealId(variable)),
                    term.monomial.exponent(variable))
            }
            PolynomialExpression.Product(listOf(constant(term.coefficient)) + factors)
        }
        PolynomialRealFormula.Atom(PolynomialExpression.Sum(terms), atom.relation, zero)
    })
}

private fun polynomial(
    expression: TranscendentalExpression,
    arithmetic: TranscendentalArithmetic,
    exactValue: ((ExactRealValue) -> PolynomialExpression?)? = null,
): PolynomialExpression? {
    val values = HashMap<TranscendentalExpression, PolynomialExpression>()
    val pending = ArrayDeque<Pair<TranscendentalExpression, Boolean>>()
    pending.addLast(expression to false)
    while (pending.isNotEmpty()) {
        arithmetic.step()
        val (node, combine) = pending.removeLast()
        if (node in values) continue
        val children = when (node) {
            is TranscendentalExpression.Sum -> node.operands
            is TranscendentalExpression.Product -> node.operands
            is TranscendentalExpression.Power -> listOf(node.base)
            else -> emptyList()
        }
        if (!combine && children.isNotEmpty()) {
            pending.addLast(node to true)
            children.asReversed().forEach { pending.addLast(it to false) }
            continue
        }
        values[node] = when (node) {
            is TranscendentalExpression.Constant -> node.value
            is TranscendentalExpression.Variable -> PolynomialExpression.Variable(node.id)
            is TranscendentalExpression.ExactValue -> exactValue?.invoke(node.value) ?: return null
            is TranscendentalExpression.Sum -> PolynomialExpression.Sum(children.map(values::getValue))
            is TranscendentalExpression.Product -> PolynomialExpression.Product(children.map(values::getValue))
            is TranscendentalExpression.Power -> PolynomialExpression.Power(values.getValue(node.base), node.exponent)
            else -> return null
        }
    }
    return values.getValue(expression)
}
