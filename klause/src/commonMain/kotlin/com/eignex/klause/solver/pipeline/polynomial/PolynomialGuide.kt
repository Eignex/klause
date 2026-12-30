package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.REAL_EXACT_ROUNDING_TOLERANCE
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.PolynomialDistinct
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.PolynomialSelection
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.children
import com.eignex.klause.ir.complement
import com.eignex.klause.ir.holds
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.postOrder
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs

// The formula of a nonlinear integer problem as a guide. Only the original coordinates enter the source check.
internal class PolynomialGuide(
    private val source: NonlinearIntegerProblem,
    private val columns: SourceColumns,
    private val factors: MutableList<Factor>,
    private val realSteps: MutableList<(Sample, DoubleArray) -> Unit>,
    private val stop: ExecutionControl,
    private val work: WorkMeter?,
) {
    private val variables = HashMap<Int, GuideForm>()
    private val forms = PolynomialGuideTerms(columns, factors, realSteps, variables, ::step)
    private val literals = HashMap<PolynomialRealFormula, Int>()
    var boolCount = source.boolCount
        private set

    init {
        source.integerCoordinates.forEachIndexed { id, coordinate ->
            variables[coordinate] = columns.wideIntPins[id]?.let { GuideForm(it) } ?: column(Term.ofIntVar(id))
        }
        source.realCoordinates.forEachIndexed { id, coordinate -> variables[coordinate] = column(Term.ofRealVar(id)) }
    }

    private class Interrupted : Exception()

    private fun step() {
        if (stop()) throw Interrupted()
        work?.charge(1L)
    }

    fun lower() {
        try {
            expand()
        } catch (_: Interrupted) {
            // A partial guide may contain dangling auxiliary references. Leave only the source columns.
            factors.clear()
            realSteps.clear()
            boolCount = source.boolCount
            val ints = source.integerCoordinates.size
            val reals = source.realCoordinates.size
            columns.intLowers.subList(ints, columns.intLowers.size).clear()
            columns.intUppers.subList(ints, columns.intUppers.size).clear()
            columns.realLowers.subList(reals, columns.realLowers.size).clear()
            columns.realUppers.subList(reals, columns.realUppers.size).clear()
        }
    }

    private fun expand() {
        val pending = ArrayDeque<PolynomialRealFormula>()
        val seen = HashSet<PolynomialRealFormula>()
        pending.addLast(source.formula)
        while (pending.isNotEmpty()) {
            step()
            val formula = pending.removeLast()
            if (!seen.add(formula)) continue
            when (formula) {
                is PolynomialRealFormula.And -> pending.addAll(formula.operands.asReversed())
                is PolynomialRealFormula.Atom -> assertAtom(formula, formula.relation)
                is PolynomialRealFormula.Not -> {
                    val child = formula.operand
                    if (child is PolynomialRealFormula.Atom) assertAtom(child, child.relation.complement())
                    else assertLiteral(literal(formula))
                }
                is PolynomialRealFormula.Or -> {
                    val clause = formula.operands.map(::literal)
                    if (clause.isNotEmpty()) factors += Clause(clause.toIntArray())
                }
                is PolynomialDistinct -> {
                    val operands = formula.operands.map(forms::expression)
                    for (i in operands.indices) {
                        for (j in 0 until i) compare(operands[i], operands[j], PolynomialRelation.NE)
                    }
                }
                is PolynomialRealFormula.Constant -> Unit
                else -> assertLiteral(literal(formula))
            }
        }
    }

    private fun assertAtom(atom: PolynomialRealFormula.Atom, relation: PolynomialRelation) {
        if (relation == PolynomialRelation.EQ &&
            (directProduct(atom.left, atom.right) || directProduct(atom.right, atom.left))
        ) return
        compare(forms.expression(atom.left), forms.expression(atom.right), relation)
    }

    // A named or fixed integer output lets a single product repair either operand directly.
    private fun directProduct(left: PolynomialExpression, right: PolynomialExpression): Boolean {
        fun integer(expr: PolynomialExpression): Int? {
            val id = (expr as? PolynomialExpression.Variable)?.id?.index ?: return null
            return variables[id]?.reference?.takeIf(Term::isInt)?.let(Term::intVar)
        }
        val operands = when (left) {
            is PolynomialExpression.Product -> left.operands.takeIf { it.size >= 2 } ?: return false
            is PolynomialExpression.Power -> listOf(left.base)
            else -> return false
        }
        val a = integer(operands.first()) ?: return false
        val b = integer(operands.last()) ?: return false
        // A chain of products at zero offers no inverse step. A power can propose its integer roots directly.
        if (operands.size > 2) {
            if (a != b) return false
            for (i in 1 until operands.lastIndex) {
                step()
                if (integer(operands[i]) != a) return false
            }
        }
        val output = integer(right) ?: run {
            val value = (right as? PolynomialExpression.Constant)?.fraction()?.asLong() ?: return false
            val id = columns.intLowers.size
            columns.intLowers += value
            columns.intUppers += value
            id
        }
        factors += when {
            left is PolynomialExpression.Power -> Power(a, left.exponent, output)
            operands.size > 2 -> Power(a, operands.size, output)
            else -> Product(a, b, output)
        }
        return true
    }

    private fun newLiteral(): Int = Lit.make(boolCount++, true)

    private fun assertLiteral(lit: Int) {
        factors += Clause(intArrayOf(lit))
    }

    private fun constant(value: Boolean): Int = newLiteral().also {
        assertLiteral(if (value) it else Lit.negate(it))
    }

    private fun literal(root: PolynomialRealFormula): Int =
        literals.postOrder(root, ::step, { it.children() }, ::combine)

    private fun combine(node: PolynomialRealFormula, args: List<Int>): Int =
        when (node) {
            is PolynomialRealFormula.Constant -> constant(node.value)
            is PolynomialRealFormula.BooleanVariable -> Lit.make(node.id.index, true)
            is PolynomialRealFormula.Not -> Lit.negate(args.single())
            is PolynomialRealFormula.And -> conjunction(args)
            is PolynomialRealFormula.Or -> Lit.negate(conjunction(args.map(Lit::negate)))
            is PolynomialRealFormula.Atom -> comparisonLiteral(
                forms.expression(node.left), forms.expression(node.right), node.relation,
            )
            is PolynomialDistinct -> {
                val terms = node.operands.map(forms::expression)
                conjunction(buildList {
                    for (i in terms.indices) {
                        for (j in 0 until i) add(comparisonLiteral(terms[i], terms[j], PolynomialRelation.NE))
                    }
                })
            }
            is PolynomialSelection -> {
                val output = forms.variable(node.result.index)
                val yes = comparisonLiteral(output, forms.expression(node.whenTrue), PolynomialRelation.EQ)
                val no = comparisonLiteral(output, forms.expression(node.whenFalse), PolynomialRelation.EQ)
                val condition = args.single()
                Lit.negate(conjunction(listOf(
                    Lit.negate(conjunction(listOf(condition, yes))),
                    Lit.negate(conjunction(listOf(Lit.negate(condition), no))),
                )))
            }
        }

    private fun conjunction(inputs: List<Int>): Int {
        if (inputs.isEmpty()) return constant(true)
        if (inputs.size == 1) return inputs.single()
        val result = newLiteral()
        for (input in inputs) {
            step()
            factors += Clause(intArrayOf(Lit.negate(result), input))
        }
        factors += Clause(IntArray(inputs.size + 1) { if (it == inputs.size) result else Lit.negate(inputs[it]) })
        return result
    }

    private fun comparisonLiteral(left: GuideForm?, right: GuideForm?, relation: PolynomialRelation): Int =
        newLiteral().also { compare(left, right, relation, it) }

    private fun compare(left: GuideForm?, right: GuideForm?, relation: PolynomialRelation, lit: Int = Lit.NONE) {
        step()
        if (left == null || right == null) return
        val difference = left - right
        if (difference.terms.isEmpty()) {
            if (lit != Lit.NONE) {
                val holds = relation.holds(difference.offset.compareTo(BigFraction.ZERO))
                assertLiteral(if (holds) lit else Lit.negate(lit))
            }
            return
        }
        if (difference.terms.keys.any(Term::isReal) && forms.integral(difference)) {
            val equality = relation == PolynomialRelation.EQ || relation == PolynomialRelation.NE
            if (!equality || !difference.resolvesUnitGap()) {
                integerComparison(difference, relation, lit)
                if (lit != Lit.NONE) integerComparison(difference, relation.complement(), Lit.negate(lit))
                return
            }
        }
        val op = when (relation) {
            PolynomialRelation.EQ -> LinearOp.EQ
            PolynomialRelation.NE -> LinearOp.NE
            PolynomialRelation.GE, PolynomialRelation.GT -> LinearOp.GE
            PolynomialRelation.LE, PolynomialRelation.LT -> LinearOp.LE
        }
        factors += difference.row(
            op, strict = relation == PolynomialRelation.LT || relation == PolynomialRelation.GT,
            reification = if (lit == Lit.NONE) Linear.Reification.NONE else Linear.Reification.EQUIVALENT,
            activatorLit = lit,
        )
    }

    // Mixed rows are normalized by their largest coefficient or bound. Once that makes a unit gap smaller
    // than the row's rounding allowance, a floating disequality can reject adjacent integers.
    private fun GuideForm.resolvesUnitGap(): Boolean =
        abs(offset.toDouble()) * REAL_EXACT_ROUNDING_TOLERANCE < 1.0 &&
            terms.values.all { abs(it.toDouble()) * REAL_EXACT_ROUNDING_TOLERANCE < 1.0 }

    // Keep the unit step exact until both polarities have closed bounds. Rounding them together can then
    // admit an extra proposal for source checking without excluding the integer between two strict bounds.
    private fun integerComparison(difference: GuideForm, relation: PolynomialRelation, lit: Int) {
        fun row(op: LinearOp, slack: BigFraction = BigFraction.ZERO, guard: Int = lit) {
            factors += difference.row(
                op, slack,
                reification = if (guard == Lit.NONE) Linear.Reification.NONE else Linear.Reification.IMPLIED,
                activatorLit = guard,
            )
        }
        when (relation) {
            PolynomialRelation.EQ -> row(LinearOp.EQ)
            PolynomialRelation.GE -> row(LinearOp.GE)
            PolynomialRelation.LE -> row(LinearOp.LE)
            PolynomialRelation.GT -> row(LinearOp.GE, BigFraction.ONE)
            PolynomialRelation.LT -> row(LinearOp.LE, BigFraction.MINUS_ONE)
            PolynomialRelation.NE -> {
                val lower = newLiteral()
                val upper = if (lit == Lit.NONE) Lit.negate(lower) else newLiteral().also {
                    factors += Clause(intArrayOf(Lit.negate(lit), lower, it))
                }
                row(LinearOp.LE, BigFraction.MINUS_ONE, lower)
                row(LinearOp.GE, BigFraction.ONE, upper)
            }
        }
    }
}

private fun BigFraction.asLong(): Long? = if (isInteger && num.fitsLong()) num.toLongExact() else null
