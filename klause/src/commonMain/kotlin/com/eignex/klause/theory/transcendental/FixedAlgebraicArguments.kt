package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.RationalPolynomial
import com.eignex.klause.arithmetic.polynomial.mapStored
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.SourceRealId
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.util.numbers.BigFraction

internal class FixedAlgebraicArguments(
    source: TranscendentalFormula,
    fixed: Map<SourceRealId, PolynomialExpression.Constant>,
    private val parent: PolynomialArithmetic,
) {
    private val stop = parent.execution.cancellation
    private val work = ArithmeticBudget(stop, 8192L)
    private val numeric = TranscendentalArithmetic(work)
    private val polynomial = parent.withControl(work).also { work.execution = it.execution }
    private val algebraic = AlgebraicArithmetic(polynomial)
    private val atoms by lazy(LazyThreadSafetyMode.NONE) {
        val required = source.requiredAtoms(numeric::step) { true }
        val sourceAtoms = polynomialProposal(TranscendentalFormula.And(required), numeric)
        polynomial.execution.operation {
            val rational = fixed.entries.associate { (id, value) ->
                polynomial.step()
                id.index to BigFraction.of(value.numerator, value.denominator)
            }
            PolynomialFormula.normalize(sourceAtoms, polynomial, rational, sharePredicates = false).atoms
        }
    }

    fun shared(left: TranscendentalExpression, right: TranscendentalExpression): TranscendentalExpression.Variable? {
        val variable = (left as? TranscendentalExpression.Variable)
            ?: (right as? TranscendentalExpression.Variable) ?: return null
        val value = ((if (variable == left) right else left) as? TranscendentalExpression.ExactValue)
            ?.value?.algebraic ?: return null
        if (value.rational != null || work.limitReached) return null
        return parent.execution.handoff {
            try {
                val required = atoms
                polynomial.execution.operation {
                    variable.takeIf { isFixed(variable.id.index, value, required) }
                }
            } catch (_: PolynomialResourceLimit) {
                null
            } catch (interrupted: PolynomialInterrupted) {
                if (stop() || !work.limitReached) throw interrupted
                null
            } catch (interrupted: TranscendentalInterrupted) {
                if (stop() || !work.limitReached) throw interrupted
                null
            }
        }
    }

    private fun isFixed(id: Int, value: AlgebraicReal, required: List<PolynomialAtom>): Boolean {
        val constraints = required.mapNotNull { atom ->
            polynomial.step()
            val expression = atom.polynomial
            if (expression.variables.singleOrNull() != id) return@mapNotNull null
            val coefficients = polynomial.coefficients(expression, id).mapStored(BigFraction.ZERO, { it.isZero }) {
                polynomial.step()
                it.coefficient(Monomial.ONE)
            }
            atom to RationalPolynomial(coefficients)
        }
        val equation = constraints.firstOrNull { (atom, coefficients) ->
            polynomial.step()
            atom.relation == PolynomialRelation.EQ && algebraic.signAt(coefficients, value) == 0
        } ?: return false
        // Every source solution selects a root of this required equation. Other required unary atoms
        // can exclude conjugates without assigning any value under a disjunction or conditional.
        var found = false
        for (root in algebraic.roots(equation.second)) {
            val allowed = constraints.all { (atom, coefficients) ->
                atom.holds(algebraic.signAt(coefficients, root))
            }
            if (allowed) {
                if (found || algebraic.compare(root, value) != 0) return false
                found = true
            }
        }
        return found
    }
}
