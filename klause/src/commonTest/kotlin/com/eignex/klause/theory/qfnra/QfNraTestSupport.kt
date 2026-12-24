package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.SmtLibPolynomialProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertIs
import kotlin.test.assertNotNull

// Parses `commands` after the declarations of the reals x0 to x32, one more than the witness probe admits, so that the
// complete search decides the source.
internal fun unprobedSource(commands: String): SmtLibPolynomialProblem =
    SmtLibPolynomial.parse((0..32).joinToString(" ") { "(declare-const x$it Real)" } + " " + commands)

// Solves the parsed formula over all of its declared Booleans and reals.
internal fun SmtLibPolynomialProblem.solve(
    params: QfNraParams = QfNraParams(),
    condition: PolynomialCondition = PolynomialCondition(),
): QfNraResult = solveQfNra(formula, boolCount, realCount, params, condition)

internal fun SmtLibPolynomialProblem.satisfyingAssignment(
    params: QfNraParams = QfNraParams(),
    condition: PolynomialCondition = PolynomialCondition(),
): QfNraAssignment {
    val result = solve(params, condition)
    return assertIs<QfNraResult.Satisfiable>(result, result.toString()).assignment
}

internal fun SmtLibPolynomialProblem.conjunctiveAtoms(
    arithmetic: PolynomialArithmetic = PolynomialArithmetic(),
): List<PolynomialAtom> =
    assertNotNull(PolynomialFormula.normalize(formula, arithmetic).conjunctiveAtoms(arithmetic, 128))

internal fun PolynomialFormula.reduced(
    realCount: Int,
    arithmetic: PolynomialArithmetic,
): PolynomialFormulaReduction =
    PolynomialFormulaReduction.prepare(this, realCount, arithmetic).asSequence().filterNotNull().single()

// A witness probe over a normalized formula, whose conjunctive atoms guide the proposal and whose seed is zero outside
// the fixed coordinates.
internal class CoupledProbe(
    source: SmtLibPolynomialProblem,
    private val fixed: Map<Int, BigFraction> = emptyMap(),
    work: QfNraWork? = null,
) {
    private val arithmetic = PolynomialArithmetic(work ?: ExecutionControl.Never)
    private val formula = PolynomialFormula.normalize(source.formula, arithmetic, fixed)
    private val guides = requireNotNull(formula.conjunctiveAtoms(arithmetic, 128))
    private val seed = List(source.realCount) { fixed[it] ?: BigFraction.ZERO }
    val probe = WitnessProbe(formula, source.boolCount, arithmetic, AlgebraicArithmetic(arithmetic), work)

    // The dyadic base is tried only when the term counts are given.
    fun propose(atomTermCounts: List<Int>? = guides.map { it.polynomial.terms.size }): QfNraAssignment? =
        probe.coupled(guides, seed, fixed, atomTermCounts = atomTermCounts)
}
