package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.formats.smtlib.SmtLibPolynomial
import com.eignex.klause.formats.smtlib.SmtLibPolynomialProblem
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

// Parses `commands` after the declarations of the reals x0 to x32, for a source the complete search decides alone.
internal fun unprobedSource(commands: String): UnprobedSource =
    UnprobedSource(SmtLibPolynomial.parse((0..32).joinToString(" ") { "(declare-const x$it Real)" } + " " + commands))

// Every solve grants the witness probe and its fast refuters no work.
internal class UnprobedSource(private val problem: SmtLibPolynomialProblem) {
    val formula get() = problem.formula
    val boolCount get() = problem.boolCount
    val realCount get() = problem.realCount

    fun solve(
        params: QfNraParams = QfNraParams(),
        condition: PolynomialCondition = PolynomialCondition(),
    ): QfNraResult = problem.solve(params.unprobed(), condition)

    fun satisfyingAssignment(
        params: QfNraParams = QfNraParams(),
        condition: PolynomialCondition = PolynomialCondition(),
    ): QfNraAssignment = problem.satisfyingAssignment(params.unprobed(), condition)

    fun query(params: QfNraParams = QfNraParams()): QfNraQuery =
        QfNraQuery(formula, boolCount, realCount, params.unprobed(), PolynomialCondition())

    fun invocation(params: QfNraParams = QfNraParams()): PolynomialTheoryInvocation =
        PolynomialTheoryService(formula, boolCount, realCount).invocation(params.unprobed())

    fun verifyWitnesses(
        pins: List<Boolean>,
        params: QfNraParams = QfNraParams(),
        verify: (Boolean, QfNraAssignment) -> Unit,
    ) = problem.verifyWitnesses(pins, params.unprobed(), verify)

    fun conjunctiveAtoms(arithmetic: PolynomialArithmetic = PolynomialArithmetic()): List<PolynomialAtom> =
        problem.conjunctiveAtoms(arithmetic)

    private fun QfNraParams.unprobed() = copy(witnessWork = 0)
}

// Solves the parsed formula over all of its declared Booleans and reals.
internal fun SmtLibPolynomialProblem.solve(
    params: QfNraParams = QfNraParams(),
    condition: PolynomialCondition = PolynomialCondition(),
): QfNraResult = formula.solve(boolCount, realCount, params, condition)

internal fun PolynomialRealFormula.solve(
    boolCount: Int,
    realCount: Int,
    params: QfNraParams = QfNraParams(),
    condition: PolynomialCondition = PolynomialCondition(),
): QfNraResult = QfNraQuery(this, boolCount, realCount, params, condition).use { query ->
    generateSequence { }.firstNotNullOf { query.next() }
}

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

internal fun SmtLibPolynomialProblem.reduced(): PolynomialFormulaReduction {
    val arithmetic = PolynomialArithmetic()
    return PolynomialFormula.normalize(formula, arithmetic).reduced(realCount, arithmetic)
}

internal fun SmtLibPolynomialProblem.booleanRegions(): List<PolynomialBooleanRegion> {
    val arithmetic = PolynomialArithmetic()
    return PolynomialFormula.normalize(formula, arithmetic).booleanRegions(arithmetic)
        .asSequence().filterNotNull().toList()
}

internal fun SmtLibPolynomialProblem.refutesBooleans(): Boolean {
    val arithmetic = PolynomialArithmetic()
    return PolynomialFormula.normalize(formula, arithmetic).refuteBooleans(arithmetic, 128, 2048, 4096)
}

// Checks one retained invocation under each value of the first Boolean in turn and verifies the witness it finds.
internal fun SmtLibPolynomialProblem.verifyWitnesses(
    pins: List<Boolean>,
    params: QfNraParams = QfNraParams(),
    verify: (Boolean, QfNraAssignment) -> Unit,
) = PolynomialTheoryService(formula, boolCount, realCount).invocation(params).use { invocation ->
    for (pin in pins) {
        val result = invocation.check(PolynomialCondition(bools = mapOf(0 to pin)))
        val witness = assertIs<QfNraResult.Satisfiable>(result).assignment
        assertEquals(pin, witness.boolValue(0))
        verify(pin, witness)
    }
}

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
