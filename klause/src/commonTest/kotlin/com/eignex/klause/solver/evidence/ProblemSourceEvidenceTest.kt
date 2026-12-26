package com.eignex.klause.solver.evidence

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.evidence.SourceObjective
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.realProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.util.collections.Bits
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class ProblemSourceEvidenceTest {
    private val scope = SourceScope(SourceRevision("original-ir", "klause-ir-exact-v1"))
    private val model = intProblem(Linear(longArrayOf(1), intArrayOf(0), LinearOp.GE, 2), IntDomain(0, 3))

    // One integer column without source bounds, whose stored endpoints are finite.
    private fun freeInteger(): Problem {
        val open = Bits(1).also { it.set(0) }
        return Problem(0, IntBounds.fromModelBounds(longArrayOf(0), longArrayOf(100), open, open.copy()), emptyArray())
    }

    private fun witness(sample: Sample) =
        SourceEvidence(scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)

    @Test
    fun `cancelled source verification should preserve a captured witness for a later check`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 9) }, arrayOf(Product(0, 1, 2)))
        val context = assertNotNull(source.sourceProofContext(scope))
        val point = Sample(booleanArrayOf(), longArrayOf(2, 3, 6))
        val result = SourceResultCapture(context).solve(SolveResult.Sat(point), "fixture-engine")
        val evidence = assertNotNull(result.evidence)
        val claim = SourceClaim.Witness(point)
        assertEquals(SourceEvidenceCheck.Checked, evidence.verify(claim, context))

        val interrupted = evidence.verify(claim, context, cancellation = ExecutionControl { true })

        assertIs<SourceEvidenceCheck.Unavailable>(interrupted)
        assertEquals(point, assertIs<SolveResult.Sat>(result).assignment)
        assertEquals(SourceEvidenceCheck.Checked, evidence.verify(claim, context))
    }

    @Test
    fun `nonaffine source evidence should check the entire original point`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 9) }, arrayOf(Product(0, 1, 2)))
        val context = assertNotNull(source.sourceProofContext(scope))
        val verifier = SourceEvidenceVerifier(context)
        val accepted = witness(Sample(booleanArrayOf(), longArrayOf(2, 3, 6)))
        val rejected = witness(Sample(booleanArrayOf(), longArrayOf(2, 3, 5)))

        assertEquals(SourceEvidenceCheck.Checked, verifier.verify(accepted))
        assertIs<SourceEvidenceCheck.Rejected>(verifier.verify(rejected))
    }

    @Test
    fun `source witness checking should read the original factor constraints`() {
        val context = assertNotNull(model.sourceProofContext(scope))
        val evidence = witness(Sample(booleanArrayOf(), longArrayOf(1)))

        assertIs<SourceEvidenceCheck.Rejected>(SourceEvidenceVerifier(context).verify(evidence))
    }

    @Test
    fun `an invented finite box should not become an original source premise`() {
        val context = assertNotNull(freeInteger().sourceProofContext(scope))

        assertFalse("int/0/lower" in context.premises)
        assertFalse("int/0/upper" in context.premises)
    }

    @Test
    fun `invocation capture should own the explicit source pins`() {
        val assumptions = Assumptions.None.withInt(0, 2)
        val condition = assumptions.sourceCondition()
        assumptions.intValues[0] = 3

        assertEquals(BigFraction.ofLong(2), condition.lower[SourceCoordinate(SourceCoordinate.Kind.Integer, 0)])
        assertEquals(BigFraction.ofLong(2), condition.upper[SourceCoordinate(SourceCoordinate.Kind.Integer, 0)])
    }

    @Test
    fun `an original affine source should admit exact algebraic coordinates`() {
        val model = realProblem(realLower = doubleArrayOf(1.0), realUpper = doubleArrayOf(2.0))
        val context = assertNotNull(model.sourceProofContext(scope))
        val value = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1)).last()
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), algebraicReals = listOf(value))

        val checked = SourceEvidenceVerifier(context).verify(witness(sample))

        assertEquals(SourceEvidenceCheck.Checked, checked)
    }

    @Test
    fun `a free original integer witness should have no invented finite domain restriction`() {
        val context = assertNotNull(freeInteger().sourceProofContext(scope))
        val sample = Sample(booleanArrayOf(), longArrayOf(), exactInts = listOf(parseBigInt("9223372036854775808")))

        val checked = SourceEvidenceVerifier(context).verify(witness(sample))

        assertEquals(SourceEvidenceCheck.Checked, checked)
    }

    @Test
    fun `an original affine source should admit a checked improving recession ray`() {
        val model = realProblem(
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val scoped = scope.copy(objective = SourceObjective("minus-x", ObjectiveSense.MINIMIZE))
        val context = assertNotNull(
            model.sourceProofContext(
                scoped,
                LinearObjective(realCoefficients = doubleArrayOf(-1.0)),
            ),
        )
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), exactReals = listOf(BigFraction.ZERO))
        val claim = SourceClaim.Ray(sample, mapOf(SourceCoordinate(SourceCoordinate.Kind.Real, 0) to BigFraction.ONE))

        val checked = SourceEvidenceVerifier(context).verify(SourceEvidence(scoped, claim, SourceDerivation.SourceRay))

        assertEquals(SourceEvidenceCheck.Checked, checked)
    }

    @Test
    fun `source proof context should retain linear rows with more than 8 Booleans`() {
        val count = 12
        val refs = IntArray(count) { Term.ofLit(Lit.make(it, true)) }
        val coeffs = List(count) { BigFraction.ONE }
        val row = Linear.exact(refs, coeffs, LinearOp.GE, BigFraction.ONE)
        val source = Problem(count, 0, emptyArray(), arrayOf(row))
        val context = assertNotNull(source.sourceProofContext(scope))
        val verifier = SourceEvidenceVerifier(context)
        val pinnedScope = scope.copy(condition = SourceCondition(bools = (0 until count).associateWith { false }))
        val proof = SourceDerivation.Combination(
            listOf(
                SourceDerivation.Combination.Term(
                    BigFraction.ONE,
                    SourceDerivation.Premise("factor/0/row/0/booleans/0/side/0"),
                ),
            ) + (0 until count).map { id ->
                SourceDerivation.Combination.Term(BigFraction.ONE, SourceDerivation.Premise("bool/$id/false"))
            },
        )
        val clause = SourceClaim.Clause((0 until count).associateWith { true })
        val discharge = SourceDerivation.Discharge(SourceEvidence(pinnedScope, SourceClaim.Refutation, proof))
        val allFalse = Sample(BooleanArray(count), longArrayOf())
        val oneTrue = Sample(BooleanArray(count) { it == 0 }, longArrayOf())

        assertEquals(
            SourceEvidenceCheck.Checked,
            verifier.verify(SourceEvidence(scope, clause, discharge)),
        )
        assertIs<SourceEvidenceCheck.Rejected>(verifier.verify(witness(allFalse)))
        assertEquals(SourceEvidenceCheck.Checked, verifier.verify(witness(oneTrue)))
    }
}
