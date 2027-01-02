package com.eignex.klause.solver.evidence

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.realProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.linear.checkWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.RationalPolynomial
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

    private fun SourceProofContext.check(sample: Sample) = checkWitness(sample, ExecutionControl.Never)

    @Test
    fun `a cancelled witness check should leave a later check independent`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 9) }, arrayOf(Product(0, 1, 2)))
        val context = assertNotNull(source.sourceProofContext(scope))
        val point = Sample(booleanArrayOf(), longArrayOf(2, 3, 6))

        val interrupted = context.checkWitness(point, ExecutionControl { true })

        assertIs<SourceEvidenceCheck.Unavailable>(interrupted)
        assertEquals(SourceEvidenceCheck.Checked, context.check(point))
    }

    @Test
    fun `nonaffine source evidence should check the entire original point`() {
        val source = Problem(0, 3, Array(3) { IntDomain(0, 9) }, arrayOf(Product(0, 1, 2)))
        val context = assertNotNull(source.sourceProofContext(scope))
        val accepted = Sample(booleanArrayOf(), longArrayOf(2, 3, 6))
        val rejected = Sample(booleanArrayOf(), longArrayOf(2, 3, 5))

        assertEquals(SourceEvidenceCheck.Checked, context.check(accepted))
        assertIs<SourceEvidenceCheck.Rejected>(context.check(rejected))
    }

    @Test
    fun `source witness checking should read the original factor constraints`() {
        val context = assertNotNull(model.sourceProofContext(scope))

        assertIs<SourceEvidenceCheck.Rejected>(context.check(Sample(booleanArrayOf(), longArrayOf(1))))
    }

    @Test
    fun `an invented finite box should not become an original source premise`() {
        val context = assertNotNull(freeInteger().sourceProofContext(scope))

        assertFalse("int/0/lower" in context.premises)
        assertFalse("int/0/upper" in context.premises)
    }

    @Test
    fun `an original affine source should admit exact algebraic coordinates`() {
        val model = realProblem(realLower = doubleArrayOf(1.0), realUpper = doubleArrayOf(2.0))
        val context = assertNotNull(model.sourceProofContext(scope))
        val value = AlgebraicArithmetic().roots(RationalPolynomial.of(-2, 0, 1)).last()
        val sample = Sample(booleanArrayOf(), longArrayOf(), doubleArrayOf(0.0), algebraicReals = listOf(value))

        val checked = context.check(sample)

        assertEquals(SourceEvidenceCheck.Checked, checked)
    }

    @Test
    fun `a free original integer witness should have no invented finite domain restriction`() {
        val context = assertNotNull(freeInteger().sourceProofContext(scope))
        val sample = Sample(booleanArrayOf(), longArrayOf(), exactInts = listOf(parseBigInt("9223372036854775808")))

        val checked = context.check(sample)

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
        val allFalse = Sample(BooleanArray(count), longArrayOf())
        val oneTrue = Sample(BooleanArray(count) { it == 0 }, longArrayOf())

        assertIs<SourceEvidenceCheck.Rejected>(context.check(allFalse))
        assertEquals(SourceEvidenceCheck.Checked, context.check(oneTrue))
    }
}
