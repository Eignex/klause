package com.eignex.klause.solver.validation

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.reifiedRealRow
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertIs

class FiniteWitnessVerificationTest {
    @Test
    fun `cancelled verification should leave a finite candidate indeterminate`() {
        val model = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 10), IntDomain(0, 10)),
            factors = arrayOf(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.EQ, 10)),
        ).bake()
        val candidate = Candidate<Sample, Double?>(Sample(BooleanArray(0), longArrayOf(3, 7)), null)

        val result = finiteWitnessVerifier(model, null, ExecutionControl { true }).verify(candidate)

        assertIs<Verification.Indeterminate>(result)
    }

    @Test
    fun `continuous witness verification should follow the tolerance check`() {
        val model = realProblem(
            reifiedRealRow(Lit.make(0, true), intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0),
            numBoolVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        ).bake()
        val candidate = Candidate<Sample, Double?>(
            Sample(booleanArrayOf(true), LongArray(0), reals = doubleArrayOf(1.00000001)),
            null,
        )
        val accepted = finiteWitnessVerifier(model, null, toleranceCheck = { it.reals[0] <= 1.0000001 })
        val rejected = finiteWitnessVerifier(model, null, toleranceCheck = { false })

        assertIs<Verification.Accepted<*, *>>(accepted.verify(candidate))
        assertIs<Verification.Rejected>(rejected.verify(candidate))
        assertIs<Verification.Indeterminate>(finiteWitnessVerifier(model, null).verify(candidate))
    }

    @Test
    fun `mixed product verification should use exact rational coordinates`() {
        val source = realProblem(
            Product.mixed(0, 0, 1),
            intDomains = arrayOf(IntDomain(2, 2)),
            realLower = doubleArrayOf(0.0, 0.0),
            realUpper = doubleArrayOf(1.0, 2.0),
        ).bake()
        val third = BigFraction.ofLong(3).reciprocal()
        val samples = listOf(
            Sample(
                booleanArrayOf(),
                longArrayOf(2),
                doubleArrayOf(third.toDouble(), (third + third).toDouble()),
                listOf(third, third + third),
            ),
            Sample(
                booleanArrayOf(),
                longArrayOf(2),
                doubleArrayOf(third.toDouble(), 1.0),
                listOf(third, BigFraction.ONE),
            ),
        )

        val accepted = finiteWitnessVerifier(source, null).verify(Candidate<Sample, Double?>(samples[0], null))
        val rejected = finiteWitnessVerifier(source, null).verify(Candidate<Sample, Double?>(samples[1], null))

        assertIs<Verification.Accepted<*, *>>(accepted)
        assertIs<Verification.Rejected>(rejected)
    }

    @Test
    fun `a tolerance check cut short by cancellation should stay indeterminate`() {
        var cancelled = false
        val tolerance: (Sample) -> Boolean = {
            cancelled = true
            true
        }
        val model = realProblem(realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0)).bake()
        val point = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.5))
        val result = finiteWitnessVerifier(model, null, ExecutionControl { cancelled }, tolerance)
            .verify(Candidate(point, null))

        assertIs<Verification.Indeterminate>(result)
    }
}
