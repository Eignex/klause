package com.eignex.klause.solver.open

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceEvidenceVerifier
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LinearSourceBindingTest {
    @Test
    fun `linear authority context should admit rows with more than 8 Booleans`() {
        val count = 12
        val boolLits = IntArray(count) { Lit.make(it, true) }
        val boolCoeffs = DoubleArray(count) { 1.0 }
        val row = Linear.real(
            intArrayOf(0), doubleArrayOf(1.0), intArrayOf(), doubleArrayOf(), LinearOp.GE, 2.0,
            boolLits = boolLits, boolCoeffs = boolCoeffs,
        )
        val model = Problem(count, 1, arrayOf(IntDomain(0, 5)), arrayOf(row))
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))

        val context = assertNotNull(
            model.linearAuthorityContext(objective, ObjectiveSense.MINIMIZE, ExecutionControl.Never),
        )
        val verifier = SourceEvidenceVerifier(context)
        val feasible = Sample(BooleanArray(count) { it == 0 }, longArrayOf(1L))
        val infeasible = Sample(BooleanArray(count), longArrayOf(1L))

        assertEquals(
            SourceEvidenceCheck.Checked,
            verifier.verify(
                SourceEvidence(context.scope, SourceClaim.Witness(feasible), SourceDerivation.SourceWitness),
            ),
        )
        assertIs<SourceEvidenceCheck.Rejected>(
            verifier.verify(
                SourceEvidence(context.scope, SourceClaim.Witness(infeasible), SourceDerivation.SourceWitness),
            ),
        )
    }

    @Test
    fun `linear authority context should stop when caller cancellation fires`() {
        val count = 12
        val boolLits = IntArray(count) { Lit.make(it, true) }
        val row = Linear.real(
            intArrayOf(0), doubleArrayOf(1.0), intArrayOf(), doubleArrayOf(), LinearOp.GE, 1.0,
            boolLits = boolLits, boolCoeffs = DoubleArray(count) { 1.0 },
        )
        val model = Problem(count, 1, arrayOf(IntDomain(0, 5)), arrayOf(row))

        assertNull(
            model.linearAuthorityContext(LinearObjective(), ObjectiveSense.MINIMIZE, ExecutionControl { true }),
        )
    }
}
