package com.eignex.klause.lp.engine

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.OpenIntBounds
import com.eignex.klause.lp.openLpInfeasible
import com.eignex.klause.lp.relaxation.leafRealFeasibility
import com.eignex.klause.solution.Sample
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

private class RecordingCertificationPolicy(private val accept: Boolean) : LpCertificationPolicy {
    val attempts = ArrayList<Pair<LpCertifier, Boolean>>()

    override fun accepts(certifier: LpCertifier, successful: Boolean): Boolean {
        attempts += certifier to successful
        return accept && successful
    }
}

class LpCertificationPolicyTest {

    @Test
    fun `open refutation should forward the solve context`() {
        val rows = listOf(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 2),
        )
        val policy = RecordingCertificationPolicy(accept = false)

        val rejected = openLpInfeasible(
            arrayOf(OpenIntBounds(null, null)),
            rows,
            context = LpSolveContext(certificationPolicy = policy),
        )

        assertTrue(openLpInfeasible(arrayOf(OpenIntBounds(null, null)), rows))
        assertEquals(false, rejected)
        assertTrue(LpCertifier.RATIONAL in policy.attempts.map { it.first })
    }

    @Test
    fun `leaf real feasibility should forward factory and policy`() {
        val row = Linear(longArrayOf(), intArrayOf(), doubleArrayOf(2.0), intArrayOf(0), LinearOp.EQ, 3L)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(row),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val factory = RecordingLpEngineFactory()
        val result = leafRealFeasibility(
            problem,
            objective = null,
            sample = Sample(booleanArrayOf(), longArrayOf()),
            context = LpSolveContext(factory, RecordingCertificationPolicy(accept = false)),
        )

        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        assertEquals(1, factory.calls.count { it.kind == EngineConstruction.GENERAL })
    }
}
