package com.eignex.klause.bound

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LagrangianBoundTest {

    @Test
    fun `bound should be a valid lower bound on a weighted all different`() {
        val p = intProblem(
            Array(3) { IntDomain(0, 4) },
            AllDifferent(intArrayOf(0, 1, 2)),
        )
        val obj = LinearObjective(intCoefficients = longArrayOf(1, 2, 3))
        val lb = LagrangianBound(p, obj)
        assertTrue(lb.applicable)
        val r = assertNotNull(
            lb.evaluateBound(PropagationSession(p), Double.POSITIVE_INFINITY, LongArray(lb.multiplierCount), 1).result,
        )
        assertTrue(ceil(r.boundNumerator, r.denominator) <= 4L, "bound ${r.boundNumerator}/${r.denominator} > 4")
    }

    @Test
    fun `bound should prune an infeasible all different`() {
        val p = intProblem(
            arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1)),
            AllDifferent(intArrayOf(0, 1, 2)),
        )
        val obj = LinearObjective(intCoefficients = longArrayOf(1, 1, 1))
        val lb = LagrangianBound(p, obj)
        val r = assertNotNull(
            lb.evaluateBound(PropagationSession(p), Double.POSITIVE_INFINITY, LongArray(lb.multiplierCount), 1).result,
        )
        assertTrue(r.prune)
        assertTrue(r.infeasible)
    }

    @Test
    fun `bound should be inapplicable when objective has nonzero real coefficients`() {
        val p = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 2) },
            factors = arrayOf(AllDifferent(intArrayOf(0, 1, 2))),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val obj = LinearObjective(
            intCoefficients = longArrayOf(1, 1, 1),
            realCoefficients = doubleArrayOf(-10.0),
        )
        val lb = LagrangianBound(p, obj)
        assertFalse(lb.applicable)
        val outcome = lb.evaluateBound(PropagationSession(p), 3.0, LongArray(lb.multiplierCount), 1)
        assertEquals(null, outcome.result)
    }

    @Test
    fun `bound should remain applicable on mixed model when all real objective coefficients are zero`() {
        val p = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 2) },
            factors = arrayOf(AllDifferent(intArrayOf(0, 1, 2))),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val obj = LinearObjective(
            intCoefficients = longArrayOf(1, 1, 1),
            realCoefficients = doubleArrayOf(0.0),
        )
        val lb = LagrangianBound(p, obj)
        assertTrue(lb.applicable)
        val r = assertNotNull(
            lb.evaluateBound(PropagationSession(p), Double.POSITIVE_INFINITY, LongArray(lb.multiplierCount), 1).result,
        )
        assertFalse(r.prune)
        assertEquals(3L, ceil(r.boundNumerator, r.denominator))
    }

    @Test
    fun `large assignment costs should not prune a feasible all different`() {
        val problem = intProblem(
            arrayOf(IntDomain(1, 1), IntDomain(2, 2)),
            AllDifferent(intArrayOf(0, 1)),
        )
        val objective = LinearObjective(intCoefficients = longArrayOf(1L shl 54, 0L))
        val bound = LagrangianBound(problem, objective)

        val result = assertNotNull(
            bound.evaluateBound(
                PropagationSession(problem),
                Double.POSITIVE_INFINITY,
                LongArray(bound.multiplierCount),
                1,
            ).result,
        )

        assertFalse(result.prune)
        assertEquals(1L shl 54, result.boundNumerator / result.denominator)
    }

    @Test
    fun `bound should stay valid over two coupled all different blocks`() {
        val p = intProblem(
            Array(6) { IntDomain(0, 4) },
            AllDifferent(intArrayOf(0, 1, 2)),
            AllDifferent(intArrayOf(3, 4, 5)),
            Linear(intArrayOf(1, 1), intArrayOf(0, 3), LinearOp.GE, 6),
        )
        val obj = LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1, 1, 1))
        val lb = LagrangianBound(p, obj)
        assertTrue(lb.applicable)
        assertEquals(1, lb.multiplierCount)
        val r = assertNotNull(lb.evaluateBound(PropagationSession(p), 100.0, LongArray(lb.multiplierCount), 20).result)
        // The coupling x0 + x3 >= 6 raises the true optimum to 8.
        assertFalse(r.prune)
        assertTrue(ceil(r.boundNumerator, r.denominator) <= 8L, "bound ${r.boundNumerator}/${r.denominator} > 8")
    }

    @Test
    fun `deflected ascent should lift the bound above the undualized base and stay valid`() {
        val problem = intProblem(
            Array(3) { IntDomain(0, 5) },
            AllDifferent(intArrayOf(0, 1, 2)),
            Linear(intArrayOf(2, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 10),
        )
        val lb = LagrangianBound(problem, LinearObjective(intCoefficients = longArrayOf(1, 1, 1)))
        assertTrue(lb.applicable && lb.multiplierCount == 1)
        // Polyak steps need a target near the optimum 6.
        val incumbent = 7.0

        val oneStep = assertNotNull(lb.evaluateBound(PropagationSession(problem), incumbent, LongArray(1), 1).result)
        val converged = assertNotNull(lb.evaluateBound(PropagationSession(problem), incumbent, LongArray(1), 30).result)

        val base = ceil(oneStep.boundNumerator, oneStep.denominator)
        val tightened = ceil(converged.boundNumerator, converged.denominator)
        assertTrue(base <= 3L)
        assertTrue(tightened > base)
        assertTrue(tightened <= 6L)
    }

    @Test
    fun `bound should apply to an all-different block beyond 64 variables`() {
        val n = 70
        val p = intProblem(
            Array(n) { IntDomain(0, (n - 1).toLong()) },
            AllDifferent(IntArray(n) { it }),
        )
        val obj = LinearObjective(intCoefficients = LongArray(n) { 1L })
        val lb = LagrangianBound(p, obj)
        assertTrue(lb.applicable)
        val r = assertNotNull(
            lb.evaluateBound(PropagationSession(p), Double.POSITIVE_INFINITY, LongArray(lb.multiplierCount), 1).result,
        )
        assertFalse(r.prune)
        assertEquals((n.toLong() * (n - 1)) / 2L, ceil(r.boundNumerator, r.denominator))
    }

    @Test
    fun `bound should cover disjoint blocks beyond 256 total variables`() {
        val blocks = 6
        val blockSize = 50
        val total = blocks * blockSize
        val domains = Array(total) { i ->
            val max = if (i >= (blocks - 1) * blockSize) (blockSize - 2).toLong() else (blockSize - 1).toLong()
            IntDomain(0L, max)
        }
        val factors = Array(blocks) { b ->
            AllDifferent(IntArray(blockSize) { k -> b * blockSize + k })
        }
        val p = intProblem(domains, *factors)
        val lb = LagrangianBound(p, LinearObjective(intCoefficients = LongArray(total) { 1L }))
        assertTrue(lb.applicable)
        val r = assertNotNull(
            lb.evaluateBound(PropagationSession(p), Double.POSITIVE_INFINITY, LongArray(lb.multiplierCount), 1).result,
        )
        assertTrue(r.prune)
        assertTrue(r.infeasible)
    }

    @Test
    fun `bound should be inapplicable when objective has nonzero real coefficients`() {
        val p = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 2) },
            factors = arrayOf(AllDifferent(intArrayOf(0, 1, 2))),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val obj = LinearObjective(
            intCoefficients = longArrayOf(1, 1, 1),
            realCoefficients = doubleArrayOf(-10.0),
        )
        val lb = LagrangianBound(p, obj)
        assertFalse(lb.applicable)
        val outcome = lb.evaluateBound(PropagationSession(p), 3.0, LongArray(lb.multiplierCount), 1)
        assertEquals(null, outcome.result)
    }

    @Test
    fun `bound should remain applicable on mixed model when all real objective coefficients are zero`() {
        val p = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = Array(3) { IntDomain(0, 2) },
            factors = arrayOf(AllDifferent(intArrayOf(0, 1, 2))),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val obj = LinearObjective(
            intCoefficients = longArrayOf(1, 1, 1),
            realCoefficients = doubleArrayOf(0.0),
        )
        val lb = LagrangianBound(p, obj)
        assertTrue(lb.applicable)
        val r = assertNotNull(
            lb.evaluateBound(PropagationSession(p), Double.POSITIVE_INFINITY, LongArray(lb.multiplierCount), 1).result,
        )
        assertFalse(r.prune)
        assertEquals(3L, ceil(r.boundNumerator, r.denominator))
    }

    @Test
    fun `bound should not prune a feasible all-different when work budget stops assignment early`() {
        val n = 12
        val p = intProblem(
            Array(n) { IntDomain(0, (n - 1).toLong()) },
            AllDifferent(IntArray(n) { it }),
        )
        val lb = LagrangianBound(p, LinearObjective(intCoefficients = LongArray(n) { 1L }))
        val outcome = lb.evaluateBound(
            session = PropagationSession(p),
            incumbent = Double.POSITIVE_INFINITY,
            startMultipliers = LongArray(lb.multiplierCount),
            iterations = 1,
            workBudget = 400L,
        )
        assertFalse(outcome.completed)
        assertTrue(outcome.result == null || !outcome.result.prune)
    }

    @Test
    fun `bound should exit wide domain traversal promptly when cancelled`() {
        val p = intProblem(
            arrayOf(IntDomain(0, 1_000_000L), IntDomain(0, 1_000_000L)),
            AllDifferent(intArrayOf(0, 1)),
        )
        val lb = LagrangianBound(p, LinearObjective(intCoefficients = longArrayOf(1L, 1L)))
        var polls = 0
        val outcome = lb.evaluateBound(
            session = PropagationSession(p),
            incumbent = Double.POSITIVE_INFINITY,
            startMultipliers = LongArray(lb.multiplierCount),
            iterations = 1,
            cancellation = ExecutionControl { ++polls >= 2 },
        )
        assertFalse(outcome.completed)
        assertEquals(null, outcome.result)
        assertTrue(polls <= 3)
    }

    private fun ceil(a: Long, b: Long): Long {
        val qd = a / b
        return if (a % b > 0L) qd + 1 else qd
    }
}
