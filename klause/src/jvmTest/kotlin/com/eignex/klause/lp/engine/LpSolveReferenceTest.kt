package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.test.fail

class LpSolveReferenceTest {
    @Test
    fun `certified persistent results should agree with the exact reference`() {
        val results = listOf(
            LpBuilder().build(Sense.MINIMIZE),
            singleRowLp(longArrayOf(1L), Relation.GE, 3L) { addVar(0L, 10L, cost = 1L) },
            infeasible,
            singleRealRowLp(doubleArrayOf(1.0), Relation.GE, 3.0) { addRealVar(0.0, 10.0, cost = 1.0) },
        ).map { certified(it) } + certified(coverModel(upper = 3L), pivotLimit = 1)

        assertTrue(results.any { it.verdict == LpVerdict.ATTAINED_OPTIMUM })
        assertTrue(results.any { it.verdict == LpVerdict.INFEASIBLE })
        assertTrue(results.any { it.verdict == LpVerdict.CERTIFIED_BOUND })
    }

    @Test
    fun `a cancelled persistent solve should claim nothing`() {
        val result = certified(pairCovers(3L, 1L, 2L, 5L, upper = 9L), cancellation = ExecutionControl { true })

        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
        assertNull(result.exactPrimal)
        assertNull(result.lowerBound)
    }

    @Test
    fun `gated resolves should agree with the exact reference on the enforced rows`() {
        newPersistentLpSolver(infeasible).use { solver ->
            assertEquals(LpVerdict.INFEASIBLE, certifyLpResult(infeasible, solver, solver.solve()).verdict)

            val released = assertNotNull(solver.resolveGated(booleanArrayOf(false)))
            assertTrue(released.optimal)
            assertTrue(released.objective == 0.0)
            assertIs<LpReferenceResult.Feasible>(LpReferenceAdapter().solve(infeasible, booleanArrayOf(false)))

            assertNull(solver.resolveGated(booleanArrayOf(true)))
            assertNotNull(solver.infeasibleRay)
            assertIs<LpReferenceResult.Infeasible>(LpReferenceAdapter().solve(infeasible, booleanArrayOf(true)))
        }
    }

    @Test
    fun `an unattained strict infimum should keep a persistent bound without a witness`() {
        val model = singleRealRowLp(doubleArrayOf(1.0), Relation.GE, 0.0, strict = true) {
            addRealVar(0.0, 1.0, cost = 1.0)
        }

        val result = certified(model)

        assertEquals(LpVerdict.CERTIFIED_BOUND, result.verdict)
        assertEquals(BigFraction.ZERO, result.lowerBound)
    }

    @Test
    fun `rebound open columns should validate against the rebound finite box`() {
        for (lowerOpen in listOf(false, true)) {
            val model = LpBuilder().apply {
                val x = addFreeVar(
                    if (lowerOpen) null else 0L,
                    if (lowerOpen) 0L else null,
                    cost = if (lowerOpen) 1L else -1L,
                )
                val relation = if (lowerOpen) Relation.GE else Relation.LE
                addRow(intArrayOf(x), longArrayOf(1L), relation, if (lowerOpen) -5L else 5L)
            }.build(Sense.MINIMIZE)
            val rebound = model.rebind(
                longArrayOf(if (lowerOpen) -3L else 0L),
                longArrayOf(if (lowerOpen) 0L else 3L),
            )
            val state = LpExactState(
                assertNotNull(rebound.authoritativeModel()),
                boundRevision = 1L,
                popRevision = 1L,
                rowRevision = 1L,
            )

            val result = newPersistentLpSolver(model.authorityWorkingModel()).use { solver ->
                assertTrue(solver.adopt(state))
                certifyLpResult(assertNotNull(state.toWorkingModel()), solver, solver.resolveBounds())
            }

            assertEquals(LpVerdict.ATTAINED_OPTIMUM, result.verdict)
            assertEquals(listOf(BigFraction.ofLong(if (lowerOpen) -3L else 3L)), result.exactPrimal)
            assertEquals(BigFraction.ofLong(-3L), result.lowerBound)
            assertAgrees(rebound, result)
        }
    }

    private val infeasible = singleRowLp(longArrayOf(1L), Relation.GE, 2L) { addVar(0L, 1L) }

    private fun certified(
        model: LpModel,
        pivotLimit: Int = 0,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): CertifiedLpResult = newPersistentLpSolver(model, cancellation, iterationLimit = pivotLimit).use { solver ->
        certifyLpResult(model, solver, solver.solve(), cancellation)
    }.also { assertAgrees(model, it) }

    private fun assertAgrees(model: LpModel, result: CertifiedLpResult) {
        val adapter = LpReferenceAdapter()
        when (val reference = adapter.solve(model)) {
            is LpReferenceResult.Declined -> fail("the reference declined with ${reference.reason}")

            LpReferenceResult.Infeasible -> {
                assertNull(result.exactPrimal)
                assertTrue(result.verdict == LpVerdict.INFEASIBLE || result.verdict == LpVerdict.CERTIFIED_BOUND)
            }

            is LpReferenceResult.Feasible -> {
                assertTrue(result.verdict != LpVerdict.INFEASIBLE && result.verdict != LpVerdict.UNBOUNDED)
                val expected = assertIs<LpReferenceObjective.Bound>(reference.objective)
                result.exactPrimal?.let { assertEquals(true, adapter.acceptsExact(model, it)) }
                result.lowerBound?.let { assertTrue(it <= expected.lower) }
                if (result.verdict == LpVerdict.ATTAINED_OPTIMUM) {
                    val point = assertNotNull(result.exactPrimal)
                    assertTrue(expected.attained)
                    assertEquals(expected.lower, result.lowerBound)
                    assertEquals(expected.lower, adapter.exactObjective(model, point))
                }
            }
        }
    }
}
