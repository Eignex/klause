package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RefinementAuxiliaryTest {
    @Test
    fun `an attained auxiliary should recover exact multipliers for a free source column`() {
        val state = LpExactState(
            exactModel(
                listOf(
                    exactColumn(integral = false),
                    exactColumn(0L, 0L, integral = false),
                    exactColumn(0L, 0L, integral = false),
                ),
                matrix = listOf(exactEntries(3L, 8L)),
                rhs = longArrayOf(1L, 1L),
            ),
        )
        LpScopedSolver(state).use { owner ->
            val result = refineLp(
                assertNotNull(state.toWorkingModel()),
                LpRefinementRequest(owner, owner.refinementCache, LpRefinementLimits(maxRounds = 0)),
            )

            val conflict = assertNotNull(result.conflict)
            val multipliers = conflict.rows.zip(conflict.multipliers).toMap()
            assertEquals(
                BigFraction.ZERO,
                assertNotNull(multipliers[0]) * BigFraction.ofLong(3L) +
                    assertNotNull(multipliers[1]) * BigFraction.ofLong(8L),
            )
            assertTrue(result.conflictUsesBasis)
            assertNull(result.witness)
            assertEquals(state, assertNotNull(result.support).state)
        }
    }

    @Test
    fun `an improving cone on an infeasible source should yield a source Farkas proof`() {
        val state = LpExactState(
            exactModel(
                listOf(
                    exactColumn(0L, integral = false),
                    exactColumn(0L, integral = false),
                    exactColumn(0L, 0L, integral = false),
                ),
                matrix = listOf(exactEntries(1L), emptyList()),
                rhs = longArrayOf(-1L),
                costs = longArrayOf(0L, -1L, 0L),
            ),
        )
        LpScopedSolver(state).use { owner ->
            val result = refineLp(
                assertNotNull(state.toWorkingModel()),
                LpRefinementRequest(owner, owner.refinementCache, LpRefinementLimits()),
                basis = Basis(intArrayOf(2), arrayOf(VarStatus.AT_LOWER, VarStatus.AT_LOWER, VarStatus.BASIC)),
            )

            val conflict = assertNotNull(result.conflict)
            assertNull(result.unboundedness)
            assertEquals(listOf(0), conflict.rows.toList())
            assertTrue(conflict.multipliers.single().signum() > 0)
            assertEquals(state, assertNotNull(result.support).state)
        }
    }

    @Test
    fun `a true recession should require an independently feasible source point`() {
        val state = LpExactState(
            exactModel(listOf(exactColumn(upper = 0L, integral = false)), costs = longArrayOf(1L)),
        )
        LpScopedSolver(state).use { owner ->
            val result = refineLp(
                assertNotNull(state.toWorkingModel()),
                LpRefinementRequest(owner, owner.refinementCache, LpRefinementLimits()),
            )

            val proof = assertNotNull(result.unboundedness)
            assertEquals(listOf(BigFraction.ZERO), proof.witness.primal)
            assertTrue(proof.direction.single().signum() < 0)
            assertTrue(result.metrics.auxiliaries > 0)
        }
    }

    @Test
    fun `a positive strict margin should give a source witness without attaining its infimum`() {
        val zero = ExactLpNumber.of(0L)
        val state = LpExactState(
            exactModel(
                listOf(
                    ExactLpColumn(
                        ExactLpBounds(ExactLpSide(zero, strict = true), ExactLpSide(ExactLpNumber.of(1L))),
                        integral = false,
                    ),
                ),
                costs = longArrayOf(1L),
            ),
        )
        LpScopedSolver(state).use { owner ->
            val result = refineLp(
                assertNotNull(state.toWorkingModel()),
                LpRefinementRequest(owner, owner.refinementCache, LpRefinementLimits()),
            )

            val point = assertNotNull(result.witness)
            assertTrue(point.primal.single() > BigFraction.ZERO)
            assertTrue(point.primal.single() <= BigFraction.ONE)
            assertEquals(point.primal.single(), point.objective)
            assertEquals(1, result.metrics.strictWitnesses)
        }
    }

    @Test
    fun `an integer recession should rescale a rational direction using an integer feasible point`() {
        val state = LpExactState(
            exactModel(listOf(exactColumn(upper = 0L)), costs = longArrayOf(1L)),
        )
        LpScopedSolver(state).use { owner ->
            val result = refineLp(
                assertNotNull(state.toWorkingModel()),
                LpRefinementRequest(owner, owner.refinementCache, LpRefinementLimits()),
                direction = doubleArrayOf(-1.0 / 3.0),
            )

            val proof = assertNotNull(result.unboundedness)
            assertEquals(listOf(BigFraction.ZERO), proof.witness.primal)
            assertEquals(listOf(BigFraction.MINUS_ONE), proof.direction)
            assertEquals(1, result.metrics.auxiliaries)
        }
    }

    @Test
    fun `a fractional integer coordinate should prevent a mixed integer unboundedness claim`() {
        val state = LpExactState(
            exactModel(
                listOf(exactColumn(), exactColumn(0L), exactColumn(0L, 0L)),
                matrix = listOf(exactEntries(2L), emptyList()),
                rhs = longArrayOf(1L),
                costs = longArrayOf(0L, -1L, 0L),
            ),
        )
        LpScopedSolver(state).use { owner ->
            val result = refineLp(
                assertNotNull(state.toWorkingModel()),
                LpRefinementRequest(owner, owner.refinementCache, LpRefinementLimits()),
            )

            assertNotNull(result.witness)
            assertNull(result.unboundedness)
            assertNull(result.conflict)
        }
    }
}
