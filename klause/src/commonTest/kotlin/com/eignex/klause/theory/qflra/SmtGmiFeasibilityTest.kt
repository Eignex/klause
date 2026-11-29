package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SmtGmiFeasibilityTest {
    @Test
    fun `a strict mixed tableau trial should keep the fractional real coordinate required by an integer witness`() {
        val zero = ExactLpSide(ExactLpNumber.of(0L))
        val half = BigFraction.ONE / BigFraction.ofLong(2L)
        val model = ExactLpModel(
            listOf(listOf(ExactLpEntry(0, ExactLpNumber.of(2L))), listOf(ExactLpEntry(0, ExactLpNumber.of(3L)))),
            listOf(ExactLpNumber.of(1L)),
            listOf(
                ExactLpColumn(ExactLpBounds(), integral = true),
                ExactLpColumn(ExactLpBounds(zero.copy(strict = true), ExactLpSide(ExactLpNumber.of(half))),
                    integral = false),
                ExactLpColumn(ExactLpBounds(zero, zero), integral = false),
            ),
            listOf(ExactLpRow()),
            ExactLpObjective(List(3) { zero.number }),
        )
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            val context = SearchSession(emptyList())
            assertIs<ComponentResult.Consistent>(lp.initialize(context))
            assertTrue(lp.install(model, model))
            val state = assertNotNull(lp.state)
            val hint = FloatLpResult(
                Basis(intArrayOf(0), arrayOf(VarStatus.BASIC, VarStatus.AT_LOWER, VarStatus.FIXED)),
                0.0, doubleArrayOf(0.0), doubleArrayOf(0.5, 0.0), exactState = state,
            )
            val point = listOf(BigFraction.ONE / BigFraction.ofLong(4L), BigFraction.ONE / BigFraction.ofLong(6L))

            val result = trySmtGmi(
                lp, hint, point, context, LpSolveContext.Production, ExecutionControl.Never,
            ) { _, _ -> }

            val witness = assertIs<SmtGmiResult.Point>(result)
            assertEquals(listOf(BigFraction.ZERO, BigFraction.ONE / BigFraction.ofLong(3L)), witness.values)
            assertSame(state, lp.state)
        }
    }
}
