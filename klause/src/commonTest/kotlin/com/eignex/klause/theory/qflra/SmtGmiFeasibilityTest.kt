package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.bounding.LpPremisedBound
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.bounding.LpSearchPolicy
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.lp.engine.exactEntries
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class SmtGmiFeasibilityTest {
    @Test
    fun `a strict mixed trial should refute only the sibling that bounds its real deviation`() {
        val zero = ExactLpSide(ExactLpNumber.of(0L))
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))
        val quarter = BigFraction.of(BIG_ONE, bigIntOf(4))
        val model = ExactLpModel(
            listOf(exactEntries(2L), exactEntries(3L, 1L)),
            listOf(ExactLpNumber.of(1L), ExactLpNumber.of(quarter)),
            listOf(
                exactColumn(),
                ExactLpColumn(
                    ExactLpBounds(zero.copy(strict = true), ExactLpSide(ExactLpNumber.of(half))), integral = false,
                ),
                ExactLpColumn(ExactLpBounds(zero, zero), integral = false),
                exactColumn(integral = false),
            ),
            List(2) { ExactLpRow() },
            ExactLpObjective(List(4) { zero.number }),
        )
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            val context = SearchSession(listOf(lp), atoms = SearchAtomRegistry(1))
            assertTrue(lp.install(model, model))
            assertIs<ComponentResult.Consistent>(context.initialize())
            val state = assertNotNull(lp.state)
            val hint = assertNotNull(SmtGmiBasis.capture(FloatLpResult(
                Basis(intArrayOf(0, 3), arrayOf(VarStatus.BASIC, VarStatus.AT_LOWER, VarStatus.FIXED, VarStatus.BASIC)),
                0.0, DoubleArray(2), doubleArrayOf(0.5, 0.0), exactState = state,
            )))
            val point = listOf(quarter, BigFraction.of(BIG_ONE, bigIntOf(6)))
            val guard = SearchDecision.Bool(0)
            assertIs<ComponentResult.Consistent>(context.push(guard))
            val bound = LpPremisedBound(3, false, zero, SearchAtomPremise.Asserted(guard))
            assertEquals(LpBoundBatchResult.Applied(1), lp.assertBounds(listOf(bound)))
            val guarded = lp.state

            val guardedTrial = assertIs<SmtGmiFeasibility.Trial>(prepareSmtGmi(
                lp, hint, point, context, LpSolveContext.Production, ExecutionControl.Never,
            ))
            val conflict = assertIs<SmtGmiFeasibility.Conflict>(guardedTrial.solve())
            assertContentEquals(intArrayOf(1), conflict.explanation.literals)
            assertSame(guarded, lp.state)

            context.popTo(0)
            assertIs<ComponentResult.Consistent>(context.push(SearchDecision.Bool(1)))
            val sibling = lp.state
            assertNull(guardedTrial.solve())
            val siblingTrial = assertIs<SmtGmiFeasibility.Trial>(prepareSmtGmi(
                lp, hint, point, context, LpSolveContext.Production, ExecutionControl.Never,
            ))
            val witness = assertIs<SmtGmiFeasibility.Point>(siblingTrial.solve())
            assertEquals(listOf(BigFraction.ZERO, BigFraction.of(BIG_ONE, bigIntOf(3))), witness.values)
            assertSame(sibling, lp.state)
        }
    }

    @Test
    fun `tableau GMI separation should run on models with more than 128 rows`() {
        val extraRows = 128
        val totalRows = 2 + extraRows
        val zero = ExactLpSide(ExactLpNumber.of(0L))
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))
        val quarter = BigFraction.of(BIG_ONE, bigIntOf(4))
        val model = ExactLpModel(
            listOf(exactEntries(2L), exactEntries(3L, 1L)),
            List(totalRows) { row ->
                when (row) {
                    0 -> ExactLpNumber.of(1L)
                    1 -> ExactLpNumber.of(quarter)
                    else -> zero.number
                }
            },
            buildList {
                add(exactColumn())
                add(ExactLpColumn(
                    ExactLpBounds(zero.copy(strict = true), ExactLpSide(ExactLpNumber.of(half))), integral = false,
                ))
                add(ExactLpColumn(ExactLpBounds(zero, zero), integral = false))
                add(exactColumn(integral = false))
                repeat(extraRows) { add(exactColumn(integral = false)) }
            },
            List(totalRows) { ExactLpRow() },
            ExactLpObjective(List(2 + totalRows) { zero.number }),
        )
        LpPropagator(object : LpSearchPolicy {}).use { lp ->
            val context = SearchSession(listOf(lp), atoms = SearchAtomRegistry(1))
            assertTrue(lp.install(model, model))
            assertIs<ComponentResult.Consistent>(context.initialize())
            val state = assertNotNull(lp.state)
            val basicVars = IntArray(totalRows) { slot ->
                when (slot) {
                    0 -> 0
                    1 -> 3
                    else -> 2 + slot
                }
            }
            val statuses = Array(2 + totalRows) { col ->
                when (col) {
                    0 -> VarStatus.BASIC
                    1 -> VarStatus.AT_LOWER
                    2 -> VarStatus.FIXED
                    else -> VarStatus.BASIC
                }
            }
            val hint = assertNotNull(SmtGmiBasis.capture(FloatLpResult(
                Basis(basicVars, statuses),
                0.0, DoubleArray(totalRows), doubleArrayOf(0.5, 0.0), exactState = state,
            )))
            val point = listOf(quarter, BigFraction.of(BIG_ONE, bigIntOf(6)))
            val guard = SearchDecision.Bool(0)
            assertIs<ComponentResult.Consistent>(context.push(guard))
            val bound = LpPremisedBound(3, false, zero, SearchAtomPremise.Asserted(guard))
            assertEquals(LpBoundBatchResult.Applied(1), lp.assertBounds(listOf(bound)))

            val trial = assertIs<SmtGmiFeasibility.Trial>(prepareSmtGmi(
                lp, hint, point, context, LpSolveContext.Production, ExecutionControl.Never,
            ))
            val conflict = assertIs<SmtGmiFeasibility.Conflict>(trial.solve())

            assertContentEquals(intArrayOf(1), conflict.explanation.literals)
        }
    }
}
