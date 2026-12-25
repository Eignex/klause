package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MixedRealCompletionTest {
    private val pairRows = listOf(intArrayOf(0, 1), intArrayOf(2, 3)).map { columns ->
        ExactRationalInequality(columns, listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)
    }

    @Test
    fun `sparse source declarations should recover beyond two hundred fifty six real columns`() {
        val rows = listOf(
            ExactRationalInequality(intArrayOf(299), listOf(BigFraction.MINUS_ONE),
                BigFraction.ZERO, strict = true),
        )

        val point = assertNotNull(completeMixedRealComponents(300, rows, SourceLpBudget(), ExecutionControl.Never))

        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `independent real components should retain exact source row agreement`() {
        val point = assertNotNull(completeMixedRealComponents(4, pairRows, SourceLpBudget(), ExecutionControl.Never))

        assertTrue(point.satisfiesSourceRows(pairRows))
    }

    @Test
    fun `independent components should share one source operation allowance`() {
        val point = completeMixedRealComponents(4, pairRows, SourceLpBudget(maxOperations = 1), ExecutionControl.Never)

        assertNull(point)
    }

    @Test
    fun `sparse source declarations should recover past ten thousand real columns`() {
        val columns = 10_001
        val rows = listOf(
            ExactRationalInequality(
                intArrayOf(columns - 1),
                listOf(BigFraction.MINUS_ONE),
                BigFraction.ZERO,
                strict = true,
            ),
        )

        val point = assertNotNull(completeMixedRealComponents(columns, rows, SourceLpBudget(), ExecutionControl.Never))

        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `real component completion should admit past one hundred thousand rows and wide scalars`() {
        val tautology = ExactRationalInequality(IntArray(0), emptyList(), BigFraction.of(BIG_ONE shl 5000, BIG_ONE))
        val active = ExactRationalInequality(
            intArrayOf(0),
            listOf(BigFraction.MINUS_ONE),
            BigFraction.ZERO,
            strict = true,
        )
        val rows = List(100_000) { tautology } + active

        val point = assertNotNull(completeMixedRealComponents(1, rows, SourceLpBudget(), ExecutionControl.Never))

        assertTrue(point.satisfiesSourceRows(listOf(active)))
    }

    @Test
    fun `tight caller work budget should stop real component completion`() {
        var charged = 0L
        val stop = ExecutionControl(Cancellation { charged >= 100L }, WorkMeter { charged += it })
        val rows = listOf(ExactRationalInequality(intArrayOf(0), listOf(BigFraction.MINUS_ONE), BigFraction.ZERO))

        val point = completeMixedRealComponents(10_001, rows, SourceLpBudget(), stop)

        assertNull(point)
        assertTrue(charged >= 100L)
    }
}
