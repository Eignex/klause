package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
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
}
