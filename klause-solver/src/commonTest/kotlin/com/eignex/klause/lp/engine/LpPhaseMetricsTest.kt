package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class LpPhaseMetricsTest {
    private val numerical = LpSolveContext.finite(numerical = true)

    @Test
    fun `a source coefficient outside exact binary64 range should import authority before accepting`() {
        val model = singleRowLp(longArrayOf(9_007_199_254_740_993L), Relation.GE, 9_007_199_254_740_993L) {
            addVar(0L, 2L, cost = 1L)
        }

        val result = solveAndCertify(model, context = numerical, floatAccept = { candidate ->
            assertNotNull(candidate.exactState)
            true
        })

        assertNotNull(assertNotNull(result.float).exactState)
    }

    @Test
    fun `cancellation during source acceptance should withhold the optimum`() {
        val model = LpBuilder().apply { addRealVar(0.0, 2.0, cost = 1.0) }.build(Sense.MINIMIZE)
        var cancelled = false

        val result = solveAndCertify(
            model,
            cancellation = ExecutionControl { cancelled },
            context = numerical,
            floatAccept = {
                cancelled = true
                true
            },
        )

        assertTrue(cancelled)
        assertEquals(LpVerdict.INDETERMINATE, result.verdict)
    }
}
