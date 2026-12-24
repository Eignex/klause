package com.eignex.klause.solver.pipeline

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.pipeline.finite.BoundedCompanionSearch
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class BoundedCompanionSearchTest {
    @Test
    fun `bounded companion search should retire on charged work regardless of elapsed wall time`() {
        val clock = TestTimeSource()
        var sliceMillisSeen = -1L
        var spent = 0L
        val inner = object : ResumableSearch {
            override val isDone: Boolean get() = false
            override val stats: SolveStats get() = SolveStats.EMPTY
            override val work: Long get() = spent
            override fun runSlice(
                global: ExecutionControl,
                sliceMillis: Long,
                sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult? {
                sliceMillisSeen = sliceMillis
                clock += 30.seconds
                spent += sliceNodes
                return null
            }
        }
        val companion = BoundedCompanionSearch(
            search = inner,
            prefix = "testCompanion",
            activeLimit = 100.milliseconds,
            sliceLimit = 50.milliseconds,
            clock = clock,
            activeWorkLimit = 100L,
        )

        assertNull(companion.runSlice(ExecutionControl.workScheduled(), 25L, 60L) {})
        assertEquals(Long.MAX_VALUE, sliceMillisSeen)
        assertNull(companion.runSlice(ExecutionControl.workScheduled(), 25L, 60L) {})
        assertEquals(100L, spent)
        val retired = companion.runSlice(ExecutionControl.workScheduled(), 25L, 60L) {}
        assertEquals(TerminationReason.BudgetExhausted, (retired as? MinimizeResult.Unknown)?.reason)
        assertEquals(1L, companion.stats.smt.completeSearchStages?.get("testCompanionRetired"))
    }
}
