package com.eignex.klause.engine

import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.NumberedBooleanScope
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class NumberedSearchTest {
    private val scope = NumberedBooleanScope(
        checkNotNull(BooleanSourceLayout.Builder(2).apply { include(1) }.build()),
        Assumptions.None,
    )

    @Test
    fun `renumbered resumable search should preserve gap bounds from its delegate`() {
        val delegate = object : ResumableSearch, GapBoundedSearch {
            override val isDone: Boolean = false
            override val stats: SolveStats = SolveStats.EMPTY
            override val appliedOptimalityGap: Boolean = true
            override val gapFloor: Double = 42.0
            override val exhaustionBound: Double = 40.0

            override fun runSlice(
                global: ExecutionControl,
                sliceMillis: Long,
                sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult? = null
        }

        val wrapped = assertIs<GapBoundedSearch>(delegate.inSourceOrder(scope))

        assertTrue(wrapped.appliedOptimalityGap)
        assertEquals(42.0, wrapped.gapFloor)
        assertEquals(40.0, wrapped.exhaustionBound)
    }

    @Test
    fun `renumbered resumable search without gap bounds should report neutral gap defaults`() {
        val delegate = object : ResumableSearch {
            override val isDone: Boolean = false
            override val stats: SolveStats = SolveStats.EMPTY

            override fun runSlice(
                global: ExecutionControl,
                sliceMillis: Long,
                sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult? = null
        }

        val wrapped = assertIs<GapBoundedSearch>(delegate.inSourceOrder(scope))

        assertFalse(wrapped.appliedOptimalityGap)
        assertEquals(Double.POSITIVE_INFINITY, wrapped.gapFloor)
        assertTrue(wrapped.exhaustionBound.isNaN())
    }
}
