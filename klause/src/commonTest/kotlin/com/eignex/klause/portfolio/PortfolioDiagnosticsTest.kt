package com.eignex.klause.portfolio

import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.SliceWorkAccounting
import com.eignex.klause.solver.SliceWorkParts
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioDiagnosticsTest {
    @Test
    fun `first LP slice reports work through the owning session`() {
        var countedWork = 0L
        val source = TrackingResumableSearch(null, onRun = { countedWork = 2L })
        val handle = object : ResumableSearch by source, SliceWorkAccounting {
            override val work: Long get() = countedWork
            override val repaidWork: Long get() = 0L
            override fun workParts() = SliceWorkParts(countedWork, 0L, 0L, 0L, null)
        }
        val trace = mutableListOf<PortfolioEvent>()

        Portfolio.thompson(listOf(trackingWorker("bt/lp-default", 0, handle)), baseSliceWork = 2,
            diagnostics = PortfolioDiagnostics(2, onEvent = trace::add)).use {
            it.minimize(ExecutionControl.Never)
        }

        assertEquals(2L, trace.filterIsInstance<PortfolioEvent.FirstLpSlice>().single().work)
    }

    @Test
    fun `charged coverage should ignore different arm durations`() {
        val traces = listOf(1L, 10_000L).map { duration ->
            val clock = TestTimeSource()
            val trace = mutableListOf<PortfolioEvent>()
            val workers = List(3) { arm ->
                val handle = ScriptedSearch(offers = { arm == 0 }, onSlice = {
                    clock += (if (arm == 0) duration else 1L).milliseconds
                })
                trackingWorker("worker$arm", arm, handle).also {
                    if (arm == 0) it.family = ArmFamily.LocalSearch
                }
            }
            Portfolio.thompson(workers, baseSliceWork = 2, maxSliceWork = 8,
                minShares = doubleArrayOf(0.1, 0.0, 0.0),
                diagnostics = PortfolioDiagnostics(80, 17, trace::add)).use {
                it.runTimeSource = clock
                it.minimize(ExecutionControl.Never)
            }
            trace
        }

        assertEquals(traces[0], traces[1])
        assertTrue(traces[0].filterIsInstance<PortfolioEvent.Selected>().size > 6)
        assertEquals("work-limit", assertIs<PortfolioEvent.Finished>(traces[0].last()).reason)
    }

    @Test
    fun `emergency cancellation should stop without exposing a scheduling deadline`() {
        val trace = mutableListOf<PortfolioEvent>()
        var stopped = false
        val handle = TrackingResumableSearch(null, onRun = { stopped = true })
        val search = object : ResumableSearch by handle {
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit): MinimizeResult? {
                assertNull(global.deadline())
                assertEquals(Long.MAX_VALUE, sliceMillis)
                return handle.runSlice(global, sliceMillis, sliceNodes, onIncumbent)
            }
        }
        val worker = trackingWorker("worker", 0, search)
        val token = object : ExecutionControl() {
            override fun isCancelled(): Boolean = stopped
            override fun deadline() = kotlin.time.TimeSource.Monotonic.markNow() + 100.milliseconds
        }

        Portfolio.thompson(listOf(worker), baseSliceWork = 1,
            diagnostics = PortfolioDiagnostics(100, onEvent = trace::add)).use {
            it.minimize(token)
        }

        assertEquals(1, trace.filterIsInstance<PortfolioEvent.Selected>().size)
        assertEquals("external-stop", assertIs<PortfolioEvent.Finished>(trace.last()).reason)
        assertEquals(1, handle.closes)
    }

    @Test
    fun `diagnostics should reject parallel lanes`() {
        val workers = List(2) { trackingWorker("worker$it", it, TrackingResumableSearch(null)) }

        assertFailsWith<IllegalArgumentException> {
            Portfolio.thompson(workers, lanes = 2, diagnostics = PortfolioDiagnostics(100))
        }
        workers.forEach { it.close() }
    }
}
