package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioDiagnosticsTest {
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
        val clock = TestTimeSource()
        val token = object : ExecutionControl() {
            override fun isCancelled(): Boolean = stopped
            override fun deadline() = clock.markNow() + 100.milliseconds
        }

        Portfolio.thompson(listOf(worker), baseSliceWork = 1,
            diagnostics = PortfolioDiagnostics(100, onEvent = trace::add)).use {
            it.minimize(token)
        }

        assertEquals(1, trace.filterIsInstance<PortfolioEvent.Selected>().size)
        assertEquals("external-stop", assertIs<PortfolioEvent.Finished>(trace.last()).reason)
        assertEquals(1, handle.closes)
    }
}
