package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.SliceWorkAccounting
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PortfolioProgressTest {
    @Test
    fun `worker exit should retain the native return before proof reinterpretation`() {
        val sample = Sample(BooleanArray(0), LongArray(0))
        for (native in listOf(MinimizeResult.Unknown(TerminationReason.SearchExhausted),
            MinimizeResult.BestFound(sample, 1.0, TerminationReason.SearchExhausted))) {
            val events = mutableListOf<PortfolioEvent>()
            val search = TrackingResumableSearch(native)
            val worker = trackingWorker("proof", 0, search).also { it.controlsObjectiveCutoff = true }

            val result = Portfolio.thompson(listOf(worker),
                onProgress = events::add).use { it.minimize(ExecutionControl.Never) }

            if (native is MinimizeResult.Unknown) assertIs<MinimizeResult.Infeasible>(result)
            else assertIs<MinimizeResult.Optimal>(result)
            val exit = events.filterIsInstance<PortfolioEvent.WorkerExit>().single()
            assertEquals("terminal", exit.cause)
            assertEquals(if (native is MinimizeResult.Unknown) "unknown" else "best-found", exit.outcome)
            assertEquals(TerminationReason.SearchExhausted, exit.reason)
            assertNull(exit.cutoffBits)
            assertNull(exit.incumbentVersion)
            assertEquals(1, search.closes)
        }
    }

    @Test
    fun `worker exit should bind cutoff bits to the version actually read`() {
        val events = mutableListOf<PortfolioEvent>()
        val reads = mutableListOf<Double>()
        val worker = PortfolioWorker.ofMinimize("reader", 0, resumable = { bound ->
            ScriptedSearch({ true }, perSlice = 2) { reads += bound() }
        }) { _, _, _, _ -> error("retained search required") }

        Portfolio.thompson(listOf(worker), baseSliceWork = 1, maxSliceWork = 1,
            sliceGrowth = 1.0, reseedStaleThreshold = 0,
            diagnostics = PortfolioDiagnostics(6), onProgress = events::add).use {
            it.minimize(ExecutionControl.Never)
        }

        assertEquals(listOf(Double.POSITIVE_INFINITY, 998.0), reads)
        val exit = events.filterIsInstance<PortfolioEvent.WorkerExit>().single()
        assertEquals("invocation-close", exit.cause)
        assertEquals("paused", exit.outcome)
        assertNull(exit.reason)
        assertEquals(998.0.toRawBits(), exit.cutoffBits)
        assertEquals(2L, exit.incumbentVersion)
        assertEquals(4L, events.filterIsInstance<PortfolioEvent.Lifecycle>()
            .last { it.kind == PortfolioLifecycleKind.INCUMBENT_AVAILABLE }.version)
    }

    @Test
    fun `an empty pool cutoff read should differ from no cutoff read`() {
        val events = mutableListOf<PortfolioEvent>()
        val reader = PortfolioWorker.ofMinimize("reader", 0, resumable = { bound ->
            TrackingResumableSearch(null, onRun = { bound() })
        }) { _, _, _, _ -> error("retained search required") }
        val unread = trackingWorker("unread", 1, TrackingResumableSearch(null))

        Portfolio.thompson(listOf(reader, unread), baseSliceWork = 1, maxSliceWork = 1,
            diagnostics = PortfolioDiagnostics(2),
            onProgress = events::add).use { it.minimize(ExecutionControl.Never) }

        val exits = events.filterIsInstance<PortfolioEvent.WorkerExit>().sortedBy { it.arm }
        assertEquals(listOf("reader", "unread"), exits.map { it.worker })
        assertEquals(listOf(Double.POSITIVE_INFINITY.toRawBits(), null), exits.map { it.cutoffBits })
        assertEquals(listOf(0L, null), exits.map { it.incumbentVersion })
    }

    @Test
    fun `failed worker should report failure without a native termination reason`() {
        val events = mutableListOf<PortfolioEvent>()
        val search = TrackingResumableSearch(null, onRun = { error("worker failed") })

        Portfolio.thompson(listOf(trackingWorker("failing", 0, search)),
            onProgress = events::add).use { it.minimize(ExecutionControl.Never) }

        val exit = events.filterIsInstance<PortfolioEvent.WorkerExit>().single()
        assertEquals("failure", exit.cause)
        assertEquals("failed", exit.outcome)
        assertNull(exit.reason)
        assertEquals(1, search.closes)
    }

    @Test
    fun `interrupted opening should report initialization cancellation`() {
        val events = mutableListOf<PortfolioEvent>()
        val worker = PortfolioWorker.ofMinimize("opening", 0, resumable = {
            throw SearchInitializationCancelled(SolveStats.EMPTY, 17L)
        }) { _, _, _, _ -> error("opening must not fall back") }

        Portfolio.thompson(listOf(worker), onProgress = events::add).use {
            it.minimize(ExecutionControl.Never)
        }

        val exit = events.filterIsInstance<PortfolioEvent.WorkerExit>().single()
        assertEquals("initialization-cancelled", exit.cause)
        assertEquals("initialization-cancelled", exit.outcome)
        assertNull(exit.reason)
        assertNull(exit.cutoffBits)
    }

    @Test
    fun `a failed exit observer should release every retained handle`() {
        val searches = listOf(TrackingResumableSearch(null), TrackingResumableSearch(null))
        val workers = searches.mapIndexed { i, search -> trackingWorker("worker-$i", i, search) }

        assertFailsWith<IllegalStateException> {
            Portfolio.thompson(workers, baseSliceWork = 1, maxSliceWork = 1,
                diagnostics = PortfolioDiagnostics(3), onProgress = {
                    if (it is PortfolioEvent.WorkerExit) error("sink failed")
                }).use { it.minimize(ExecutionControl.Never) }
        }

        assertEquals(listOf(1, 1), searches.map { it.closes })
    }

    @Test
    fun `first improvement continuation should report a retained debt repayment only once`() {
        val events = mutableListOf<PortfolioEvent>()
        val base = ScriptedSearch({ it == 0 }) { }
        var slices = 0
        val search = object : ResumableSearch by base, SliceWorkAccounting {
            override var repaidWork: Long = 0L
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit): MinimizeResult? {
                repaidWork = if (slices++ == 1) sliceNodes else 0L
                return if (repaidWork > 0L) null else
                    base.runSlice(global, sliceMillis, sliceNodes, onIncumbent)
            }
        }

        val result = Portfolio.thompson(listOf(trackingWorker("producer", 0, search)),
            baseSliceWork = 1, maxSliceWork = 1, sliceGrowth = 1.0, reseedStaleThreshold = 0,
            diagnostics = PortfolioDiagnostics(5), onProgress = events::add).use {
            it.minimize(ExecutionControl.Never)
        }

        val observed = events.filterIsInstance<PortfolioEvent.Continuation>().single()
        assertEquals("producer", observed.worker)
        assertTrue(observed.retained)
        assertEquals(0L, observed.work)
        assertEquals(1L, observed.offeredWork)
        assertEquals(1L, observed.repaidWork)
        assertEquals(false, observed.done)
        assertEquals("paused", observed.outcome)
        assertTrue(result.stats.portfolio.arms.single().work > 1L)
    }

    @Test
    fun `a failed continuation observer should release its retained handle`() {
        val search = TrackingResumableSearch(null,
            MinimizeResult.BestFound(Sample(BooleanArray(0), LongArray(0)), 1.0, TerminationReason.BudgetExhausted))

        assertFailsWith<IllegalStateException> {
            Portfolio.thompson(listOf(trackingWorker("producer", 0, search)),
                baseSliceWork = 1, maxSliceWork = 1, sliceGrowth = 1.0,
                diagnostics = PortfolioDiagnostics(10), onProgress = {
                    if (it is PortfolioEvent.Continuation) error("sink failed")
                }).use { it.minimize(ExecutionControl.Never) }
        }

        assertEquals(1, search.closes)
    }

    @Test
    fun `a deferred worker should first query after incumbent availability`() {
        val events = mutableListOf<PortfolioEvent>()
        val workers = listOf(
            trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) { }),
            trackingWorker("deferred", 1, ScriptedSearch({ false }) { }).also { it.startAfterIncumbent = true },
        )
        Portfolio.thompson(workers, baseSliceWork = 1, sliceGrowth = 1.0,
            diagnostics = PortfolioDiagnostics(10), onProgress = events::add).use {
            it.minimize(ExecutionControl.Never)
        }

        val life = events.filterIsInstance<PortfolioEvent.Lifecycle>().filter { it.arm == 1 }
        val available = life.indexOfFirst { it.kind == PortfolioLifecycleKind.INCUMBENT_AVAILABLE }
        val queried = life.indexOfFirst { it.kind == PortfolioLifecycleKind.FIRST_QUERY }
        assertTrue(available >= 0 && queried > available)
        assertTrue(life.last().kind == PortfolioLifecycleKind.RETIRED)
    }
}
