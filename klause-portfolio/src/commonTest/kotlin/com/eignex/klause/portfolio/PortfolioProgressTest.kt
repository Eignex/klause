package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.SliceWorkAccounting
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.LocalSearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioProgressTest {
    private val emptySample = Sample(BooleanArray(0), LongArray(0))

    @Test
    fun `worker exit should report native terminal outcomes`() {
        for (native in listOf(
            MinimizeResult.Unknown(TerminationReason.SearchExhausted),
            MinimizeResult.BestFound(emptySample, 1.0, TerminationReason.SearchExhausted),
        )) {
            val events = mutableListOf<PortfolioEvent>()
            val search = TrackingResumableSearch(native)
            val worker = trackingWorker("proof", 0, search).also { it.controlsObjectiveCutoff = true }
            val result = Portfolio.thompson(listOf(worker), onProgress = events::add).use { it.minimize() }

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
    fun `worker exit should report failure outcomes`() {
        val failEvents = mutableListOf<PortfolioEvent>()
        val failing = TrackingResumableSearch(null, onRun = { error("worker failed") })
        Portfolio.thompson(listOf(trackingWorker("failing", 0, failing)), onProgress = failEvents::add)
            .use { it.minimize() }
        val failExit = failEvents.filterIsInstance<PortfolioEvent.WorkerExit>().single()
        assertEquals("failure", failExit.cause)
        assertEquals("failed", failExit.outcome)
        assertNull(failExit.reason)
        assertEquals(1, failing.closes)
    }

    @Test
    fun `worker exit should report initialization cancellation outcomes`() {
        val initEvents = mutableListOf<PortfolioEvent>()
        val initWorker = PortfolioWorker.ofMinimize("opening", 0, resumable = {
            throw SearchInitializationCancelled(SolveStats.EMPTY, 17L)
        }) { _, _, _, _ -> error("opening must not fall back") }
        Portfolio.thompson(listOf(initWorker), onProgress = initEvents::add).use { it.minimize() }
        val initExit = initEvents.filterIsInstance<PortfolioEvent.WorkerExit>().single()
        assertEquals("initialization-cancelled", initExit.cause)
        assertEquals("initialization-cancelled", initExit.outcome)
        assertNull(initExit.reason)
        assertNull(initExit.cutoffBits)
    }

    @Test
    fun `worker exit should bind cutoff bits to the incumbent version actually read`() {
        val events = mutableListOf<PortfolioEvent>()
        val reads = mutableListOf<Double>()
        val reader = PortfolioWorker.ofMinimize("reader", 0, resumable = { bound ->
            ScriptedSearch({ true }, perSlice = 2) { reads += bound() }
        }) { _, _, _, _ -> error("retained search required") }
        Portfolio.thompson(
            listOf(reader), baseSliceWork = 1, maxSliceWork = 1, sliceGrowth = 1.0,
            reseedStaleThreshold = 0, diagnostics = PortfolioDiagnostics(6), onProgress = events::add,
        ).use { it.minimize() }

        assertEquals(listOf(Double.POSITIVE_INFINITY, 998.0), reads)
        val exit = events.filterIsInstance<PortfolioEvent.WorkerExit>().single()
        assertEquals("invocation-close", exit.cause)
        assertEquals("paused", exit.outcome)
        assertEquals(998.0.toRawBits(), exit.cutoffBits)
        assertEquals(2L, exit.incumbentVersion)
        assertEquals(
            4L,
            events.filterIsInstance<PortfolioEvent.Lifecycle>()
                .last { it.kind == PortfolioLifecycleKind.INCUMBENT_AVAILABLE }.version,
        )
    }

    @Test
    fun `worker exit should distinguish empty bound reads from unread workers`() {
        val emptyEvents = mutableListOf<PortfolioEvent>()
        val emptyReader = PortfolioWorker.ofMinimize("reader", 0, resumable = { bound ->
            TrackingResumableSearch(null, onRun = { bound() })
        }) { _, _, _, _ -> error("retained search required") }
        val unread = trackingWorker("unread", 1, TrackingResumableSearch(null))
        Portfolio.thompson(
            listOf(emptyReader, unread), baseSliceWork = 1, maxSliceWork = 1,
            diagnostics = PortfolioDiagnostics(2), onProgress = emptyEvents::add,
        ).use { it.minimize() }
        val exits = emptyEvents.filterIsInstance<PortfolioEvent.WorkerExit>().sortedBy { it.arm }
        assertEquals(listOf(Double.POSITIVE_INFINITY.toRawBits(), null), exits.map { it.cutoffBits })
        assertEquals(listOf(0L, null), exits.map { it.incumbentVersion })
    }

    @Test
    fun `a failed worker exit progress observer should release every retained handle`() {
        val exitSearches = listOf(TrackingResumableSearch(null), TrackingResumableSearch(null))
        assertFailsWith<IllegalStateException> {
            Portfolio.thompson(
                exitSearches.mapIndexed { i, s -> trackingWorker("w$i", i, s) },
                baseSliceWork = 1, maxSliceWork = 1, diagnostics = PortfolioDiagnostics(3),
                onProgress = { if (it is PortfolioEvent.WorkerExit) error("sink failed") },
            ).use { it.minimize() }
        }
        assertEquals(listOf(1, 1), exitSearches.map { it.closes })
    }

    @Test
    fun `a failed continuation progress observer should release the retained handle`() {
        val contSearch = TrackingResumableSearch(
            null, MinimizeResult.BestFound(emptySample, 1.0, TerminationReason.BudgetExhausted),
        )
        assertFailsWith<IllegalStateException> {
            Portfolio.thompson(
                listOf(trackingWorker("producer", 0, contSearch)),
                baseSliceWork = 1, maxSliceWork = 1, sliceGrowth = 1.0, diagnostics = PortfolioDiagnostics(10),
                onProgress = { if (it is PortfolioEvent.Continuation) error("sink failed") },
            ).use { it.minimize() }
        }
        assertEquals(1, contSearch.closes)
    }

    @Test
    fun `first improvement continuation should report a retained debt repayment only once`() {
        val events = mutableListOf<PortfolioEvent>()
        val base = ScriptedSearch({ it == 0 }) {}
        var slices = 0
        val search = object : ResumableSearch by base, SliceWorkAccounting {
            override var repaidWork: Long = 0L
            override fun runSlice(
                global: ExecutionControl,
                sliceMillis: Long,
                sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult? {
                repaidWork = if (slices++ == 1) sliceNodes else 0L
                return if (repaidWork > 0L) null else base.runSlice(global, sliceMillis, sliceNodes, onIncumbent)
            }
        }
        val result = Portfolio.thompson(
            listOf(trackingWorker("producer", 0, search)), baseSliceWork = 1, maxSliceWork = 1,
            sliceGrowth = 1.0,
            reseedStaleThreshold = 0,
            diagnostics = PortfolioDiagnostics(5),
            onProgress = events::add,
        ).use { it.minimize() }

        val observed = events.filterIsInstance<PortfolioEvent.Continuation>().single()
        assertEquals("producer", observed.worker)
        assertTrue(observed.retained && observed.done == false && observed.work == 0L && observed.repaidWork == 1L)
        assertEquals("paused", observed.outcome)
        assertTrue(result.stats.portfolio.arms.single().work > 1L)
    }

    @Test
    fun `a deferred worker should first query after incumbent availability`() {
        val events = mutableListOf<PortfolioEvent>()
        val workers = listOf(
            trackingWorker("finder", 0, ScriptedSearch({ it == 0 }) {}),
            trackingWorker("deferred", 1, ScriptedSearch({ false }) {}).also { it.startAfterIncumbent = true },
        )
        Portfolio.thompson(
            workers,
            baseSliceWork = 1,
            sliceGrowth = 1.0,
            diagnostics = PortfolioDiagnostics(10),
            onProgress = events::add,
        ).use { it.minimize() }

        val life = events.filterIsInstance<PortfolioEvent.Lifecycle>().filter { it.arm == 1 }
        val available = life.indexOfFirst { it.kind == PortfolioLifecycleKind.INCUMBENT_AVAILABLE }
        val queried = life.indexOfFirst { it.kind == PortfolioLifecycleKind.FIRST_QUERY }
        assertTrue(available >= 0 && queried > available)
        assertEquals(PortfolioLifecycleKind.RETIRED, life.last().kind)
    }

    @Test
    fun `an observable arm completing preparation in its probe slice should match prepared pacing`() {
        fun paceSchedule(prepInFirstSlice: Boolean): List<Pair<Int, Long>> {
            val clock = TestTimeSource()
            val offered = ArrayList<Pair<Int, Long>>()
            val fast = object : SlicedSearch() {
                override val preparationPending: Boolean get() = prepInFirstSlice && sliceCount == 0
                override var work: Long = 0L
                    private set
                override val stats: SolveStats
                    get() = SolveStats(ls = LocalSearchStats(moves = SumResult(work.toDouble())))
                override fun advance(slice: Slice): MinimizeResult? {
                    offered += 0 to slice.millis
                    clock += 10.milliseconds
                    work += 1_000L
                    return null
                }
            }
            val slow = object : SlicedSearch() {
                override var work: Long = 0L
                    private set
                override val stats: SolveStats
                    get() = SolveStats(
                        ls = LocalSearchStats(
                            moves = SumResult(work.toDouble()),
                            incumbentViolation = 100.0 / (1 shl sliceCount),
                        ),
                    )
                override fun advance(slice: Slice): MinimizeResult? {
                    offered += 1 to slice.millis
                    clock += 1_000.milliseconds
                    work += 30L
                    return null
                }
            }
            Portfolio(
                listOf(lsWorker("fast", 0, fast), lsWorker("slow", 1, slow)), fixedBandit(2, 1),
                baseSliceMillis = 1_000L, maxSliceMillis = 10_000L, probeSliceMillis = 100L,
                baseSliceWork = 1_000L, maxSliceWork = 10_000L, sliceGrowth = 2.0,
                lsInstructionsPerWork = 1.0, reseedStaleThreshold = 0,
            ).also { it.runTimeSource = clock }.use { it.minimize(ExecutionControl { offered.size >= 4 }) }
            return offered
        }
        val prepared = paceSchedule(false)
        val inSlice = paceSchedule(true)
        assertEquals(prepared, inSlice)
        assertTrue(inSlice.last().second < 1_000L)
    }

    @Test
    fun `an observable arm completing preparation in its probe slice should match prepared reward order`() {
        fun rewardSchedule(prepInFirstSlice: Boolean): List<Int> {
            val sequence = ArrayList<Int>()
            val ls = object : SlicedSearch() {
                override val preparationPending: Boolean get() = prepInFirstSlice && sliceCount == 0
                override var work: Long = 0L
                    private set
                override fun advance(slice: Slice): MinimizeResult? {
                    sequence += 1
                    work += 10L
                    if (sliceCount == 1) slice.publish(500.0)
                    return null
                }
            }
            val workers = listOf(
                trackingWorker("bt", 0, ScriptedSearch({ it == 0 }, 1_000.0) { sequence += 0 })
                    .also { it.restartingSearch = true },
                trackingWorker("ls", 1, ls).also { it.family = ArmFamily.LocalSearch },
            )
            Portfolio.thompson(
                workers,
                seed = 0L,
                baseSliceWork = 10L,
                maxSliceWork = 10L,
                sliceGrowth = 1.0,
                reseedStaleThreshold = 0,
            ).apply {
                reproducible = true
                runTimeSource = TestTimeSource()
            }
                .use { it.minimize(ExecutionControl { sequence.size >= 16 }) }
            return sequence
        }
        assertEquals(rewardSchedule(false), rewardSchedule(true))
    }
}
