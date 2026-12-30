package com.eignex.klause.portfolio

import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.SlicePreparation
import com.eignex.klause.engine.SliceWorkAccounting
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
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

    @Test
    fun `completing preparation inside a minimize slice should settle as search rather than preparation`() {
        for (finishesInSlice in listOf(false, true)) {
            val clock = TestTimeSource()
            val events = mutableListOf<PortfolioEvent>()
            val handle = object : SlicedSearch() {
                override val preparationPending: Boolean get() = !finishesInSlice || sliceCount == 0
                override var work: Long = 0L
                    private set

                override fun advance(slice: Slice): MinimizeResult? {
                    clock += 200.milliseconds
                    work += 100L
                    return null
                }
            }

            val result = Portfolio.thompson(
                listOf(trackingWorker("bt", 0, handle)),
                onProgress = events::add,
            ).also { it.runTimeSource = clock }.use {
                it.minimize(ExecutionControl { handle.sliceCount >= 1 })
            }

            val settled = events.filterIsInstance<PortfolioEvent.Progressed>().single()
            assertEquals(!finishesInSlice, settled.progress.preparing, "finishesInSlice=$finishesInSlice")
            val prepNanos = result.stats.portfolio.arms.single().phases.sumOf { it.preparationNanos }
            if (finishesInSlice) assertEquals(0L, prepNanos) else assertTrue(prepNanos > 0L)
        }
    }

    @Test
    fun `completing preparation inside a solve slice should settle as search rather than preparation`() {
        for (finishesInSlice in listOf(false, true)) {
            val clock = TestTimeSource()
            val events = mutableListOf<PortfolioEvent>()
            var slices = 0
            val handle = object : ResumableSolve {
                override val isDone: Boolean get() = false
                override val stats: SolveStats get() = SolveStats.EMPTY
                override val preparationPending: Boolean get() = !finishesInSlice || slices == 0
                override var work: Long = 0L
                    private set

                override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                    slices++
                    clock += 200.milliseconds
                    work += 100L
                    return null
                }
            }
            val worker = PortfolioWorker.ofSolve("bt", 0, resumable = { handle }) { _, _ ->
                error("the retained handle must resume")
            }

            val result = Portfolio.thompson(listOf(worker), onProgress = events::add)
                .also { it.runTimeSource = clock }
                .use { it.solve(ExecutionControl { slices >= 1 }) }

            val settled = events.filterIsInstance<PortfolioEvent.Progressed>().single()
            assertEquals(!finishesInSlice, settled.progress.preparing, "finishesInSlice=$finishesInSlice")
            val prepNanos = result.stats.portfolio.arms.single().phases.sumOf { it.preparationNanos }
            if (finishesInSlice) assertEquals(0L, prepNanos) else assertTrue(prepNanos > 0L)
        }
    }

    @Test
    fun `an observable arm completing preparation in its probe slice should pace peers like a prepared arm`() {
        fun runSchedule(prepInFirstSlice: Boolean): List<Pair<Int, Long>> {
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
            val workers = listOf(
                PortfolioWorker.ofMinimize("fast", 0, countsInstructions = true, resumable = { fast }) { _, _, _, _ ->
                    error("the retained handle must resume")
                },
                PortfolioWorker.ofMinimize("slow", 1, countsInstructions = true, resumable = { slow }) { _, _, _, _ ->
                    error("the retained handle must resume")
                },
            )

            Portfolio(
                workers,
                fixedBandit(2, arm = 1),
                baseSliceMillis = 1_000L,
                maxSliceMillis = 10_000L,
                probeSliceMillis = 100L,
                baseSliceWork = 1_000L,
                maxSliceWork = 10_000L,
                sliceGrowth = 2.0,
                lsInstructionsPerWork = 1.0,
                reseedStaleThreshold = 0,
            ).also { it.runTimeSource = clock }.use {
                it.minimize(ExecutionControl { offered.size >= 4 })
            }
            return offered
        }

        val prepared = runSchedule(prepInFirstSlice = false)
        val completedInSlice = runSchedule(prepInFirstSlice = true)

        assertEquals(prepared, completedInSlice)
        assertTrue(completedInSlice.last().second < 1_000L)
    }

    @Test
    fun `an observable arm completing preparation in its probe slice should settle family reward`() {
        fun runSchedule(prepInFirstSlice: Boolean): List<Int> {
            val sequence = ArrayList<Int>()
            val bt = ScriptedSearch({ it == 0 }, start = 1_000.0) { sequence += 0 }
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
                trackingWorker("bt", 0, bt).also { it.restartingSearch = true },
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
            }.use { it.minimize(ExecutionControl { sequence.size >= 16 }) }
            return sequence
        }

        assertEquals(runSchedule(prepInFirstSlice = false), runSchedule(prepInFirstSlice = true))
    }

    @Test
    fun `preparation finishing at slice expiry without searching should keep preparation attribution`() {
        val clock = TestTimeSource()
        val events = mutableListOf<PortfolioEvent>()
        val sample = Sample(BooleanArray(0), LongArray(0))
        val coldVisits = IntArray(1)
        val handle = object : SlicedSearch(), SlicePreparation {
            override val preparationPending: Boolean get() = sliceCount == 0
            override var slicePreparationOnly: Boolean = false
                private set
            override var work: Long = 0L
                private set

            override fun advance(slice: Slice): MinimizeResult? {
                slicePreparationOnly = sliceCount == 1
                clock += 300.milliseconds
                work += 5_000L
                return if (sliceCount == 3) MinimizeResult.Optimal(sample, 1.0) else null
            }
        }
        val workers = listOf(
            trackingWorker("seat0", 0, handle),
            trackingWorker("cold1", 1, TrackingResumableSearch(null, onRun = { coldVisits[0]++ })),
        )

        val result = Portfolio.thompson(
            workers,
            baseSliceMillis = 2_000L,
            probeSliceMillis = 300L,
            baseSliceWork = 5_000L,
            maxSliceWork = 150_000L,
            onProgress = events::add,
        ).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl.Never)
        }

        assertEquals(1.0, assertIs<MinimizeResult.Optimal>(result).objectiveValue)
        assertEquals(0, coldVisits[0])
        val progressed = events.filterIsInstance<PortfolioEvent.Progressed>()
        assertEquals(listOf(true, false, false), progressed.map { it.progress.preparing })
        assertEquals(
            300_000_000L,
            result.stats.portfolio.arms.first().phases.sumOf { it.preparationNanos },
        )
    }
}
