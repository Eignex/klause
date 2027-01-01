package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.meta.alns.NeighborhoodAlns
import com.eignex.klause.meta.alns.alnsNativeInstructions
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.earlierDeadline
import kotlin.coroutines.cancellation.CancellationException

internal class QuadraticWorkerRuntime(
    private val native: QuadraticNativeScope,
    private val sense: ObjectiveSense,
    private val snapshot: () -> SolveStats,
    private val partial: () -> QuadraticOptimizationResult,
    private val cleanup: () -> Unit,
) : AutoCloseable {
    var terminal: QuadraticOptimizationResult? = null
    var interrupted = false
        private set
    private var closed = false
    private var publication: ((QuadraticIncumbent) -> Unit)? = null
    private var preparationInstructions = 0L
    private var global: ExecutionControl = ExecutionControl.Never

    // The stop of a search kept open across slices: that of `owner`, and at each poll the running slice's global stop.
    fun lifetime(owner: ExecutionControl): ExecutionControl = object : ExecutionControl(owner) {
        override fun isCancelled(): Boolean = owner() || global()
        override fun deadline() = earlierDeadline(owner.deadline(), global.deadline())
        override val workScheduled: Boolean get() = owner.workScheduled || global.workScheduled
    }

    fun publish(incumbent: QuadraticIncumbent) {
        publication?.invoke(incumbent)
    }

    fun execute(body: () -> QuadraticOptimizationResult): QuadraticOptimizationResult = try {
        guarded(body, partial)
    } finally {
        close()
    }

    private fun <T> guarded(body: () -> T, stopped: () -> T): T = try {
        body()
    } catch (_: PolynomialInterrupted) {
        stopped()
    } catch (stop: PolynomialResourceLimit) {
        native.decline(stop.resource)
        stopped()
    } catch (_: CancellationException) {
        interrupted = true
        stopped()
    }

    private fun run(onIncumbent: (MinimizeResult.WithSample) -> Unit, advance: () -> Unit): MinimizeResult? {
        terminal?.let { return scalar(it) }
        check(!closed) { "quadratic worker is closed" }
        publication = { onIncumbent(quadraticScalar(it, sense, snapshot())) }
        try {
            terminal = guarded({
                advance()
                terminal
            }, partial)
        } finally {
            publication = null
        }
        return terminal?.let(::scalar)
    }

    private fun scalar(result: QuadraticOptimizationResult): MinimizeResult =
        (result as? QuadraticOptimizationResult.WithIncumbent)?.let {
            quadraticScalar(it.incumbent, sense, snapshot())
        } ?: MinimizeResult.Unknown(TerminationReason.BudgetExhausted, snapshot())

    fun completeHandle(countedWork: () -> Long, advance: (ExecutionControl, Long, Long) ->
    Unit): QuadraticPortfolioSearch =
        object : QuadraticPortfolioSearch, ReseedGuard {
            override val canReseed: Boolean get() = false
            override val completion: QuadraticOptimizationResult? get() = terminal
            override val isDone: Boolean get() = terminal != null
            override val stats: SolveStats get() = snapshot()
            override val work: Long get() = countedWork()
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit): MinimizeResult? = run(onIncumbent) {
                advance(global, sliceMillis, sliceNodes)
            }
            override fun close() = this@QuadraticWorkerRuntime.close()
        }

    fun neighborhoodHandle(
        cancellation: ExecutionControl,
        retained: () -> NeighborhoodAlns?,
        prepare: () -> NeighborhoodAlns,
    ): QuadraticPortfolioSearch = repairHandle(
        cancellation, { retained()?.work }, { retained() ?: metered(prepare) },
    ) { neighborhood, allowance, stop ->
        neighborhood.advance(stop or allowance.deadline(), allowance.units)
    }

    fun localSearchHandle(
        cancellation: ExecutionControl,
        retained: () -> InstructionSlicedSearch?,
        prepare: () -> InstructionSlicedSearch,
    ): QuadraticPortfolioSearch = repairHandle(
        cancellation, { retained()?.chargedInstructions }, { retained() ?: metered(prepare) },
    ) { search, allowance, stop ->
        val sliced = SliceAllowance(
            stop, allowance.millis, allowance.nodes, allowance.instructions, allowance.instructionsPerWork,
            allowance.pause,
        )
        search.runSlice(sliced) { } != null || search.isDone
    }

    // Opens a search and charges the native work of opening it as instructions.
    private fun <C> metered(open: () -> C): C {
        val before = native.work
        try {
            return open()
        } finally {
            preparationInstructions += minOf(
                alnsNativeInstructions((native.work - before).coerceAtLeast(0)),
                Long.MAX_VALUE - preparationInstructions,
            )
        }
    }

    // A handle over a witness-only search, which `open` opens on the first slice. `advance` runs one slice and
    // answers whether the search has ended.
    private fun <C> repairHandle(
        cancellation: ExecutionControl,
        spent: () -> Long?,
        open: () -> C,
        advance: (C, SliceAllowance, ExecutionControl) -> Boolean,
    ): QuadraticPortfolioSearch = object : QuadraticPortfolioSearch, InstructionSlicedSearch, ReseedGuard {
        override val canReseed: Boolean get() = false
        override val completion: QuadraticOptimizationResult? get() = terminal
        override val isDone: Boolean get() = terminal != null
        override val stats: SolveStats get() = snapshot()
        override val work: Long get() = preparationInstructions +
            minOf(spent() ?: 0L, Long.MAX_VALUE - preparationInstructions)
        override val chargedInstructions: Long get() = work
        override fun runSlice(
            allowance: SliceAllowance,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = run(onIncumbent) {
            global = allowance.global
            val search = open()
            val stop = native.polynomial or cancellation or allowance.global
            if (advance(search, allowance, stop) || stop()) terminal = partial()
        }
        override fun close() = this@QuadraticWorkerRuntime.close()
    }

    override fun close() {
        if (closed) return
        closed = true
        cleanup()
    }
}
