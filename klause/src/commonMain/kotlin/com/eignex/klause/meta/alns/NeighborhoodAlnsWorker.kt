package com.eignex.klause.meta.alns

import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl
import com.eignex.klause.util.includingStop
import kotlin.time.Duration.Companion.milliseconds

internal fun neighborhoodAlnsWorker(
    label: String,
    armId: Int,
    family: ArmFamily,
    objective: LinearObjective?,
    lifetime: ExecutionControl,
    timeout: ExecutionControl = ExecutionControl.Never,
    exhausted: () -> Boolean,
    declined: () -> Boolean = { false },
    open: () -> NeighborhoodAlns,
): PortfolioWorker {
    fun stop(global: ExecutionControl) = lifetime.includingStop(global) or ExecutionControl(exhausted)
    fun slice(global: ExecutionControl, millis: Long) = (stop(global) or
        if (millis == Long.MAX_VALUE) ExecutionControl.Never else ExecutionControl.after(millis.milliseconds)
        ).bindStopControl()
    fun reason(global: ExecutionControl) = when {
        timeout() -> TerminationReason.Timeout
        lifetime.includingStop(global)() -> TerminationReason.Cancelled
        declined() -> TerminationReason.RepresentationDeclined
        else -> TerminationReason.BudgetExhausted
    }
    if (objective == null) return PortfolioWorker.ofSolve(
        label,
        armId,
        countsInstructions = true,
        resumable = {
            object : InstructionSlicedSolve, ReseedGuard {
                override val canReseed: Boolean get() = false
                private val search = open()
                private var closed = false
                private var result: SolveResult? = null
                override val isDone: Boolean get() = result != null
                override val stats get() = search.stats
                override val work get() = search.work
                override val chargedInstructions get() = search.work
                override fun runSlice(allowance: SliceAllowance): SolveResult? {
                    result?.let { return it }
                    check(!closed)
                    val global = allowance.global
                    val done = search.advance(slice(global, allowance.millis), allowance.units)
                    if (done || stop(global)()) result = search.solveResult(reason(global))
                    return result
                }
                override fun close() {
                    if (closed) return
                    closed = true
                    search.close()
                }
            }
        },
        solve = { global, budget ->
            open().use { search ->
                search.advance(stop(global).bindStopControl(), budget ?: Long.MAX_VALUE)
                search.solveResult(reason(global))
            }
        },
    ).also { it.family = family }
    return PortfolioWorker.ofMinimize(
        label,
        armId,
        countsInstructions = true,
        resumable = {
            object : InstructionSlicedSearch, ReseedGuard {
                override val canReseed: Boolean get() = false
                private val search = open()
                private var closed = false
                private var result: MinimizeResult? = null
                override val isDone: Boolean get() = result != null
                override val stats get() = search.stats
                override val work get() = search.work
                override val chargedInstructions get() = search.work
                override fun runSlice(
                    allowance: SliceAllowance,
                    onIncumbent: (MinimizeResult.WithSample) -> Unit,
                ): MinimizeResult? {
                    result?.let { return it }
                    check(!closed)
                    val global = allowance.global
                    val done = search.advance(slice(global, allowance.millis), allowance.units) { sample, value ->
                        onIncumbent(
                            MinimizeResult.BestFound(
                                sample,
                                requireNotNull(value).toDouble(),
                                TerminationReason.BudgetExhausted,
                                search.stats,
                            ),
                        )
                    }
                    if (done || stop(global)()) result = search.minimizeResult(reason(global))
                    return result
                }
                override fun close() {
                    if (closed) return
                    closed = true
                    search.close()
                }
            }
        },
        improvements = { _, _, global, budget ->
            open().use { search ->
                search.advance(stop(global).bindStopControl(), budget ?: Long.MAX_VALUE)
                sequenceOf(search.minimizeResult(reason(global)))
            }
        },
    ).also { it.family = family }
}
