package com.eignex.klause.meta.alns

import com.eignex.klause.engine.InstructionSliced
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.bindStopControl
import com.eignex.klause.util.includingStop

// A pause/resume handle over a neighborhood search, which keeps the first result a slice reaches.
private abstract class NeighborhoodHandle<R : Any>(
    protected val search: NeighborhoodAlns,
) : InstructionSliced, ReseedGuard {
    private var result: R? = null
    override val canReseed: Boolean get() = false
    override val isDone: Boolean get() = result != null
    override val stats get() = search.stats
    override val work get() = search.work
    override val chargedInstructions get() = search.work

    protected fun advancing(advance: () -> Boolean, conclude: () -> R): R? {
        if (result == null && advance()) result = conclude()
        return result
    }

    override fun close() = search.close()
}

@Suppress("LongParameterList")
internal fun neighborhoodAlnsWorker(
    label: String,
    armId: Int,
    family: ArmFamily,
    objective: LinearObjective?,
    lifetime: ExecutionControl,
    timeout: ExecutionControl = ExecutionControl.Never,
    exhausted: () -> Boolean,
    declined: () -> Boolean = { false },
    objectiveValue: ((Sample) -> Double)? = null,
    open: () -> NeighborhoodAlns,
): PortfolioWorker {
    fun stop(global: ExecutionControl) = lifetime.includingStop(global) or ExecutionControl(exhausted)
    fun slice(allowance: SliceAllowance) = (stop(allowance.global) or allowance.deadline()).bindStopControl()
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
            object : NeighborhoodHandle<SolveResult>(open()), InstructionSlicedSolve {
                override fun runSlice(allowance: SliceAllowance): SolveResult? = advancing(
                    { search.advance(slice(allowance), allowance.units) || stop(allowance.global)() },
                    { search.solveResult(reason(allowance.global)) },
                )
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
            object : NeighborhoodHandle<MinimizeResult>(open()), InstructionSlicedSearch {
                override fun runSlice(
                    allowance: SliceAllowance,
                    onIncumbent: (MinimizeResult.WithSample) -> Unit,
                ): MinimizeResult? = advancing(
                    {
                        search.advance(slice(allowance), allowance.units) { sample, value ->
                            val score = value?.toDouble() ?: requireNotNull(objectiveValue)(sample)
                            onIncumbent(
                                MinimizeResult.BestFound(
                                    sample,
                                    score,
                                    TerminationReason.BudgetExhausted,
                                    search.stats,
                                ),
                            )
                        } || stop(allowance.global)()
                    },
                    { search.minimizeResult(reason(allowance.global), objectiveValue) },
                )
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
