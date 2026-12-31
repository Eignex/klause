package com.eignex.klause.solver.execution

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.SourceMinimization
import com.eignex.klause.solver.source.SourcePointCompletion
import com.eignex.klause.solver.source.SourcePool
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PhaseCeiling
import com.eignex.util.numbers.BigFraction

// These searches do not spend the presolve allowance that other workers may still need.
private fun ResumableSolve.outside(phase: PhaseCeiling?): ResumableSolve {
    if (phase == null) return this
    val search = this
    return object : ResumableSolve by search {
        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
            phase.outside { search.runSlice(global, sliceMillis, sliceNodes) }
    }
}

private fun SourceMinimization.outside(phase: PhaseCeiling?): SourceMinimization {
    if (phase == null) return this
    val search = this
    return object : SourceMinimization by search {
        override fun runSlice(
            global: ExecutionControl,
            sliceMillis: Long,
            sliceNodes: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = phase.outside { search.runSlice(global, sliceMillis, sliceNodes, onIncumbent) }
    }
}

// Marks the worker of [arm], so that its turns count against the share of the searches a source brings itself.
internal fun PortfolioWorker.leadingWith(arm: SourceSolveArm): PortfolioWorker = also {
    it.leads = true
    it.advance = arm.advance
}

// Prices the assignments of a portfolio that minimizes [objective], whose values [costOf] takes to source costs.
internal fun sourcePool(
    incumbents: IncumbentSource<Sample, *>,
    objective: LinearObjective,
    costOf: (Sample) -> BigFraction?,
): SourcePool = SourcePool(
    standing = { incumbents.current()?.assignment },
    costOf = costOf,
    reportedValueOf = { objective.evaluateExact(it).toDouble() },
)

// The workers of [arms] in a portfolio that solves [binding], with the ids from [firstArmId] on. They minimize when
// [pool] reads the incumbents of that portfolio. A refutation counts as one of the source, and [params] is the share of
// the solve's limits a slot may spend.
internal fun sourceArmFactories(
    arms: List<SourceSolveArm>,
    firstArmId: Int,
    binding: EngineInvocation,
    params: (PortfolioWorkerSlot) -> TheoryParams,
    pool: ((IncumbentSource<Sample, *>) -> SourcePool)? = null,
    presolve: PhaseCeiling? = null,
    completion: (PortfolioWorkerSlot, TheoryParams) -> SourcePointCompletion,
): List<PortfolioArmFactory> = arms.mapIndexed { index, arm ->
    val armId = firstArmId + index
    PortfolioArmFactory(binding, armId, ArmFamily.Backtrack) { slot ->
        val limits = params(slot)
        val worker = if (pool == null) {
            fun search() = arm.open(limits, completion(slot, limits)).outside(presolve)
            PortfolioWorker.ofSolve(arm.label, armId, resumable = ::search) { slice, _ ->
                search().use {
                    it.runSlice(slice, Long.MAX_VALUE, -1L)
                        ?: SolveResult.Unknown(TerminationReason.Cancelled, it.stats)
                }
            }
        } else {
            PortfolioWorker.ofIncumbents(arm.label, armId) { incumbents ->
                arm.minimize(limits, completion(slot, limits), pool(incumbents)).outside(presolve)
            }
        }
        worker.leadingWith(arm).bindEvidence(binding.model)
    }
}
