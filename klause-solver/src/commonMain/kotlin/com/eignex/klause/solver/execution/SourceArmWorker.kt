package com.eignex.klause.solver.execution

import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SourceWorkerBinding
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

// A portfolio worker for a search the source brings itself. Each search opens a completion of its own, which can read
// the invocation the portfolio binds the worker to only once the worker runs. Its turns do not count
// against [presolve], which the engines beside it may still need.
internal fun sourceArmWorker(
    arm: SourceSolveArm,
    armId: Int,
    params: TheoryParams,
    presolve: PhaseCeiling? = null,
    completion: (invocation: () -> EngineInvocation?) -> SourcePointCompletion,
): PortfolioWorker {
    lateinit var worker: PortfolioWorker
    fun search(): ResumableSolve = arm.open(params, completion { worker.evidenceInvocation }).outside(presolve)
    worker = PortfolioWorker.ofSolve(arm.label, armId, resumable = ::search) { slice, _ ->
        search().use {
            it.runSlice(slice, Long.MAX_VALUE, -1L) ?: SolveResult.Unknown(TerminationReason.Cancelled, it.stats)
        }
    }.leadingWith(arm)
    return worker
}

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
    it.continuedShare = arm.continuedShare
    it.advance = arm.advance
}

// The same worker in a minimizing portfolio, whose incumbents [pool] reads for the search.
internal fun minimizingSourceArmWorker(
    arm: SourceSolveArm,
    armId: Int,
    params: TheoryParams,
    pool: (IncumbentSource<Sample, *>) -> SourcePool,
    presolve: PhaseCeiling? = null,
    completion: (invocation: () -> EngineInvocation?) -> SourcePointCompletion,
): PortfolioWorker {
    lateinit var worker: PortfolioWorker
    worker = PortfolioWorker.ofIncumbents(arm.label, armId) { incumbents ->
        arm.minimize(params, completion { worker.evidenceInvocation }, pool(incumbents)).outside(presolve)
    }.leadingWith(arm)
    return worker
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
    completion: (PortfolioWorkerSlot, TheoryParams) -> SourcePointCompletion,
): List<PortfolioArmFactory> = arms.mapIndexed { index, arm ->
    PortfolioArmFactory(binding.preparedPlan, firstArmId + index, ArmFamily.Backtrack, binding = {
        SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs)
    }) { slot ->
        val limits = params(slot)
        val worker = if (pool == null) {
            sourceArmWorker(arm, firstArmId + index, limits) { completion(slot, limits) }
        } else {
            minimizingSourceArmWorker(arm, firstArmId + index, limits, pool) { completion(slot, limits) }
        }
        worker.bindEvidence(binding.model)
    }
}
