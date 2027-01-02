package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.util.ExecutionControl

/** Whether the problem is a constraint optimization or a pure satisfaction problem. */
enum class Kind {
    /** Constraint optimization: the model carries an objective to minimise. */
    COP,

    /** Pure satisfaction: any feasible assignment, or a proof that none exists. */
    CSP,
}

/** Which engine family the portfolio draws arms from. */
enum class EngineMix {
    /** Local-search arms only. */
    LOCAL_SEARCH,

    /** Complete backtrack arms only. */
    BACKTRACK,

    /** Both: local search streams incumbents while backtrack tightens and proves the bound. */
    MIXED,

    /** Hybrid ALNS arms only: a destroy/repair loop with CP repair. */
    ALNS,
}

// An arm's place in a pool, with the model and the exchanges its worker runs on. index is the arm's pool position and
// offsets the seed. armId is shared by replicas of one arm and is attribution metadata only, never scheduling or seed
// input.
@InternalKlauseApi
class WorkerSite(
    val problem: BakedProblem,
    val index: Int,
    val armId: Int,
    val seed: Long,
    val definitionalSweep: DefinitionalSweep? = null,
    val onEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
    val pools: SharedPools? = null,
    val realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
    val relaxation: PortfolioRelaxationSupport = PortfolioRelaxationSupport.None,
) {
    fun poolsFor(model: ModelIdentity): SharedPools? = pools?.takeIf { it.identity?.matches(model) != false }

    fun eventsFrom(worker: String): ((SearchEvent) -> Unit)? = onEvent?.let { sink -> { event -> sink(worker, event) } }
}

// A composed arm not yet materialised; each arm builds its own worker, so the builder needs no engine switch.
@InternalKlauseApi
interface WorkerConfig {
    // The catalog label, before the engine prefix is added.
    val label: String

    fun materialize(site: WorkerSite, objective: LinearObjective?, lsObjective: IncrementalObjective?): PortfolioWorker

    // As materialize, minimizing a caller's score. An arm that needs a linear objective is rejected, since the
    // curated ranks never seat one and running it without its objective would silently change what the caller chose.
    fun materializeScored(site: WorkerSite, scorer: ObjectiveScorer): PortfolioWorker
}

@InternalKlauseApi
fun WorkerConfig.rejectScore(): Nothing = pipelineConfigError(
    "$label minimizes only a LinearObjective and cannot join a portfolio over another Objective",
)
