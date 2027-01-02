package com.eignex.klause.portfolio
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.portfolio.LpPortfolioSupport

internal fun WorkerConfig.materializeAlone(
    problem: BakedProblem,
    objective: LinearObjective? = null,
    pools: SharedPools? = null,
    seed: Long = 0L,
    definitionalSweep: DefinitionalSweep? = null,
    relaxation: PortfolioRelaxationSupport = LpPortfolioSupport(),
): PortfolioWorker = materialize(
    WorkerSite(problem, index = 0, armId = 0, seed, definitionalSweep, pools = pools, relaxation = relaxation),
    objective,
    lsObjective = null,
)
