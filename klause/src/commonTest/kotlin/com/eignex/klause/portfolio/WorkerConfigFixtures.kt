package com.eignex.klause.portfolio

import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective

internal fun WorkerConfig.materializeAlone(
    problem: BakedProblem,
    objective: LinearObjective? = null,
    pools: SharedPools? = null,
    seed: Long = 0L,
    definitionalSweep: DefinitionalSweep? = null,
): PortfolioWorker = materialize(
    problem,
    index = 0,
    armId = 0,
    seed = seed,
    lsLambda = 1.0,
    objective = objective,
    lsObjective = null,
    definitionalSweep = definitionalSweep,
    onEvent = null,
    pools = pools,
)
