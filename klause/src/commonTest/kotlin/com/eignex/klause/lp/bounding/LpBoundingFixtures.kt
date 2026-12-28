package com.eignex.klause.lp.bounding

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertNotNull

internal fun boundingEngine(
    problem: Problem,
    objective: LinearObjective,
    sink: SolveStatsSink,
    context: LpSolveContext = LpSolveContext.Production,
) = LpEngine(problem, objective, LpParams(lpPlan = LpPlan(bounding = true)), sink, context)

// One node pass with the engine's own relaxer and no objective variable.
internal fun LpEngine.safePrune(
    session: PropagationSession,
    cutoff: Double,
    sink: SolveStatsSink,
    hints: LpHintSink? = null,
    learn: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
) = sparseSafePrune(assertNotNull(lpRelaxer), session, cutoff, sink, cancellation, -1, true, hints, learn)

// A started search over `cp` and this engine's propagator. The engine reads the CP session, and no component
// prunes for feasibility on its own.
internal fun LpEngine.initializedSearch(cp: CpSearchComponent): SearchSession {
    cpAdapter.attach(cp.session, feasibility = false)
    return SearchSession(listOf(cp, propagator)).apply { initialize() }
}

// Every pair of the three Booleans holds one, and the last variable counts them. The relaxation stops at 1.5.
internal fun triangleCover(): Problem = intProblem(
    arrayOf(IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3)),
    Linear(intArrayOf(1, 1, 1, -1), intArrayOf(0, 1, 2, 3), LinearOp.EQ, 0),
    Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
)

internal fun boundedLpEngineProblem(): Problem = intProblem(
    Array(3) { IntDomain(0, 1) },
    Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
    Linear(intArrayOf(1, 1), intArrayOf(0, 2), LinearOp.GE, 1),
)
