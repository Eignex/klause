package com.eignex.klause.lp.bounding

import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertNotNull

internal fun boundingEngine(
    problem: Problem,
    objective: LinearObjective,
    sink: SolveStatsSink,
    context: LpSolveContext = LpSolveContext.Production,
) = LpEngine(problem, objective, LpParams(lpPlan = LpPlan(bounding = true)), sink, context)

internal fun LpEngine.safePrune(
    session: PropagationSession,
    cutoff: Double,
    sink: SolveStatsSink,
    cancellation: ExecutionControl = ExecutionControl.Never,
) = sparseSafePrune(assertNotNull(lpRelaxer), session, cutoff, sink, cancellation, -1, true, null, false)
