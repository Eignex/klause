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

// One node pass with the engine's own relaxer and no objective variable.
internal fun LpEngine.safePrune(
    session: PropagationSession,
    cutoff: Double,
    sink: SolveStatsSink,
    hints: LpHintSink? = null,
    learn: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
) = sparseSafePrune(assertNotNull(lpRelaxer), session, cutoff, sink, cancellation, -1, true, hints, learn)
