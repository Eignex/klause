package com.eignex.klause.lp.backtrack

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.ExactLpCertifier
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpParams
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.rootLpRelaxationBound
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

internal val probePlan = LpPlan(bounding = true, probe = true)
internal val uncutProbePlan = probePlan.copy(rootCutHarvest = false)

internal fun coveredPair() =
    intProblem(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 1), IntDomain(0, 1), IntDomain(0, 1))

internal fun probingEngine(
    problem: Problem,
    objective: LinearObjective,
    backend: String,
    context: LpSolveContext = LpSolveContext.Production,
    plan: LpPlan = probePlan,
    allowance: () -> Long? = { null },
) = LpEngine(problem, objective, LpParams(lpPlan = plan), SolveStatsSink(backend), context,
    nodeWorkAllowance = allowance, exactCertifier = ExactLpCertifier(context))

internal fun LpEngine.boundRoot() {
    assertTrue(prepareRootLayout(ExecutionControl.Never, ExecutionControl.Never))
    rootLpRelaxationBound(assertNotNull(lpRelaxer), emptyList())
}
