package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.CheckedLongOverflowException

internal fun forEachCheckedIntegralLpOptimum(
    model: LpModel,
    token: ExecutionControl,
    accept: (IntArray, LongArray) -> Unit,
) {
    val grant = token.admission?.quotaAvailable ?: return
    if (grant <= 0L || token()) return
    val projection = LpProjectionMeter(grant / 4L, 16L * 1024 * 1024, token)
    val solver = try {
        componentLpSolverOrNull(model, token, projection,
            engine = { part, childToken, _ ->
                projection.reserve(2L * LpScalingView.constructionWorkBound(part), 0L, matrix = false)
                newPersistentLpSolver(part, childToken).also { it.takePendingPreparationWork() }
            },
            component = { parent, parts, solvers, isolated ->
                projection.reserve(8L * (parent.n.toLong() + parent.m) + 16L * parts.size,
                    16L * (parent.n.toLong() + parent.m) + 32L * parts.size, matrix = false)
                ComponentLpSolver(parent, parts, solvers, isolated)
            },
            accept = LpComponentAdmission { shape ->
                shape.componentCells <= shape.monolithicCells / 2L
            })
    } catch (_: LpProjectionStop) {
        null
    } catch (_: CheckedLongOverflowException) {
        null
    } finally {
        token.charge(projection.work)
    } ?: return
    solver.use {
        val work = (grant - projection.work) / 2L
        if (work <= 0L || token()) return
        val iterations = SimplexSolveControl.defaultPivotLimit(model.m, model.numVars)
            .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
        solver.queryAllowance = LpFloatAllowance(work, iterations)
        try {
            solver.solve()
            solver.forEachCheckedIntegralOptimum(token, accept)
        } catch (_: CheckedLongOverflowException) {
            // Earlier optima remain independently certified.
        }
    }
}
