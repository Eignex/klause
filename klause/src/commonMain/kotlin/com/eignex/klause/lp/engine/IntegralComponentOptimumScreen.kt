package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.CheckedLongOverflowException

// Bench applicability only. A checked integral LP optimum does not check finite domains or source factors.
internal fun screenIntegralComponentOptima(
    model: LpModel,
    token: ExecutionControl,
    checkPreparedScope: (IntArray, LongArray) -> Int?,
): LongArray {
    val grant = token.admission?.quotaAvailable ?: return LongArray(7)
    if (grant <= 0L || token()) return LongArray(7)
    val projection = LpProjectionMeter(grant / 4L, 16L * 1024 * 1024, token)
    val component = try {
        componentLpSolverOrNull(model, token, projection,
            engine = { part, childToken, _ ->
                projection.reserve(2L * LpScalingView.constructionWorkBound(part), 0L, matrix = false)
                newPersistentLpSolver(part, childToken).also { it.takePendingPreparationWork() }
            },
            component = { parent, parts, solvers, isolated ->
                projection.reserve(8L * (parent.n.toLong() + parent.m) + 16L * parts.size,
                    16L * (parent.n.toLong() + parent.m) + 32L * parts.size, matrix = false)
                ComponentLpSolver(parent, parts, solvers, isolated)
            })
    } catch (_: LpProjectionStop) {
        null
    } catch (_: CheckedLongOverflowException) {
        null
    } finally {
        token.charge(projection.work)
    } ?: return LongArray(7)
    return component.use {
        val solveWork = (grant - projection.work) / 2L
        if (solveWork <= 0L || token()) return LongArray(7)
        val iterations = SimplexSolveControl.defaultPivotLimit(model.m, model.numVars)
            .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
        component.queryAllowance = LpFloatAllowance(solveWork, iterations)
        try {
            component.solve()
            component.checkedIntegralOptima(token, checkPreparedScope)
        } catch (_: CheckedLongOverflowException) {
            LongArray(7)
        }
    }
}
