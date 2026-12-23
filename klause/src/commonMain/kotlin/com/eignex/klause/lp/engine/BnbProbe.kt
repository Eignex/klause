package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal data class BnbProbeSide(
    val objective: Double?,
    val infeasible: Boolean,
    val iterations: Int,
)

internal data class BnbProbeResult(
    val down: BnbProbeSide,
    val up: BnbProbeSide,
) {
    val totalIterations: Int get() = down.iterations + up.iterations
}

// Strong-branching probe of `x[column] <= floorValue` and `x[column] >= floorValue + 1` in source units, each side a
// float dual simplex from `warmBasis` in its own scope, capped at `iterationLimit` iterations and never certified.
// Returns null when either side could not be tried. `warmBasis` sees the model with the side's bound asserted, and
// `workAllowance` is read before each side's solve: 0 leaves its work uncapped, null abandons the probe. `onSolved`
// receives the metrics of each solve for the caller to charge. With `refutes` or `checkRefutation` a side the simplex
// calls infeasible counts as infeasible only when that check confirms it.
@Suppress("LongParameterList")
internal fun LpScopedSolver.probeColumn(
    column: Int,
    floorValue: Long,
    iterationLimit: Int,
    stop: ExecutionControl,
    nextWitness: () -> Long,
    warmBasis: (ExactLpModel) -> Basis?,
    workAllowance: () -> Long?,
    checkRefutation: Boolean = false,
    refutes: ((ExecutionControl) -> Boolean)? = null,
    onSolved: (LpSolveMetrics) -> Unit,
): BnbProbeResult? {
    val savedDepth = state.depth

    fun probeSide(upper: Boolean, endpoint: Long): BnbProbeSide? {
        if (!push(stop)) return null
        return try {
            val origin = state.model.column(column).origin.value
            val shifted = if (origin.isZero) {
                ExactLpNumber.of(endpoint)
            } else {
                ExactLpNumber.of(BigFraction.ofLong(endpoint) - origin)
            }
            if (!assertBound(column, upper, ExactLpSide(shifted), nextWitness(), stop)) return null
            if (state.conflict != null) return BnbProbeSide(objective = null, infeasible = true, iterations = 0)
            val warm = warmBasis(state.model)
            val work = workAllowance() ?: return null
            val attempt = solveRefinementFloat(warm, stop, LpFloatAllowance(work, iterationLimit))
            val metrics = lastMetrics
            onSolved(metrics)
            when (lastFloatTermination) {
                LpFloatTermination.INFEASIBLE_CANDIDATE -> BnbProbeSide(
                    objective = null,
                    infeasible = when {
                        refutes != null -> refutes(stop)
                        checkRefutation -> floatRayRefutes(stop)
                        else -> true
                    },
                    iterations = metrics.pivots,
                )
                // The dual simplex objective at an iteration or work stop is still a lower bound estimate.
                LpFloatTermination.OPTIMAL_CANDIDATE, LpFloatTermination.PIVOTS, LpFloatTermination.WORK -> {
                    val objective = attempt?.second?.objective?.takeIf { it.isFinite() }
                    BnbProbeSide(objective, infeasible = false, iterations = metrics.pivots)
                }
                else -> BnbProbeSide(objective = null, infeasible = false, iterations = metrics.pivots)
            }
        } finally {
            pop(savedDepth, ExecutionControl.Never)
        }
    }

    val down = probeSide(upper = true, floorValue) ?: return null
    if (stop()) return null
    val up = probeSide(upper = false, floorValue + 1L) ?: return null
    return BnbProbeResult(down, up)
}
