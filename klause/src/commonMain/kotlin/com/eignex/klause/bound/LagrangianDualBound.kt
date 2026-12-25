package com.eignex.klause.bound

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.util.ExecutionControl

// A Lagrangian dual bound whose multipliers are warm-started across nodes (Fisher, "The Lagrangian Relaxation
// Method for Solving Integer Programming Problems", Management Science 1981, https://doi.org/10.1287/mnsc.27.1.1).
internal interface LagrangianDualBound {
    val multiplierCount: Int

    // An infinite incumbent skips the subgradient. `result` is null when no eligible global applies, the call
    // stopped before finishing an evaluation, or arithmetic overflows.
    @Suppress("LongParameterList")
    fun evaluateBound(
        session: PropagationSession,
        incumbent: Double,
        startMultipliers: LongArray,
        iterations: Int,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workBudget: Long = Long.MAX_VALUE,
    ): LagrangianOutcome

    fun computeBound(
        session: PropagationSession,
        incumbent: Double,
        startMultipliers: LongArray,
        iterations: Int,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workBudget: Long = Long.MAX_VALUE,
    ): LagrangianResult? = evaluateBound(
        session = session,
        incumbent = incumbent,
        startMultipliers = startMultipliers,
        iterations = iterations,
        cancellation = cancellation,
        workBudget = workBudget,
    ).result
}

internal class LagrangianOutcome(
    val result: LagrangianResult?,
    val completed: Boolean,
    val workSpent: Long,
)

internal class LagrangianResult(
    val prune: Boolean,
    val boundNumerator: Long,
    val denominator: Long,
    val multipliers: LongArray,
)
