package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.util.ExecutionControl

/**
 * Parameters of the LP-bounding runtime, which both backtrack search and presolve drive.
 *
 * [lpConfig], when set, is resolved against the problem's structure into [lpPlan] by [LpAutoConfig.resolve];
 * otherwise [lpPlan] is used verbatim.
 */
class LpParams private constructor(
    /** The per-technique relaxation plan, used verbatim when [lpConfig] is null. */
    val lpPlan: LpPlan,
    /** High-level emphasis to resolve into [lpPlan] against the problem structure, or null. */
    val lpConfig: LpConfig?,
    /** Deadline token polled by every LP solve / fixpoint. */
    val cancellation: ExecutionControl,
    /** Whole-solve budget in milliseconds, which sizes the cumulative LP work allowance; null = uncapped. */
    val solveBudgetMillis: Long?,
    /** Seed for the feasibility pump and randomized pricing; null means 0. */
    val randomSeed: Long?,
    @InternalKlauseApi
    val componentReuseWorkHorizon: Long?,
    @InternalKlauseApi
    val tuning: LpTuning = LpTuning.DEFAULT,
) {
    /** Create LP runtime parameters. */
    constructor(
        lpPlan: LpPlan = LpPlan(),
        lpConfig: LpConfig? = null,
        cancellation: ExecutionControl = ExecutionControl.Never,
        solveBudgetMillis: Long? = null,
        randomSeed: Long? = null,
    ) : this(lpPlan, lpConfig, cancellation, solveBudgetMillis, randomSeed, null, LpTuning.DEFAULT)

    /** Create default LP runtime parameters. */
    constructor() : this(LpPlan(), null, ExecutionControl.Never, null, null, null, LpTuning.DEFAULT)

    @InternalKlauseApi
    fun withComponentReuseWorkHorizon(work: Long?): LpParams {
        require(work == null || work >= 0L)
        return LpParams(lpPlan, lpConfig, cancellation, solveBudgetMillis, randomSeed, work, tuning)
    }

    @InternalKlauseApi
    fun withTuning(tuning: LpTuning): LpParams =
        LpParams(lpPlan, lpConfig, cancellation, solveBudgetMillis, randomSeed, componentReuseWorkHorizon, tuning)

    /** These params with [lpPlan] replaced. */
    fun copy(lpPlan: LpPlan = this.lpPlan): LpParams =
        LpParams(lpPlan, lpConfig, cancellation, solveBudgetMillis, randomSeed, componentReuseWorkHorizon, tuning)
}

// Lets the engine record LP points for branching hints without depending on the search layer's `LpHints`.
@InternalKlauseApi
interface LpHintSink {
    fun clear()

    // Advisory floating optimum in minimized working units; supplies no certified bound.
    fun recordObjective(relaxation: LpRelaxation, objective: Double) {}

    fun recordNumericalObjectiveBound(relaxation: LpRelaxation, bound: Double) {}

    fun recordInfeasible() {}

    fun recordComponentValues(relaxation: LpRelaxation, primal: DoubleArray) {}

    fun record(relaxation: LpRelaxation, primal: DoubleArray, duals: DoubleArray)
}
