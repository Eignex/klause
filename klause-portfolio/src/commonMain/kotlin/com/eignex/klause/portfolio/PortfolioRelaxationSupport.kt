package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRelaxationConfig
import com.eignex.klause.backtrack.BacktrackRelaxationProvider
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.ContinuousLocalSupport
import com.eignex.klause.util.ExecutionControl

/**
 * Optional LP-relaxation and continuous-completion capability hook carried by [PortfolioScenario].
 * Discrete-only portfolios use [None]; LP-capable solver modules supply an LP-backed implementation.
 */
interface PortfolioRelaxationSupport {
    /** Whether LP bounding is permitted under this support's configured ceiling. */
    val boundingEnabled: Boolean get() = false

    @InternalKlauseApi
    fun applyRelaxation(params: BacktrackParams, arm: BacktrackArm?): BacktrackParams = params

    @InternalKlauseApi
    fun enablesRelaxation(problem: BakedProblem, tier: RelaxationTier, objective: LinearObjective?): Boolean = false

    @InternalKlauseApi
    fun hasSingleContinuousLeaf(problem: BakedProblem): Boolean = false

    @InternalKlauseApi
    fun createCutStore(concurrent: Boolean): SharedCutStore? = null

    @InternalKlauseApi
    fun attachCutExchange(
        params: BacktrackParams, cuts: SharedCutStore?, origin: Int, tally: ContributionTally, meter: SharingMeter,
    ): BacktrackParams = params

    @InternalKlauseApi
    fun separatesCuts(params: BacktrackParams): Boolean = false

    @InternalKlauseApi
    fun disableRootCutHarvest(params: BacktrackParams): BacktrackParams = params

    @InternalKlauseApi
    fun lpTreeParams(
        problem: BakedProblem, params: BacktrackParams, arm: BacktrackArm?, objective: LinearObjective?,
    ): BacktrackParams? = null

    @InternalKlauseApi
    fun relaxationProvider(
        problem: BakedProblem,
        numericalLp: Boolean,
        lpTree: Boolean = false,
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
    ): BacktrackRelaxationProvider? = null

    @InternalKlauseApi
    fun createLeafCompletion(
        problem: BakedProblem,
        objective: LinearObjective?,
        toleranceCheck: ((Sample) -> Boolean)?,
        numericalLp: Boolean,
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
    ): CandidateCompletion? = null

    @InternalKlauseApi
    fun continuousLocalSupport(realArithmetic: (ExecutionControl) -> ExactRationalArithmetic): ContinuousLocalSupport? =
        null

    @InternalKlauseApi
    fun repairRelaxation(
        problem: BakedProblem? = null, objective: LinearObjective? = null,
    ): BacktrackRelaxationConfig? = null

    /** Discrete-only default with no LP relaxation or continuous completion. */
    object None : PortfolioRelaxationSupport
}
