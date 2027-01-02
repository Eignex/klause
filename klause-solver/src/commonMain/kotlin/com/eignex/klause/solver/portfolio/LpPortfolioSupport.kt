package com.eignex.klause.solver.portfolio
import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.BacktrackRelaxationConfig
import com.eignex.klause.backtrack.BacktrackRelaxationProvider
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEffort
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.bounding.exactLpBacktrackRelaxationProvider
import com.eignex.klause.lp.bounding.hasDefaultNumericalSettings
import com.eignex.klause.lp.bounding.lpConfig
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.portfolio.BacktrackArm
import com.eignex.klause.portfolio.ContributionTally
import com.eignex.klause.portfolio.PortfolioRelaxationSupport
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.ProblemFacts
import com.eignex.klause.portfolio.RelaxationTier
import com.eignex.klause.portfolio.SharedCutStore
import com.eignex.klause.portfolio.SharingMeter
import com.eignex.klause.portfolio.WorkerEligibility
import com.eignex.klause.portfolio.isLinearBnbModel
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.ContinuousLocalSupport
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.theory.completion.DefaultContinuousLocalSupport
import com.eignex.klause.theory.completion.LeafRealCompletion
import com.eignex.klause.theory.completion.hasFixedLinearRows
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.concurrent.Mutex
import com.eignex.klause.portfolio.of as ofRelaxation
import com.eignex.klause.portfolio.withOverrides as withRelaxationOverrides

/**
 * LP-relaxation and continuous-completion support for [PortfolioScenario], capping every LP-bearing arm under
 * [lpCeiling].
 */
class LpPortfolioSupport @InternalKlauseApi constructor(
    /** The LP ceiling (`--lp`) each backtrack LP arm is capped under. */
    val lpCeiling: LpConfig = LpConfig.AGGRESSIVE,
    @InternalKlauseApi val lpTuning: LpTuning = LpTuning.DEFAULT,
) : PortfolioRelaxationSupport {
    /** Construct LP portfolio support capped under [lpCeiling] with default LP tuning. */
    constructor(lpCeiling: LpConfig = LpConfig.AGGRESSIVE) : this(lpCeiling, LpTuning.DEFAULT)

    override fun equals(other: Any?): Boolean =
        other is LpPortfolioSupport && lpCeiling == other.lpCeiling && lpTuning == other.lpTuning

    override fun hashCode(): Int = 31 * lpCeiling.hashCode() + lpTuning.hashCode()

    override val boundingEnabled: Boolean
        get() = LpConfig.AUTO.cappedUnder(lpCeiling).resolved(LpTechnique.BOUNDING)

    @InternalKlauseApi
    override fun applyRelaxation(params: BacktrackParams, arm: BacktrackArm?): BacktrackParams {
        val base = arm?.relaxationTier?.takeIf { params.relaxation == null }
            ?.let { params.withLp(lpConfig = LpConfig(it.toLpEmphasis())) } ?: params
        val intended = base.lpConfig
        val prep = lpCeiling.sourcePreparation
        return when {
            intended != null -> base.withLp(lpConfig = intended.cappedUnder(lpCeiling))
            prep == null || base.lpPlan.hasDefaultNumericalSettings() -> base
            else -> base.withLp(lpPlan = base.lpPlan.copy(sourcePreparation = prep))
        }
    }

    @InternalKlauseApi
    override fun enablesRelaxation(problem: BakedProblem, tier: RelaxationTier, objective: LinearObjective?): Boolean =
        LpAutoConfig.resolve(
            problem, LpConfig(tier.toLpEmphasis()).cappedUnder(lpCeiling), LpPlan(), objective, lpTuning,
        ).hasDefaultNumericalSettings().not()

    @InternalKlauseApi
    override fun hasSingleContinuousLeaf(problem: BakedProblem): Boolean =
        problem.selectedEncoderProjections().hasFixedLinearRows(ExecutionControl.Never) == true

    @InternalKlauseApi
    override fun createCutStore(concurrent: Boolean): SharedCutStore = SharedCutPool(Mutex(concurrent))

    @InternalKlauseApi
    override fun attachCutExchange(
        params: BacktrackParams, cuts: SharedCutStore?, origin: Int, tally: ContributionTally, meter: SharingMeter,
    ): BacktrackParams = (cuts as? SharedCutPool)?.let {
        params.withLp(cutExchange = PoolCutExchange(it, origin, tally, meter))
    } ?: params

    @InternalKlauseApi
    override fun separatesCuts(params: BacktrackParams): Boolean = params.lpPlan.cuts || params.lpPlan.circuit ||
        params.lpConfig?.let { it.resolved(LpTechnique.CUTS) || it.resolved(LpTechnique.CIRCUIT) } == true

    @InternalKlauseApi
    override fun disableRootCutHarvest(params: BacktrackParams): BacktrackParams =
        if (params.lpConfig == null) params else params.withLp(lpPlan = params.lpPlan.copy(rootCutHarvest = false))

    @InternalKlauseApi
    override fun lpTreeParams(
        problem: BakedProblem, params: BacktrackParams, arm: BacktrackArm?, objective: LinearObjective?,
    ): BacktrackParams? {
        val cfg = params.lpConfig ?: return null
        val eligible = cfg.resolved(LpTechnique.BOUNDING) && params.componentFactory == null &&
            !problem.requiresRealCompletionSearch() && !problem.statesRealChoices() && isLinearBnbModel(problem) &&
            (arm == BacktrackArm.LpDefault || arm == BacktrackArm.LpAggressive) &&
            LpAutoConfig.resolve(problem, cfg, params.lpPlan, objective, lpTuning).bounding
        if (!eligible) return null
        return params.withLp(lpPlan = params.lpPlan.copy(boundMaxOpsPerNode = 0L, lpWorkBudgetFraction = 0.0))
            .copy(emaRestart = false, adaptiveRestart = false, lubyRestartBase = null)
    }

    @InternalKlauseApi
    override fun relaxationProvider(
        problem: BakedProblem,
        numericalLp: Boolean,
        lpTree: Boolean,
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
    ): BacktrackRelaxationProvider {
        // An LP stopped early leaves its node without a bound or a branching point.
        val tuning = if (lpTree) {
            lpTuning.copy(bounding = lpTuning.bounding.copy(
                ladderFloor = LpEffort.BOUND, minNodeWorkOps = lpTuning.bounding.maxNodeWorkOps,
            ))
        } else lpTuning
        return exactLpBacktrackRelaxationProvider(
            LpSolveContext.forProblem(problem, numericalLp, tuning = lpTuning.engine), tuning, realArithmetic,
        )
    }

    @InternalKlauseApi
    override fun createLeafCompletion(
        problem: BakedProblem,
        objective: LinearObjective?,
        toleranceCheck: ((Sample) -> Boolean)?,
        numericalLp: Boolean,
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
    ): CandidateCompletion = LeafRealCompletion(
        problem, objective, toleranceCheck, numericalLp, lpTuning.engine, realArithmetic = realArithmetic,
    )

    @InternalKlauseApi
    override fun continuousLocalSupport(
        realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
    ): ContinuousLocalSupport = DefaultContinuousLocalSupport(realArithmetic)

    @InternalKlauseApi
    override fun repairRelaxation(problem: BakedProblem?, objective: LinearObjective?): BacktrackRelaxationConfig? {
        if (problem != null && (objective == null || (problem.numRealVars == 0 && !isLinearMip(problem)))) return null
        return LpConfig.AUTO.cappedUnder(lpCeiling).takeIf { it.resolved(LpTechnique.BOUNDING) }
            ?.let { LpBacktrackConfig(lpConfig = it) }
    }

    private fun isLinearMip(problem: BakedProblem): Boolean {
        var hasLinear = false
        for (factor in problem.factors) {
            when (factor) {
                is Linear, is PseudoBoolean -> hasLinear = true
                is Clause -> Unit
                else -> return false
            }
        }
        return hasLinear
    }
}

/** Return a copy of this scenario equipped with LP-relaxation and continuous-completion support under [lpCeiling]. */
fun PortfolioScenario.withLp(lpCeiling: LpConfig = LpConfig.AGGRESSIVE): PortfolioScenario =
    copy(relaxation = LpPortfolioSupport(lpCeiling))

@InternalKlauseApi
fun PortfolioScenario.withLp(lpCeiling: LpConfig = LpConfig.AGGRESSIVE, lpTuning: LpTuning): PortfolioScenario =
    copy(relaxation = LpPortfolioSupport(lpCeiling, lpTuning))

internal val PortfolioScenario.lpCeiling: LpConfig
    get() = (relaxation as? LpPortfolioSupport)?.lpCeiling ?: LpConfig.OFF

internal fun RelaxationTier.toLpEmphasis(): LpEmphasis = when (this) {
    RelaxationTier.CONSERVATIVE -> LpEmphasis.CONSERVATIVE
    RelaxationTier.DEFAULT -> LpEmphasis.DEFAULT
    RelaxationTier.AGGRESSIVE -> LpEmphasis.AGGRESSIVE
}

internal fun ProblemFacts.Companion.of(
    problem: BakedProblem,
    profile: ProblemProfile,
    lpCeiling: LpConfig,
    objective: LinearObjective? = null,
    weighted: WeightedClauseSource? = null,
    scorer: ObjectiveScorer? = null,
    observer: ((String, WorkerEligibility) -> Unit)? = null,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): ProblemFacts = ProblemFacts.ofRelaxation(
    problem, profile, LpPortfolioSupport(lpCeiling, lpTuning), objective, weighted, scorer, observer,
)

internal fun BacktrackRecipe.withOverrides(
    ceiling: LpConfig, budget: NodeBudget? = null, edit: ((BacktrackParams) -> BacktrackParams)? = null,
): BacktrackRecipe = withRelaxationOverrides(LpPortfolioSupport(ceiling), budget, edit)
