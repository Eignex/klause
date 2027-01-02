package com.eignex.klause.portfolio

import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.hasDefaultNumericalSettings
import com.eignex.klause.meta.coreguided.CoreGuidedSearch
import com.eignex.klause.presolve.binaryChannelLiteral
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.theory.completion.hasFixedLinearRows
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.util.ExecutionControl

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
    // A caller's score replaces both costs, and leaves a relaxation that can only refute.
    scorer: ObjectiveScorer? = null,
    observer: ((String, WorkerEligibility) -> Unit)? = null,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): ProblemFacts {
    val linear = objective.takeIf { scorer == null && weighted == null }
    val weightedClauses = scorer == null && weighted != null && weighted.numSoftClauses > 0
    val binary = problem.binaryIntegers
    val binarySource = linear?.binaryIntegerSource
    val binaryView = binarySource != null
    return ProblemFacts(
        profile,
        construction = WorkerConstructionCost(
            problem.numBoolVars.toLong() + problem.numIntVars + problem.numRealVars,
            problem.factors.size,
        ),
        observer = observer,
        linearObjective = scorer == null,
        singleContinuousLeaf = scorer == null && profile.problemClass == ProblemClass.Continuous &&
            problem.numBoolVars == 0 && problem.numIntVars == 0 && problem.numRealVars > 0 &&
            problem.selectedEncoderProjections().hasFixedLinearRows(ExecutionControl.Never) == true,
        binaryIntegers = binary,
        binaryEqualityObjective = (binary && problem.hasBinaryEqualityObjective(linear)) ||
            binarySource?.let {
                it.problem.binaryIntegers && it.problem.hasBinaryEqualityObjective(it.objective)
            } == true,
        continuousObjective = linear?.realCoefficientValues?.any { it != 0.0 } == true,
        // A captured binary objective keeps its linear source classification through value
        // channels, so matching recipes remain eligible.
        integerLinear = problem.factors.any { it !is SymmetryHandling } && problem.factors.all {
            if (it is SymmetryHandling) return@all true
            if (binaryView && it.binaryChannelLiteral() != Lit.NONE) {
                val domain = problem.rootIntDomain(it.intVars.single())
                if (domain.min >= 0L && domain.max <= 1L) return@all true
            }
            it.hasLinearRows { row -> row.isLongUnconditional && (row.isIntegerOnly || binaryView) }
        },
        mixedIntegerLinear = (problem.numBoolVars > 0 || problem.numIntVars > 0) &&
            problem.numRealVars > 0 &&
            problem.factors.any { it !is SymmetryHandling } &&
            problem.factors.all {
                it is SymmetryHandling ||
                    it.hasLinearRows { row -> row.activator == LinearRow.ALWAYS && !row.strict }
            },
        pseudoBooleanLinear = profile.problemClass == ProblemClass.PseudoBoolean &&
            problem.factors.any { it is PseudoBoolean && it.weights.any { w -> w > 1L || w < -1L } } &&
            problem.factors.all {
                it is SymmetryHandling || it.hasLinearRows(LinearRow::isLongUnconditional)
            },
        booleanObjective = weightedClauses || linear?.let {
            CoreGuidedSearch.eligible(problem, it) &&
                it.boolWeightValues.any { weight -> weight != 0L }
        } == true,
        weightedClauses = weightedClauses,
        extensionalSupports = profile.problemClass == ProblemClass.FiniteCp && !profile.optimizing &&
            problem.factors.any { factor ->
                factor is Table && factor.hi == null && factor.arity in 2..32 && factor.numTuples <= 65_536 &&
                    factor.xs.all { problem.rootIntDomain(it).spanOrNull(32L) != null }
            },
        realColumns = problem.numRealVars > 0,
        relaxation = { tier ->
            LpAutoConfig.resolve(
                problem,
                LpConfig(tier.toLpEmphasis()).cappedUnder(lpCeiling),
                LpPlan(),
                linear,
                lpTuning,
            ).hasDefaultNumericalSettings().not()
        },
    )
}
