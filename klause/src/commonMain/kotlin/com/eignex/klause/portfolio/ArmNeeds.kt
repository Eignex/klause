package com.eignex.klause.portfolio

import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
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

// What an arm needs from a model to do anything its siblings do not. A curated pool builds an arm only on
// a model that offers all of them, and gives the slot to the next arm in its order.
internal sealed interface ArmNeed {
    // A pure Boolean model, whose propagation and explanations stay Boolean.
    data object PureBoolean : ArmNeed

    // The arm steers by the objective, so on a satisfaction model it is a copy of its base arm.
    data object Objective : ArmNeed

    // A linear row to bound, ratchet or steer by, which a caller's score does not have.
    data object LinearObjective : ArmNeed

    data object BooleanObjective : ArmNeed

    data object ExtensionalSupports : ArmNeed

    // At least one continuous column, so continuous polish and manifold moves can act.
    data object RealColumns : ArmNeed

    // Some LP technique to enable at emphasis under the run's `--lp` ceiling; without one the arm is a copy
    // of the conflict-driven arm it is built on.
    data class Relaxation(val emphasis: LpEmphasis) : ArmNeed
}

// Each relaxation fact is computed at most once, and only when some arm asks for it.
internal class ProblemFacts(
    val profile: ProblemProfile,
    val binaryIntegers: Boolean = false,
    val continuousObjective: Boolean = false,
    val integerLinear: Boolean = false,
    val mixedIntegerLinear: Boolean = false,
    val pseudoBooleanLinear: Boolean = false,
    val booleanObjective: Boolean = false,
    val weightedClauses: Boolean = false,
    val binaryEqualityObjective: Boolean = false,
    val extensionalSupports: Boolean = false,
    val realColumns: Boolean = profile.realColumns,
    val linearObjective: Boolean = true,
    val singleContinuousLeaf: Boolean = false,
    val construction: WorkerConstructionCost = WorkerConstructionCost(0, 0),
    private val observer: ((String, WorkerEligibility) -> Unit)? = null,
    private val relaxation: (LpEmphasis) -> Boolean,
) {
    private val relaxations = HashMap<LpEmphasis, Boolean>()

    val isLinearMip: Boolean
        get() = profile.problemClass != ProblemClass.Sat &&
            (integerLinear || mixedIntegerLinear || pseudoBooleanLinear) &&
            offers(ArmNeed.Relaxation(LpEmphasis.DEFAULT))

    fun offers(need: ArmNeed): Boolean = when (need) {
        ArmNeed.PureBoolean -> profile.problemClass == ProblemClass.Sat ||
            profile.problemClass == ProblemClass.PseudoBoolean
        ArmNeed.Objective -> profile.optimizing
        ArmNeed.LinearObjective -> linearObjective
        ArmNeed.BooleanObjective -> weightedClauses ||
            (booleanObjective && !((integerLinear || pseudoBooleanLinear) &&
                offers(ArmNeed.Relaxation(LpEmphasis.DEFAULT))))
        ArmNeed.ExtensionalSupports -> extensionalSupports && !profile.optimizing &&
            profile.problemClass == ProblemClass.FiniteCp
        ArmNeed.RealColumns -> realColumns
        is ArmNeed.Relaxation -> relaxations.getOrPut(need.emphasis) { relaxation(need.emphasis) }
    }

    fun offersAll(needs: Collection<ArmNeed>): Boolean = needs.all(::offers)

    fun eligibility(label: String, needs: Set<ArmNeed>): WorkerEligibility {
        val requirements = WorkerRequirements(WorkerFragment.FINITE, WorkerObjectiveView.CANONICAL,
            WorkerProofAuthority.CHECKED_TERMINALS, construction, needs.toSet())
        return WorkerEligibility(requirements, requirements.needs.filterNot(::offers).map { "missing:" + it }).also {
            observer?.invoke(label, it)
        }
    }

    companion object {
        fun of(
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
                construction = WorkerConstructionCost(problem.numBoolVars.toLong() + problem.numIntVars +
                    problem.numRealVars, problem.factors.size),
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
                    it.hasRows { row -> row.isLongUnconditional && (row.isIntegerOnly || binaryView) }
                },
                mixedIntegerLinear = (problem.numBoolVars > 0 || problem.numIntVars > 0) &&
                    problem.numRealVars > 0 &&
                    problem.factors.any { it !is SymmetryHandling } &&
                    problem.factors.all {
                        it is SymmetryHandling ||
                            it.hasRows { row -> row.activator == LinearRow.ALWAYS && !row.strict }
                    },
                pseudoBooleanLinear = profile.problemClass == ProblemClass.PseudoBoolean &&
                    problem.factors.any { it is PseudoBoolean && it.weights.any { w -> w > 1L || w < -1L } } &&
                    problem.factors.all {
                        it is SymmetryHandling || it.hasRows(LinearRow::isLongUnconditional)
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
                relaxation = { emphasis ->
                    LpAutoConfig.resolve(
                        problem, LpConfig(emphasis).cappedUnder(lpCeiling), LpPlan(), linear, lpTuning,
                    ).hasDefaultNumericalSettings().not()
                },
            )
        }

        // Facts for composing without a model; every relaxation is offered.
        fun assumed(
            kind: Kind,
            problemClass: ProblemClass = ProblemClass.FiniteCp,
            linearObjective: Boolean = true,
        ): ProblemFacts = ProblemFacts(
            ProblemProfile(problemClass, kind == Kind.COP, wide = false, scheduling = false),
            linearObjective = linearObjective,
            singleContinuousLeaf = linearObjective && problemClass == ProblemClass.Continuous,
        ) { true }
    }
}

internal val ProblemProfile.kind: Kind get() = if (optimizing) Kind.COP else Kind.CSP

internal val BakedProblem.continuousMajority: Boolean
    get() = numRealVars.toLong() > numBoolVars.toLong() + numIntVars

internal val Problem.binaryIntegers: Boolean
    get() = (0 until numIntVars).all {
        intBounds.hasLower(it) && intBounds.hasUpper(it) &&
            intBounds.lower(it) >= 0L && intBounds.upper(it) <= 1L
    }

private fun Problem.hasBinaryEqualityObjective(objective: LinearObjective?): Boolean {
    if (numBoolVars != 0 || numRealVars != 0 || numIntVars == 0 || objective == null) return false
    if (objective.boolWeightValues.any { it != 0L } || objective.realCoefficientValues.any { it != 0.0 } ||
        objective.intCoefficientValues.size > numIntVars ||
        objective.intCoefficientValues.none { it > 0L } || objective.intCoefficientValues.any { it < 0L }
    ) {
        return false
    }
    return factors.isNotEmpty() && factors.all { factor ->
        factor.hasRows { row -> row.isLongUnconditional && row.isIntegerOnly && row.relation == LinearOp.EQ }
    }
}

// Whether this factor is a conjunction of linear rows that all pass `test`.
private inline fun Factor.hasRows(test: (LinearRow) -> Boolean): Boolean {
    val rows = (linearForm as? LinearForm.Conjunction)?.rows ?: return false
    return rows.isNotEmpty() && rows.all(test)
}
