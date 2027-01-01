package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile

// Relaxation effort tier requested by an LP-bearing arm, independent of LP module types.
@InternalKlauseApi
enum class RelaxationTier {
    CONSERVATIVE,
    DEFAULT,
    AGGRESSIVE,
}

// What an arm needs from a model to do anything its siblings do not. A curated pool builds an arm only on
// a model that offers all of them, and gives the slot to the next arm in its order.
@InternalKlauseApi
sealed interface ArmNeed {
    // A pure Boolean model, whose propagation and explanations stay Boolean.
    @InternalKlauseApi
    data object PureBoolean : ArmNeed

    // The arm steers by the objective, so on a satisfaction model it is a copy of its base arm.
    @InternalKlauseApi
    data object Objective : ArmNeed

    // A linear row to bound, ratchet or steer by, which a caller's score does not have.
    @InternalKlauseApi
    data object LinearObjective : ArmNeed

    @InternalKlauseApi
    data object BooleanObjective : ArmNeed

    @InternalKlauseApi
    data object ExtensionalSupports : ArmNeed

    // At least one continuous column, so continuous polish and manifold moves can act.
    @InternalKlauseApi
    data object RealColumns : ArmNeed

    // Some LP technique to enable at tier under the run's `--lp` ceiling; without one the arm is a copy
    // of the conflict-driven arm it is built on.
    @InternalKlauseApi
    data class Relaxation(val tier: RelaxationTier) : ArmNeed
}

// Each relaxation fact is computed at most once, and only when some arm asks for it.
@InternalKlauseApi
class ProblemFacts(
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
    private val relaxation: (RelaxationTier) -> Boolean,
) {
    private val relaxations = HashMap<RelaxationTier, Boolean>()

    val isLinearMip: Boolean
        get() = profile.problemClass != ProblemClass.Sat &&
            (integerLinear || mixedIntegerLinear || pseudoBooleanLinear) &&
            offers(ArmNeed.Relaxation(RelaxationTier.DEFAULT))

    fun offers(need: ArmNeed): Boolean = when (need) {
        ArmNeed.PureBoolean -> profile.problemClass == ProblemClass.Sat ||
            profile.problemClass == ProblemClass.PseudoBoolean
        ArmNeed.Objective -> profile.optimizing
        ArmNeed.LinearObjective -> linearObjective
        ArmNeed.BooleanObjective -> weightedClauses ||
            (booleanObjective && !((integerLinear || pseudoBooleanLinear) &&
                offers(ArmNeed.Relaxation(RelaxationTier.DEFAULT))))
        ArmNeed.ExtensionalSupports -> extensionalSupports && !profile.optimizing &&
            profile.problemClass == ProblemClass.FiniteCp
        ArmNeed.RealColumns -> realColumns
        is ArmNeed.Relaxation -> relaxations.getOrPut(need.tier) { relaxation(need.tier) }
    }

    fun offersAll(needs: Collection<ArmNeed>): Boolean = needs.all(::offers)

    fun eligibility(label: String, needs: Set<ArmNeed>): WorkerEligibility {
        val requirements = WorkerRequirements(
            WorkerFragment.FINITE,
            WorkerObjectiveView.CANONICAL,
            WorkerProofAuthority.CHECKED_TERMINALS,
            construction,
            needs.toSet(),
        )
        return WorkerEligibility(requirements, requirements.needs.filterNot(::offers).map { "missing:" + it }).also {
            observer?.invoke(label, it)
        }
    }

    @InternalKlauseApi
    companion object {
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

@InternalKlauseApi
val ProblemProfile.kind: Kind get() = if (optimizing) Kind.COP else Kind.CSP

@InternalKlauseApi
val BakedProblem.continuousMajority: Boolean
    get() = numRealVars.toLong() > numBoolVars.toLong() + numIntVars

@InternalKlauseApi
val Problem.binaryIntegers: Boolean
    get() = (0 until numIntVars).all {
        intBounds.hasLower(it) && intBounds.hasUpper(it) &&
            intBounds.lower(it) >= 0L && intBounds.upper(it) <= 1L
    }

@InternalKlauseApi
fun Problem.hasBinaryEqualityObjective(objective: LinearObjective?): Boolean {
    if (numBoolVars != 0 || numRealVars != 0 || numIntVars == 0 || objective == null) return false
    if (objective.boolWeightValues.any { it != 0L } || objective.realCoefficientValues.any { it != 0.0 } ||
        objective.intCoefficientValues.size > numIntVars ||
        objective.intCoefficientValues.none { it > 0L } || objective.intCoefficientValues.any { it < 0L }
    ) {
        return false
    }
    return factors.isNotEmpty() && factors.all { factor ->
        factor.hasLinearRows { row -> row.isLongUnconditional && row.isIntegerOnly && row.relation == LinearOp.EQ }
    }
}

@InternalKlauseApi
inline fun Factor.hasLinearRows(test: (LinearRow) -> Boolean): Boolean {
    val rows = (linearForm as? LinearForm.Conjunction)?.rows ?: return false
    return rows.isNotEmpty() && rows.all(test)
}
