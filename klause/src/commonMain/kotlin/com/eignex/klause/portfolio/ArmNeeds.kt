package com.eignex.klause.portfolio

import com.eignex.klause.factor.symmetry.SymmetryHandling
import com.eignex.klause.factor.table.Table
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.bounding.PortfolioLpSupport
import com.eignex.klause.lp.bounding.SparseSourceRowOverlap
import com.eignex.klause.meta.coreguided.CoreGuidedSearch
import com.eignex.klause.presolve.binaryChannelLiteral
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.difference.DifferenceSystem
import com.eignex.klause.solver.ProblemClass
import com.eignex.klause.solver.ProblemProfile
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.time.TimeSource

// What an arm needs from a model to do anything its siblings do not. A curated pool builds an arm only on
// a model that offers all of them, and gives the slot to the next arm in its order.
internal sealed interface ArmNeed {
    // A pure clausal model, whose propagation and explanations stay Boolean.
    data object Clausal : ArmNeed

    // The arm steers by the objective, so on a satisfaction model it is a copy of its base arm.
    data object Objective : ArmNeed

    data object BooleanObjective : ArmNeed

    data object ExtensionalSupports : ArmNeed

    // Some LP technique to enable at emphasis under the run's `--lp` ceiling; without one the arm is a copy
    // of the conflict-driven arm it is built on.
    data class Relaxation(val emphasis: LpEmphasis, val requiresDenseBounding: Boolean = false) : ArmNeed
}

// Each relaxation fact is computed at most once, and only when some arm asks for it.
internal class ProblemFacts(
    val profile: ProblemProfile,
    val binaryIntegers: Boolean = false,
    val continuousObjective: Boolean = false,
    val integerLinear: Boolean = false,
    val booleanObjective: Boolean = false,
    val binaryEqualityObjective: Boolean = false,
    val extensionalSupports: Boolean = false,
    val construction: WorkerConstructionCost = WorkerConstructionCost(0, 0),
    val defaultSparseCeiling: LpConfig? = null,
    val sparseDefaultScreen: SparseDefaultScreen? = null,
    private val observer: ((String, WorkerEligibility) -> Unit)? = null,
    private val relaxation: (LpEmphasis) -> PortfolioLpSupport,
) {
    private val relaxations = HashMap<LpEmphasis, PortfolioLpSupport>()

    fun offers(need: ArmNeed): Boolean = when (need) {
        ArmNeed.Clausal -> profile.problemClass == ProblemClass.Sat
        ArmNeed.Objective -> profile.optimizing
        ArmNeed.BooleanObjective -> booleanObjective
        ArmNeed.ExtensionalSupports -> extensionalSupports && !profile.optimizing &&
            profile.problemClass == ProblemClass.FiniteCp
        is ArmNeed.Relaxation -> when (relaxations.getOrPut(need.emphasis) { relaxation(need.emphasis) }) {
            PortfolioLpSupport.NONE -> false
            PortfolioLpSupport.DENSE_BOUNDING -> true
            PortfolioLpSupport.OTHER -> !need.requiresDenseBounding
        }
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
            inspectSparseSourceRows: Boolean = false,
            observer: ((String, WorkerEligibility) -> Unit)? = null,
        ): ProblemFacts {
            val binary = problem.binaryIntegers
            val binarySource = objective?.binaryIntegerSource
            val binaryView = binarySource != null
            val binaryEquality = (binary && problem.hasBinaryEqualityObjective(objective)) || binarySource?.let {
                it.problem.binaryIntegers && it.problem.hasBinaryEqualityObjective(it.objective)
            } == true
            val continuous = objective?.realCoefficientValues?.any { it != 0.0 } == true
            val sparseRows = if (inspectSparseSourceRows) SparseSourceRowOverlap(problem.factors.size) else null
            val screenStart = sparseRows?.let { TimeSource.Monotonic.markNow() }
            val integerLinear = problem.factors.any { it !is SymmetryHandling } && problem.factors.all {
                sparseRows?.include(it)
                if (it is SymmetryHandling || (binaryView && it is DifferenceSystem)) return@all true
                if (binaryView && it.binaryChannelLiteral() != Lit.NONE) {
                    val domain = problem.rootIntDomain(it.intVars.single())
                    if (domain.min >= 0L && domain.max <= 1L) return@all true
                }
                val form = it.linearForm as? LinearForm.Conjunction ?: return@all false
                form.rows.isNotEmpty() && form.rows.all { row ->
                    row.isLongUnconditional && (row.isIntegerOnly || binaryView)
                }
            }
            val defaultSparseCeiling = if (integerLinear && sparseRows?.permitsDefault == true) {
                lpCeiling.withDefaultSparseAdmission()
            } else null
            return ProblemFacts(
                profile,
                construction = WorkerConstructionCost(problem.numBoolVars.toLong() + problem.numIntVars +
                    problem.numRealVars, problem.factors.size),
                defaultSparseCeiling = defaultSparseCeiling,
                sparseDefaultScreen = sparseRows?.let {
                    SparseDefaultScreen(problem.factors.size, it.inspectedRows, defaultSparseCeiling != null,
                        checkNotNull(screenStart).elapsedNow().inWholeNanoseconds)
                },
                observer = observer,
                binaryIntegers = binary,
                binaryEqualityObjective = binaryEquality,
                continuousObjective = continuous,
                integerLinear = integerLinear,
                booleanObjective = objective?.let {
                    CoreGuidedSearch.eligible(problem, it) &&
                        it.boolWeightValues.any { weight -> weight != 0L }
                } == true,
                extensionalSupports = profile.problemClass == ProblemClass.FiniteCp && !profile.optimizing &&
                    problem.factors.any { factor ->
                        factor is Table && factor.hi == null && factor.arity in 2..32 && factor.numTuples <= 65_536 &&
                            factor.xs.all { problem.rootIntDomain(it).spanOrNull(32L) != null }
                    },
                relaxation = { emphasis ->
                    LpAutoConfig.portfolioLpSupport(
                        problem, LpConfig(emphasis).cappedUnder(defaultSparseCeiling ?: lpCeiling), objective,
                    )
                },
            )
        }

        // Facts for composing without a model; every relaxation is offered.
        fun assumed(kind: Kind, problemClass: ProblemClass = ProblemClass.FiniteCp): ProblemFacts =
            ProblemFacts(ProblemProfile(problemClass, kind == Kind.COP, wide = false, scheduling = false)) {
                PortfolioLpSupport.DENSE_BOUNDING
            }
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
        val form = factor.linearForm as? LinearForm.Conjunction ?: return@all false
        form.rows.isNotEmpty() && form.rows.all { row ->
            row.isLongUnconditional && row.isIntegerOnly && row.relation == LinearOp.EQ
        }
    }
}
