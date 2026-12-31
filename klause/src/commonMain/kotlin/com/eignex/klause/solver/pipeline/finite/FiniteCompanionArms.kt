package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.portfolio.CompanionRole
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LINEAR_MIP_COP_DEFAULT_ARMS
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.WorkerConstructionCost
import com.eignex.klause.portfolio.WorkerEligibility
import com.eignex.klause.portfolio.WorkerFragment
import com.eignex.klause.portfolio.WorkerObjectiveView
import com.eignex.klause.portfolio.WorkerProofAuthority
import com.eignex.klause.portfolio.WorkerRequirements
import com.eignex.klause.portfolio.binaryIntegers
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.neighborhood.COMPANION_SLICE_WORK
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.linearAuthorityContext
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.autoArms
import com.eignex.klause.util.ExecutionControl
import kotlin.time.TimeSource

internal class FiniteNumericalOptions(
    val params: TheoryParams = TheoryParams(),
    val numericalRepairCheck: ((Sample, ExecutionControl) -> Boolean)? = null,
)

internal fun FiniteNumericalOptions.eligibility(
    problem: BakedProblem,
    scenario: PortfolioScenario,
    objective: LinearObjective?,
): WorkerEligibility {
    val repairOnly = numericalRepairCheck != null
    val columns = problem.numIntVars.toLong() + problem.numRealVars
    val cost = WorkerConstructionCost(
        if (repairOnly) columns + problem.numBoolVars else columns, problem.factors.size,
        lpWorkLimit = if (repairOnly) params.sourceLpWorkLimit else params.sourceLpWorkLimit / 2,
        allocationLimit = if (repairOnly) params.sourceLpAllocationLimit else params.sourceLpAllocationLimit / 2,
        activeMillis = scenario.companionActiveMillis,
        sliceMillis = if (repairOnly) COMPANION_DEFAULT_SLICE_LIMIT.inWholeMilliseconds else
            FINITE_NUMERICAL_COMPANION_SLICE_MS,
        sliceWork = COMPANION_SLICE_WORK,
        maxColumns = if (repairOnly) null else FINITE_NUMERICAL_COMPANION_MAX_COLUMNS,
        maxFactors = if (repairOnly) null else FINITE_NUMERICAL_COMPANION_MAX_FACTORS,
    )
    val requirements = WorkerRequirements(
        if (repairOnly) WorkerFragment.AFFINE_MIXED else WorkerFragment.AFFINE_BINARY_MIXED,
        WorkerObjectiveView.CANONICAL,
        if (repairOnly) WorkerProofAuthority.WITNESS_ONLY else WorkerProofAuthority.CHECKED_TERMINALS, cost,
    )
    val declines = buildList {
        if (scenario.kind != Kind.COP || objective == null) add("canonical-objective-required")
        if (scenario.engine != EngineMix.MIXED) add("mixed-pool-required")
        val automatic = scenario.arms == autoArms(scenario.cores) ||
            (scenario.cores == 1 && scenario.arms == LINEAR_MIP_COP_DEFAULT_ARMS)
        if (scenario.explicitArms || !automatic || scenario.customArms) add("explicit-finite-recipe")
        if (repairOnly) {
            if (problem.numIntVars + problem.numBoolVars == 0 || problem.numRealVars == 0) {
                add("integer-continuous-fragment-required")
            }
            // The LP has no row for any other relation, so its completions would ignore the constraint.
            if (problem.factors.any { !it.statesLinearRows }) add("linear-rows-required")
        } else {
            if (problem.numIntVars == 0 || problem.numRealVars == 0 || problem.numBoolVars != 0) {
                add("integer-continuous-fragment-required")
            }
            if (!problem.binaryIntegers) add("binary-integers-required")
            if (columns <= FINITE_NUMERICAL_COMPANION_MAX_COLUMNS && (0 until problem.numIntVars).any {
                    !problem.intBounds.hasLower(it) || !problem.intBounds.hasUpper(it)
                }) {
                add("finite-integer-bounds-required")
            }
            if (columns > FINITE_NUMERICAL_COMPANION_MAX_COLUMNS ||
                cost.factors > FINITE_NUMERICAL_COMPANION_MAX_FACTORS
            ) {
                add("construction-size-limit")
            }
        }
        if (!scenario.lpCeiling.resolved(LpTechnique.BOUNDING)) add("lp-bounding-disabled")
        if (scenario.diagnosticWorkLimit != null) add("numerical-work-schedule-unsupported")
    }
    return WorkerEligibility(requirements, declines)
}

private val Factor.statesLinearRows: Boolean
    get() = when (val form = if (this is Linear && isImplied) guardedForm else linearForm) {
        is LinearForm.Conjunction, is LinearForm.Disjunction -> form.rows.isNotEmpty()
        is LinearForm.Relaxation, null -> false
    }

internal class FiniteCompanionArms(
    val companions: FiniteNumericalCompanions? = null,
    val elapsedNanos: Long? = null,
) {
    private val traversal = companions?.takeIf { it.hasTraversal }
    val incumbents get() = companions?.incumbents
    val guidanceIncumbents get() = traversal?.incumbents
    val finiteSeedOffset: Int get() = if (traversal == null) 0 else 1

    val preparationStages: Map<String, Long> get() = elapsedNanos?.let {
        mapOf("finiteCompanionPreparationAttempts" to 1L,
            "finiteCompanionPreparationNs" to it,
            "finiteCompanionPreparationReady" to if (companions != null) 1L else 0L,
            "finiteCompanionPreparationUnavailable" to if (companions == null) 1L else 0L)
    }.orEmpty()

    val objectiveBound: (() -> SourceEvidence?)? get() = traversal?.let { { it.objectiveBound } }

    // The numerical arm first, joint repair after the finite workers.
    fun arrange(plan: PreparedSourcePlan, finite: List<PortfolioArmFactory>): List<PortfolioArmFactory> {
        val additional = companions?.factories(plan, finite.size) ?: return finite
        return additional.take(finiteSeedOffset) + finite + additional.drop(finiteSeedOffset)
    }

    // Joint repair keeps 30% of scheduled search time before the first incumbent.
    fun reserve(workers: List<PortfolioWorker>, finite: DoubleArray): DoubleArray {
        if (companions == null) return finite
        val repair = workers.indexOfFirst { it.companionRole == CompanionRole.JointRepair }
        if (repair < 0) return finite
        val shares = if (finite.isEmpty()) DoubleArray(workers.size) else finite
        shares[repair] = 0.3
        return shares
    }

    // The numerical arm gets three initial turns.
    fun probeWeights(workers: List<PortfolioWorker>): IntArray? = if (traversal == null) null
    else IntArray(workers.size) { arm ->
        if (workers[arm].companionRole == CompanionRole.NumericalTraversal) 3 else 1
    }

    companion object {
        const val NUMERICAL_TRAVERSAL = "numerical/finite-companion"
        const val JOINT_REPAIR = "alns/finite-joint-companion"

        fun assemble(
            problem: BakedProblem,
            scenario: PortfolioScenario,
            objective: LinearObjective?,
            options: FiniteNumericalOptions?,
            cancellation: ExecutionControl,
            onEvent: ((String, SearchEvent) -> Unit)? = null,
            tuning: EngineTuning = EngineTuning.DEFAULT,
            clock: TimeSource = TimeSource.Monotonic,
        ): FiniteCompanionArms {
            if (options == null) return FiniteCompanionArms()
            val eligibility = options.eligibility(problem, scenario, objective)
            val requirements = eligibility.requirements
            val paired = options.numericalRepairCheck == null
            val started = if (paired && eligibility.admitted) clock.markNow() else null
            val context = started?.let {
                problem.linearAuthorityContext(requireNotNull(objective), ObjectiveSense.MINIMIZE, cancellation,
                    numericalIndicators = true)
            }
            val companions = if (eligibility.admitted && (!paired || context != null)) {
                FiniteNumericalCompanions(problem, requireNotNull(objective), context, options, cancellation,
                    requirements.construction, scenario, tuning, onEvent?.takeIf { scenario.reportPortfolioProgress })
            } else null
            val elapsed = started?.elapsedNow()?.inWholeNanoseconds
            val declines = if (started != null && context == null) listOf("complete-affine-capture-unavailable")
            else eligibility.declines
            fun report(label: String, needs: WorkerRequirements) {
                onEvent?.invoke("portfolio", SearchEvent.WorkerAdmission(label, declines.isEmpty(),
                    needs.toString(), declines, selected = declines.isEmpty()))
            }
            if (paired) report(NUMERICAL_TRAVERSAL, requirements)
            report(JOINT_REPAIR, if (!paired) requirements else requirements.copy(
                authority = WorkerProofAuthority.WITNESS_ONLY,
                construction = requirements.construction.copy(
                    sliceMillis = COMPANION_DEFAULT_SLICE_LIMIT.inWholeMilliseconds),
            ))
            return FiniteCompanionArms(companions, elapsed)
        }
    }
}
