package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.nativePropagation
import com.eignex.klause.solver.execution.PlannedSearch
import com.eignex.klause.solver.execution.PreparedSearchRegistration
import com.eignex.klause.solver.execution.PreparedSearchRegistrations
import com.eignex.klause.solver.execution.SearchComponentOpening
import com.eignex.klause.solver.plan.ComponentPlan
import com.eignex.klause.solver.plan.ComponentResponsibility
import com.eignex.klause.solver.plan.CpProblemProjection
import com.eignex.klause.solver.plan.ExecutionComponentDescriptor
import com.eignex.klause.solver.plan.FactorOwner
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.search.CardinalitySearchComponent
import com.eignex.klause.solver.search.ClauseSearchComponent
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.stats.SmtStatsSink
import com.eignex.klause.theory.qflra.ExactLiraSearchComponent
import com.eignex.klause.theory.qflra.PreparedExactLiraComponentFactory
import com.eignex.klause.theory.qflra.prepareExactLiraSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.countingAdmitted

internal val PlannedSearch.cp: CpSearchComponent? get() = components.filterIsInstance<CpSearchComponent>().firstOrNull()
internal val PlannedSearch.theory: SearchComponent? get() = completions.singleOrNull()
internal val PlannedSearch.candidateHints: SearchCandidateHints
    get() = if ((theory as? ExactLiraSearchComponent)?.defaultPointHintsRetired == true)
        SearchCandidateHints.None else openedCandidateHints

internal fun SearchComponentOpening.candidateHints(defaultComponent: SearchComponent? = null): SearchCandidateHints {
    var accounted = false
    try {
        val component = defaultComponent as? ExactLiraSearchComponent
        val direct = component?.partialPointHints(cancellation, defaultOpening = true)?.second?.also {
            component.useDefaultDisjunctionHints()
        }
        accounted = true
        if (direct == null) smtStats?.hintUsage?.providerMissing()
        return direct ?: SearchCandidateHints.None
    } finally {
        if (!accounted) smtStats?.hintUsage?.indexAborted()
    }
}

internal fun ComponentPlan.search(
    spec: Problem,
    cpDomains: Map<Int, IntDomain>,
    maxChecks: Long = Long.MAX_VALUE,
    cancellation: ExecutionControl = ExecutionControl.Never,
    learnedDb: SearchLearnedDbParams = SearchLearnedDbParams(),
    smtStats: SmtStatsSink? = null,
    theorySolveStop: ExecutionControl? = null,
): PlannedSearch = PreparedSearchComponents(this, spec, cpDomains).open(
    maxChecks, cancellation, learnedDb, smtStats, theorySolveStop,
)

internal class PreparedSearchComponents private constructor(
    prepared: PreparedSourcePlan,
    private val projection: CpProblemProjection?,
) {
    constructor(prepared: PreparedSourcePlan, cpDomains: Map<Int, IntDomain>) :
        this(prepared, prepared.finiteProjection(cpDomains, ExecutionControl.Never))

    constructor(plan: ComponentPlan, spec: Problem, cpDomains: Map<Int, IntDomain>) :
        this(spec.preparedWithComponents(plan), cpDomains)

    private val spec = requireNotNull(prepared.model)
    private val plan = requireNotNull(prepared.componentPlan)
    private val fragment = plan.composedTheoryFragment(spec)
    private val propagation = projection?.takeIf { it.problem.factorProjections?.nativePropagation != false }
        ?.let { PropagationProblem(it.problem) }
    private var exactSource: PreparedExactLiraComponentFactory? = null
    var preparationWork: Long = 0
        private set
    var sourcePrepared: Boolean = false
        private set

    private val clauses = spec.factors.indices.filter { plan.factorOwner(it) == FactorOwner.SHARED }
        .mapNotNull { spec.factors[it] as? Clause }

    // CP owns its projected cardinalities; a second component would enforce them twice.
    private val cardinalities = spec.factors.indices
        .filter { plan.factorOwner(it) != FactorOwner.CP }
        .mapNotNull { spec.factors[it] as? Cardinality }

    private val selectedRegistrations = run {
        val descriptors = prepared.components
        val selected = ArrayList<PreparedSearchRegistration>(3)
        if (projection != null) {
            val descriptor = descriptors.first { it.responsibility == ComponentResponsibility.FINITE }
            selected += PreparedSearchRegistration(spec, descriptor) { opening ->
                val cp = CpSearchComponent(
                    PropagationSession(propagation ?: PropagationProblem(projection.problem), opening.cancellation),
                    IntArray(projection.problem.numIntVars) { local -> projection.sourceId(local) },
                )
                if (plan.hasTheoryComponent) {
                    val factors = spec.factors.indices.filter { plan.factorOwner(it) == FactorOwner.CP }
                    cp.useEnforcingPeers(factors.indices.filter { plan.factorEncoded(factors[it]) }.toSet())
                }
                opening.ownComponent(cp)
                cp.rebase()
                listOf(cp)
            }
        }
        val boolean = descriptors.firstOrNull { it.responsibility == ComponentResponsibility.BOOLEAN }
            ?: ExecutionComponentDescriptor("boolean", ComponentResponsibility.BOOLEAN, emptyList(),
                emptyList(), emptyList())
        selected += PreparedSearchRegistration(spec, boolean) {
            listOf(ClauseSearchComponent(clauses)) + if (cardinalities.isEmpty()) emptyList()
            else listOf(CardinalitySearchComponent(cardinalities))
        }
        plan.theoryComponentFactory(fragment) { exactSource }?.let { factory ->
            val descriptor = descriptors.firstOrNull { it.responsibility == ComponentResponsibility.COMPLETION }
                ?: ExecutionComponentDescriptor("arithmetic", ComponentResponsibility.COMPLETION,
                    emptyList(), emptyList(), emptyList())
            selected += PreparedSearchRegistration(spec, descriptor, factory)
        }
        selected.toList()
    }
    private val opening = PreparedSearchRegistrations(spec, selectedRegistrations, prepared)

    val registrations: List<PreparedSearchRegistration> get() = selectedRegistrations.toList()

    fun prepareSource(stop: ExecutionControl): Boolean {
        if (sourcePrepared) return true
        if (plan.theoryPipeline == ProblemPipeline.EXACT_LRA || plan.theoryPipeline == ProblemPipeline.EXACT_LIRA) {
            val preparationStop = stop.countingAdmitted { preparationWork += it }
            exactSource = prepareExactLiraSource(fragment, preparationStop) ?: return false
        }
        sourcePrepared = true
        return true
    }

    fun open(
        maxChecks: Long = Long.MAX_VALUE,
        cancellation: ExecutionControl = ExecutionControl.Never,
        learnedDb: SearchLearnedDbParams = SearchLearnedDbParams(),
        smtStats: SmtStatsSink? = null,
        theorySolveStop: ExecutionControl? = null,
    ): PlannedSearch = opening.open(maxChecks, cancellation, learnedDb, smtStats, theorySolveStop) {
        candidateHints(it)
    }

    companion object {
        // Null once [stop] fires, which the root propagation of the finite part asks.
        fun within(
            prepared: PreparedSourcePlan,
            cpDomains: Map<Int, IntDomain>,
            stop: ExecutionControl,
        ): PreparedSearchComponents? {
            val projection = prepared.finiteProjection(cpDomains, stop)
            return if (stop()) null else PreparedSearchComponents(prepared, projection)
        }
    }
}

// Null for a plan without a finite component, and once [stop] fires.
private fun PreparedSourcePlan.finiteProjection(
    cpDomains: Map<Int, IntDomain>,
    stop: ExecutionControl,
): CpProblemProjection? = requireNotNull(componentPlan).takeIf { it.hasCpComponent }
    ?.cpProjection(requireNotNull(model), cpDomains, stop)
