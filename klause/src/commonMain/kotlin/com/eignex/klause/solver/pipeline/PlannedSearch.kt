package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.result.SmtStatsSink
import com.eignex.klause.solver.search.CardinalitySearchComponent
import com.eignex.klause.solver.search.ClauseSearchComponent
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.theory.qflra.ExactLiraSearchComponent
import com.eignex.klause.theory.qflra.PreparedExactLiraComponentFactory
import com.eignex.klause.theory.qflra.prepareExactLiraSource
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.PrimaryWorkerStage
import com.eignex.klause.util.measurePrimaryWorkerCost
import com.eignex.klause.util.reserveWork

/** Components and session built from a [ComponentPlan]. */
class PlannedSearch internal constructor(
    /** Shared search session. */
    val session: SearchSession,
    /** Finite-domain participant, if selected. */
    val cp: CpSearchComponent?,
    /** Theory participant, if selected. */
    val theory: SearchComponent?,
    private val resources: SearchInvocationResources,
    private val openedCandidateHints: SearchCandidateHints = SearchCandidateHints.None,
) : AutoCloseable {
    internal val candidateHints: SearchCandidateHints
        get() = if ((theory as? ExactLiraSearchComponent)?.defaultPointHintsRetired == true)
            SearchCandidateHints.None else openedCandidateHints

    override fun close() = resources.close()

    internal fun closeAfter(failure: Throwable?) = resources.closeAfter(failure)
}

/** Builds the selected search components. */
fun ComponentPlan.search(
    spec: Problem,
    cpDomains: Map<Int, IntDomain>,
    maxChecks: Long = Long.MAX_VALUE,
    cancellation: ExecutionControl = ExecutionControl.Never,
    learnedDb: SearchLearnedDbParams = SearchLearnedDbParams(),
): PlannedSearch = search(spec, cpDomains, maxChecks, cancellation, learnedDb, null)

internal fun ComponentPlan.search(
    spec: Problem,
    cpDomains: Map<Int, IntDomain>,
    maxChecks: Long,
    cancellation: ExecutionControl,
    learnedDb: SearchLearnedDbParams,
    smtStats: SmtStatsSink?,
    theorySolveStop: ExecutionControl? = null,
    openHintFlips: Long? = null,
): PlannedSearch {
    val prepared = measurePrimaryWorkerCost(PrimaryWorkerStage.SEARCH_COMPONENT_LAYOUT) {
        PreparedSearchComponents(this, spec, cpDomains)
    }
    return prepared.open(maxChecks, cancellation, learnedDb, smtStats, theorySolveStop, openHintFlips)
}

internal class PreparedSearchComponents(
    private val plan: ComponentPlan,
    spec: Problem,
    cpDomains: Map<Int, IntDomain>,
) {
    private val fragment = plan.encodedTheoryFragment(spec) ?: plan.theoryFragment(spec)
    private val projection = if (plan.hasCpComponent) plan.cpProjection(spec, cpDomains) else null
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
        val descriptors = spec.preparedWithComponents(plan).components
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
    private val opening = PreparedSearchRegistrations(spec, selectedRegistrations)

    val registrations: List<PreparedSearchRegistration> get() = selectedRegistrations.toList()

    fun prepareSource(stop: ExecutionControl): Boolean {
        if (sourcePrepared) return true
        if (plan.theoryPipeline == ProblemPipeline.EXACT_LRA || plan.theoryPipeline == ProblemPipeline.EXACT_LIRA) {
            val meter = WorkMeter { units ->
                preparationWork += units
                stop.charge(units)
            }
            val preparationStop = object : ExecutionControl() {
                override fun isCancelled(): Boolean = stop()
                override fun deadline() = stop.deadline()
                override val accounting: WorkMeter get() = meter
                override val admission get() = stop.admission?.let { parent ->
                    object : ArithmeticWorkSource {
                        override val quotaOwner get() = parent.quotaOwner
                        override val quotaRemaining get() = parent.quotaRemaining
                        override val quotaAvailable get() = parent.quotaAvailable
                        override val metered get() = parent.metered
                        override val exhausted get() = parent.exhausted
                        override fun reserve(maximum: Int) = reserveWork(maximum, emptyList(), parent) {
                            preparationWork += it
                        }
                    }
                }
            }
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
        openHintFlips: Long? = null,
    ): PlannedSearch = opening.open(maxChecks, cancellation, learnedDb, smtStats, theorySolveStop, openHintFlips)
}
