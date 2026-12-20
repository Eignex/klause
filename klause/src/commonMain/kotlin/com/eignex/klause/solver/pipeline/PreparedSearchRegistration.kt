package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.solver.result.HintIndexOutcome
import com.eignex.klause.solver.result.SmtStatsSink
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchCoordinateOwnership
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceCoordinateAgreement
import com.eignex.klause.solver.search.SourceCoordinateAgreementComponent
import com.eignex.klause.theory.qflra.ExactLiraSearchComponent
import com.eignex.klause.util.ExecutionControl

internal class SearchComponentOpening(
    val cancellation: ExecutionControl,
    val smtStats: SmtStatsSink?,
    val theorySolveStop: ExecutionControl?,
    private val resources: SearchInvocationResources,
) {
    private val proposals = ArrayList<SearchBranchProposal>()

    fun candidateHints(source: Problem, defaultComponent: SearchComponent? = null): SearchCandidateHints {
        var accounted = false
        try {
            val component = defaultComponent as? ExactLiraSearchComponent
            val direct = component?.partialPointHints(cancellation, defaultOpening = true)?.second?.also {
                component.useDefaultDisjunctionHints()
            }
            if (direct == null) {
                accounted = true
                smtStats?.hintUsage?.index(HintIndexOutcome.NO_PROVIDER)
            } else {
                accounted = true
            }
            return direct ?: SearchCandidateHints.None
        } finally {
            if (!accounted) smtStats?.hintUsage?.index(HintIndexOutcome.ABORTED)
        }
    }

    fun <T : AutoCloseable> own(resource: T): T = resources.own(resource)

    fun ownComponent(component: SearchComponent) = resources.ownComponent(component)

    fun registerBranchProposal(proposal: SearchBranchProposal) {
        check(proposal !in proposals) { "branch proposal already registered" }
        proposals += proposal
    }

    fun branchProposals(): List<SearchBranchProposal> = proposals.toList()
}

internal class PreparedSearchRegistration(
    private val source: Problem,
    val descriptor: ExecutionComponentDescriptor,
    private val factory: (SearchComponentOpening) -> List<SearchComponent>,
) {
    fun requireSource(model: Problem) {
        require(model === source) { "component registration belongs to a different source model" }
    }

    fun open(opening: SearchComponentOpening): List<SearchComponent> = factory(opening).toList().also { components ->
        components.forEach(opening::ownComponent)
    }
}

internal class PreparedSearchRegistrations(
    private val source: Problem,
    registrations: List<PreparedSearchRegistration>,
) {
    private val registrations = registrations.toList()
    private val boolCount = source.numBoolVars

    init {
        this.registrations.forEach { it.requireSource(source) }
        val descriptors = this.registrations.map { it.descriptor }
        requireOwnership(descriptors.flatMap { it.factorIndices }, source.factors.size, "factor")
        require(descriptors.flatMap { it.participatingFactorIndices }.all { it in source.factors.indices }) {
            "factor participation is outside the source model"
        }
        requireOwnership(descriptors.flatMap { it.booleanCoordinates }, source.numBoolVars, "Boolean")
        requireOwnership(descriptors.flatMap { it.integerCoordinates }, source.numIntVars, "integer")
        requireOwnership(descriptors.flatMap { it.realCoordinates }, source.numRealVars, "real")
    }

    @Suppress("TooGenericExceptionCaught") // Invocation cleanup preserves an arbitrary primary failure.
    fun open(
        maxChecks: Long,
        cancellation: ExecutionControl,
        learnedDb: SearchLearnedDbParams,
        smtStats: SmtStatsSink?,
        theorySolveStop: ExecutionControl?,
    ): PlannedSearch {
        val resources = SearchInvocationResources()
        val opening = SearchComponentOpening(cancellation, smtStats, theorySolveStop, resources)
        try {
            val groups = registrations.map { it.open(opening) }
            val components = groups.flatten()
            val arithmetic = registrations.indices.filter {
                registrations[it].descriptor.responsibility == ComponentResponsibility.COMPLETION
            }
            lateinit var session: SearchSession
            val installed = if (arithmetic.size > 1) {
                val participants = arithmetic.flatMap { groups[it].filterIsInstance<SourceCoordinateAgreement>() }
                val supported = arithmetic.all { index ->
                    groups[index].isNotEmpty() && groups[index].all { it is SourceCoordinateAgreement }
                }
                components + SourceCoordinateAgreementComponent(participants, { session.model() }, supported)
            } else components
            session = SearchComponentSet(installed, proposals = opening.branchProposals()).session(
                maxChecks, cancellation, learnedDb, SearchAtomRegistry(boolCount),
            )
            if (arithmetic.size > 1) {
                val owners = registrations.indices.flatMap { index ->
                    val descriptor = registrations[index].descriptor
                    val ownership = SearchCoordinateOwnership(descriptor.integerCoordinates, descriptor.realCoordinates)
                    groups[index].map { it to ownership }
                }.toMap()
                session.restrictCoordinateContributions(owners)
            }
            val cp = components.filterIsInstance<CpSearchComponent>().firstOrNull()
            val theory = arithmetic.firstOrNull()?.let { groups[it].firstOrNull() }
            return PlannedSearch(
                session,
                cp,
                theory,
                resources,
                opening.candidateHints(source, theory.takeIf {
                    arithmetic.size == 1 && (source.numRealVars > 0 || source.numIntVars > 0)
                }),
            )
        } catch (failure: Throwable) {
            resources.closeAfter(failure)
            throw failure
        }
    }

    private fun requireOwnership(indices: List<Int>, size: Int, kind: String) {
        require(indices.all { it in 0 until size }) { "$kind ownership is outside the source model" }
        require(indices.distinct().size == indices.size) { "a source $kind has multiple component owners" }
    }
}
