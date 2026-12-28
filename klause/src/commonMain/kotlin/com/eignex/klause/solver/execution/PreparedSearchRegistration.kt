package com.eignex.klause.solver.execution

import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.plan.ComponentResponsibility
import com.eignex.klause.solver.plan.ExecutionComponentDescriptor
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchCoordinateOwnership
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SourceCoordinateAgreement
import com.eignex.klause.solver.search.SourceCoordinateAgreementComponent
import com.eignex.klause.stats.SmtStatsSink
import com.eignex.klause.util.ExecutionControl

internal class SearchComponentOpening(
    val cancellation: ExecutionControl,
    val smtStats: SmtStatsSink?,
    val theorySolveStop: ExecutionControl?,
    private val resources: SearchInvocationResources,
) {
    fun <T : AutoCloseable> own(resource: T): T = resources.own(resource)

    fun ownComponent(component: SearchComponent) = resources.ownComponent(component)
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

internal class PlannedSearch(
    val session: SearchSession,
    val components: List<SearchComponent>,
    val completions: List<SearchComponent>,
    private val resources: SearchInvocationResources,
    val openedCandidateHints: SearchCandidateHints = SearchCandidateHints.None,
) : AutoCloseable {
    override fun close() = resources.close()

    fun closeAfter(failure: Throwable?) = resources.closeAfter(failure)
}

internal class PreparedSearchRegistrations(
    private val source: Problem,
    registrations: List<PreparedSearchRegistration>,
    prepared: PreparedSourcePlan? = null,
) {
    private val registrations = registrations.toList()
    private val boolCount = source.numBoolVars
    private val arithmetic = this.registrations.indices.filter {
        this.registrations[it].descriptor.responsibility == ComponentResponsibility.COMPLETION
    }
    private val ownership: List<SearchCoordinateOwnership>

    init {
        this.registrations.forEach { it.requireSource(source) }
        val descriptors = this.registrations.map { it.descriptor }
        if (prepared == null) {
            requireOwnership(descriptors, source.numFactors, "factor") { it.factorIndices }
            require(descriptors.all { descriptor ->
                descriptor.participatingFactorIndices.all { it in source.factors.indices }
            }) { "factor participation is outside the source model" }
        } else {
            require(prepared.model === source) { "prepared search belongs to a different source model" }
            // The plan already checked every factor. Bind its actual owners, including peers that
            // participate without owning a factor. Empty helpers carry no source responsibility.
            val required = prepared.components.filter { it.hasSourceRole }.toSet()
            val bound = descriptors.filter { it.hasSourceRole }
            require(bound.size == required.size && bound.toSet() == required) {
                "search registrations must match the prepared component owners"
            }
        }
        requireOwnership(descriptors, source.numBoolVars, "Boolean") { it.booleanCoordinates }
        requireOwnership(descriptors, source.numIntVars, "integer") { it.integerCoordinates }
        requireOwnership(descriptors, source.numRealVars, "real") { it.realCoordinates }
        ownership = if (arithmetic.size > 1) descriptors.map {
            SearchCoordinateOwnership(it.integerCoordinates, it.realCoordinates)
        } else emptyList()
    }

    private val ExecutionComponentDescriptor.hasSourceRole: Boolean get() =
        factorIndices.isNotEmpty() || participatingFactorIndices.isNotEmpty() || booleanCoordinates.isNotEmpty() ||
            integerCoordinates.isNotEmpty() || realCoordinates.isNotEmpty()

    @Suppress("TooGenericExceptionCaught") // Invocation cleanup preserves an arbitrary primary failure.
    fun open(
        maxChecks: Long,
        cancellation: ExecutionControl,
        learnedDb: SearchLearnedDbParams,
        smtStats: SmtStatsSink?,
        theorySolveStop: ExecutionControl?,
        hints: SearchComponentOpening.(SearchComponent?) -> SearchCandidateHints = { SearchCandidateHints.None },
    ): PlannedSearch {
        val resources = SearchInvocationResources()
        val opening = SearchComponentOpening(cancellation, smtStats, theorySolveStop, resources)
        try {
            val groups = registrations.map { it.open(opening) }
            val components = groups.flatten()
            lateinit var session: SearchSession
            val installed = if (arithmetic.size > 1) {
                val participants = arithmetic.flatMap { groups[it].filterIsInstance<SourceCoordinateAgreement>() }
                val supported = arithmetic.all { index ->
                    groups[index].isNotEmpty() && groups[index].all { it is SourceCoordinateAgreement }
                }
                components + SourceCoordinateAgreementComponent(participants, { session.model() }, supported)
            } else components
            session = SearchComponentSet(installed).session(
                maxChecks, cancellation, learnedDb, SearchAtomRegistry(boolCount),
            )
            if (arithmetic.size > 1) {
                val owners = registrations.indices.flatMap { index ->
                    groups[index].map { it to ownership[index] }
                }.toMap()
                session.restrictCoordinateContributions(owners)
            }
            val completions = arithmetic.flatMap { groups[it] }
            val hintsOwner = completions.singleOrNull()?.takeIf {
                arithmetic.size == 1 && (source.numRealVars > 0 || source.numIntVars > 0)
            }
            return PlannedSearch(session, components, completions, resources, opening.hints(hintsOwner))
        } catch (failure: Throwable) {
            resources.closeAfter(failure)
            throw failure
        }
    }

    private inline fun requireOwnership(
        descriptors: List<ExecutionComponentDescriptor>,
        size: Int,
        kind: String,
        indices: (ExecutionComponentDescriptor) -> List<Int>,
    ) {
        val owned = BooleanArray(size)
        for (descriptor in descriptors) {
            for (index in indices(descriptor)) {
                require(index in owned.indices) { "$kind ownership is outside the source model" }
                require(!owned[index]) { "a source $kind has multiple component owners" }
                owned[index] = true
            }
        }
    }
}
