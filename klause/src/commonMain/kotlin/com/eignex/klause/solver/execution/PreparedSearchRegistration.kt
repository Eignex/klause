package com.eignex.klause.solver.execution

import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.plan.ComponentResponsibility
import com.eignex.klause.solver.plan.ExecutionComponentDescriptor
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.validateComponentOwnership
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.solver.search.SearchSession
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

    init {
        // Two arithmetic components would each choose a point of their own for shared columns.
        require(arithmetic.size <= 1) { "a search takes at most one arithmetic component" }
        this.registrations.forEach { it.requireSource(source) }
        val descriptors = this.registrations.map { it.descriptor }
        if (prepared == null) {
            validateComponentOwnership(descriptors, source.numFactors, "factor") { it.ownedFactors }
            require(descriptors.all { descriptor ->
                descriptor.participatingFactors.allInRange(source.numFactors)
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
        validateComponentOwnership(descriptors, source.numBoolVars, "Boolean") { it.ownedBooleans }
        validateComponentOwnership(descriptors, source.numIntVars, "integer") { it.ownedIntegers }
        validateComponentOwnership(descriptors, source.numRealVars, "real") { it.ownedReals }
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
            val session = SearchComponentSet(components).session(
                maxChecks, cancellation, learnedDb, SearchAtomRegistry(boolCount),
            )
            val completions = arithmetic.flatMap { groups[it] }
            val hintsOwner = completions.singleOrNull()?.takeIf { source.numRealVars > 0 || source.numIntVars > 0 }
            return PlannedSearch(session, components, completions, resources, opening.hints(hintsOwner))
        } catch (failure: Throwable) {
            resources.closeAfter(failure)
            throw failure
        }
    }
}
