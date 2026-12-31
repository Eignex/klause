package com.eignex.klause.solver.execution

import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.plan.ComponentIndices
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
            requireOwnership(descriptors, source.numFactors, "factor") { it.ownedFactors }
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
        requireOwnership(descriptors, source.numBoolVars, "Boolean") { it.ownedBooleans }
        requireOwnership(descriptors, source.numIntVars, "integer") { it.ownedIntegers }
        requireOwnership(descriptors, source.numRealVars, "real") { it.ownedReals }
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
        indices: (ExecutionComponentDescriptor) -> ComponentIndices,
    ) {
        var nonEmptyCount = 0
        var allContiguousInRange = true
        for (descriptor in descriptors) {
            val owned = indices(descriptor)
            if (owned.isEmpty()) continue
            nonEmptyCount++
            if (!owned.isContiguous || !owned.allInRange(size)) {
                allContiguousInRange = false
            }
        }
        if (allContiguousInRange && nonEmptyCount <= 1) return
        if (allContiguousInRange) {
            requireDisjointContiguousOwnership(descriptors, nonEmptyCount, kind, indices)
            return
        }
        val owned = if (size == 0) LongArray(0) else LongArray(((size - 1) ushr 6) + 1)
        for (descriptor in descriptors) {
            indices(descriptor).forEachValue { index ->
                require(index in 0 until size) { "$kind ownership is outside the source model" }
                val word = index ushr 6
                val bit = 1L shl (index and 63)
                require((owned[word] and bit) == 0L) { "a source $kind has multiple component owners" }
                owned[word] = owned[word] or bit
            }
        }
    }

    private inline fun requireDisjointContiguousOwnership(
        descriptors: List<ExecutionComponentDescriptor>,
        nonEmptyCount: Int,
        kind: String,
        indices: (ExecutionComponentDescriptor) -> ComponentIndices,
    ) {
        val ranges = LongArray(nonEmptyCount)
        var count = 0
        for (descriptor in descriptors) {
            val owned = indices(descriptor)
            if (owned.isEmpty()) continue
            ranges[count++] = (owned.rangeStart.toLong() shl 32) or (owned.rangeEndExclusive.toLong() and 0xFFFF_FFFFL)
        }
        ranges.sort()
        var prevEnd = ranges[0].toInt()
        for (index in 1 until count) {
            val start = (ranges[index] ushr 32).toInt()
            require(start >= prevEnd) { "a source $kind has multiple component owners" }
            prevEnd = ranges[index].toInt()
        }
    }
}
