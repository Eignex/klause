package com.eignex.klause.solver.search

import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.storage.forEachValueSlot
import com.eignex.util.collections.storage.primitiveCapacityBytes
import com.eignex.util.collections.storage.referenceCapacity
import com.eignex.util.collections.storage.valueStorageIdentity

internal class SearchTrail {
    private val decisions = ArrayList<SearchDecision>()

    // Packed as (trailOrdinal << 32) | (decisionLevel << 1) | value; negative marks unassigned.
    private var denseBoolAssignments = EMPTY_LONG_ARRAY
    private var sparseBoolAssignments: MutableIntLongMap? = null
    private var boolReasons = MutableIntObjectMap<SearchExplanation>()
    private val publisherTable = ArrayList<SearchComponent>(4)
    private var denseBoolPublishers = EMPTY_BYTE_ARRAY
    private var sparseBoolPublishers: MutableIntObjectMap<SearchComponent>? = null
    private val intFacts = MutableIntObjectMap<IntFact>()
    private val priorIntFactsAtLevel = ArrayList<MutableIntObjectMap<IntFact?>?>().apply { add(null) }
    private var intFactEntries = 0
    val pendingAssertions = SearchAssertionQueue()
    val boolTrail = IntArrayList()
    internal var ownershipRevision: Long = 0L
        private set
    private val trailStartAtLevel = IntArrayList().apply { add(0) }
    private val premiseIdentity = Any()
    private var premiseSerial = 0L
    private val premiseLevelStamps = LongArrayList().apply { add(++premiseSerial) }
    val decisionLevel: Int get() = decisions.size
    fun decisionPrefix(root: Int): List<SearchDecision> = decisions.subList(root, decisions.size).toList()

    internal class PremisePrefix(
        val owner: Any,
        val level: Int,
        val stamp: Long,
        val pins: Int,
        val serial: Long,
    )

    fun premisePrefix(): PremisePrefix =
        PremisePrefix(
            premiseIdentity, decisionLevel, premiseLevelStamps[decisionLevel], boolTrail.size, ++premiseSerial,
        )

    fun retains(prefix: PremisePrefix): Boolean =
        prefix.owner === premiseIdentity && prefix.level <= decisionLevel &&
            premiseLevelStamps[prefix.level] == prefix.stamp && boolTrail.size >= prefix.pins

    fun canCiteFrom(prefix: PremisePrefix, literal: Int): Boolean {
        val packed = packedAssignment(literal ushr 1)
        return packed >= 0L && (packed ushr 32).toInt() < prefix.pins
    }

    val rootFixedCount: Int get() = levelEnd(0)
    val booleanCount: Int get() = boolTrail.size

    // One entry per Boolean assignment and per integer variable whose facts changed at a level, the trail a
    // restart policy compares against its recent average.
    val size: Int get() = boolTrail.size + intFactEntries

    fun rawBoolValue(variable: Int): Int {
        val packed = packedAssignment(variable)
        return if (packed < 0L) -1 else (packed and 1L).toInt()
    }

    fun trailPosition(variable: Int): Int {
        val packed = packedAssignment(variable)
        return if (packed < 0L) -1 else (packed ushr 32).toInt()
    }

    fun levelStart(level: Int): Int = trailStartAtLevel[level]

    fun levelEnd(level: Int): Int = if (level < decisionLevel) trailStartAtLevel[level + 1] else boolTrail.size

    fun contributeModel(model: SearchModel) {
        for (position in 0 until boolTrail.size) {
            val literal = boolTrail[position]
            model.contribute(SearchBoolValue(literal ushr 1), (literal and 1) == 0)
        }
    }

    fun boolValue(variable: Int): Boolean? = when (rawBoolValue(variable)) {
        0 -> false
        1 -> true
        else -> null
    }

    fun levelOf(literal: Int): Int {
        val packed = packedAssignment(literal ushr 1)
        return if (packed < 0L) 0 else packed.toInt() ushr 1
    }

    internal fun reasonMemory(sample: SharingMemoryObservation) {
        val arrays = sample.seenIdentities<IntArray>()
        var payload = 0L
        boolReasons.forEachValueSlot { value ->
            sample.step()
            if (value == null) return@forEachValueSlot
            val literals = value.literals
            if (sample.retain(arrays, literals)) payload += literals.size.toLong() * Int.SIZE_BYTES
            sample.owned(literals, literals.size.toLong() * Int.SIZE_BYTES, protected = true)
        }
        sample.record(mapOf(
            "sharedReasonPayloadBytes" to payload,
            "sharedReasonIndexCapacityBytes" to boolReasons.primitiveCapacityBytes,
            "sharedReasonReferenceSlots" to boolReasons.referenceCapacity.toLong(),
        ))
        sample.owned(boolReasons, boolReasons.primitiveCapacityBytes, protected = true)
        sample.ownedReferences(
            boolReasons.valueStorageIdentity, boolReasons.referenceCapacity.toLong(), protected = true,
        )
        sample.ownedReferences(pendingAssertions, pendingAssertions.capacity.toLong(), protected = true)
        for (assertion in pendingAssertions) {
            sample.step()
            sample.owned(assertion, Int.SIZE_BYTES.toLong(), protected = true)
            sample.ownedReferences(assertion, 2L, protected = true)
        }
    }

    fun reasonFor(variable: Int): SearchExplanation? = boolReasons[variable]

    internal fun releaseLearning() {
        ownershipRevision++
        boolReasons = MutableIntObjectMap()
        pendingAssertions.clear()
    }

    fun publisherOf(variable: Int): SearchComponent? {
        if (variable in denseBoolPublishers.indices) {
            val code = denseBoolPublishers[variable].toInt()
            if (code > 0) return publisherTable[code - 1]
        }
        return sparseBoolPublishers?.get(variable)
    }

    fun retainReason(variable: Int, reason: SearchExplanation) {
        boolReasons.put(variable, reason)
        ownershipRevision++
    }

    fun retainPublisher(variable: Int, publisher: SearchComponent) {
        if (variable in 0 until DENSE_BOOL_LIMIT) {
            val code = publisherCode(publisher)
            if (code > 0) {
                ensureDensePublishers(variable)
                denseBoolPublishers[variable] = code.toByte()
                return
            }
        }
        val sparse = sparseBoolPublishers ?: MutableIntObjectMap<SearchComponent>().also { sparseBoolPublishers = it }
        sparse.put(variable, publisher)
    }

    fun lower(variable: Int): Long? = intFacts[variable]?.lower
    fun upper(variable: Int): Long? = intFacts[variable]?.upper
    fun lowerPremise(variable: Int): SearchAtomPremise =
        intFacts[variable]?.lowerPremise ?: SearchAtomPremise.Unavailable
    fun upperPremise(variable: Int): SearchAtomPremise =
        intFacts[variable]?.upperPremise ?: SearchAtomPremise.Unavailable

    fun enter(decision: SearchDecision) {
        decisions.add(decision)
        trailStartAtLevel.add(boolTrail.size)
        premiseLevelStamps.add(++premiseSerial)
        priorIntFactsAtLevel.add(null)
    }

    fun assignBool(variable: Int, value: Int, source: SearchComponent?, atoms: SearchAtomRegistry?) {
        ownershipRevision++
        // Pack trail ordinal, decision level, and truth so citations and conflict resolution avoid extra maps.
        val packed = (boolTrail.size.toLong() shl 32) or (decisionLevel.toLong() shl 1) or value.toLong()
        putPackedAssignment(variable, packed)
        val literal = (variable shl 1) or if (value == 1) 0 else 1
        boolTrail.add(literal)
        atoms?.assertion(literal)?.let {
            pendingAssertions.addLast(PendingSearchAssertion(SearchDecision.Theory(it), source))
        }
    }

    fun retractTo(level: Int, listener: SearchUnassignListener?) {
        require(level in 0..decisionLevel) { "invalid search decision level $level" }
        if (level == decisionLevel) return
        ownershipRevision++
        val targetTrailSize = trailStartAtLevel[level + 1]
        for (position in boolTrail.size - 1 downTo targetTrailSize) {
            val variable = boolTrail[position] ushr 1
            clearPackedAssignment(variable)
            boolReasons.remove(variable)
            clearPublisher(variable)
            listener?.onUnassign(variable)
        }
        for (current in decisionLevel downTo level + 1) {
            priorIntFactsAtLevel.removeAt(current)?.let { changed ->
                intFactEntries -= changed.size
                changed.forEach { variable, fact ->
                    if (fact == null) intFacts.remove(variable) else intFacts.put(variable, fact)
                }
            }
        }
        decisions.subList(level, decisionLevel).clear()
        boolTrail.truncateTo(targetTrailSize)
        trailStartAtLevel.truncateTo(level + 1)
        premiseLevelStamps.truncateTo(level + 1)
        pendingAssertions.clear()
        if (boolReasons.isEmpty()) boolReasons = MutableIntObjectMap()
    }

    fun resetRoot() {
        ownershipRevision++
        for (position in 0 until boolTrail.size) {
            val variable = boolTrail[position] ushr 1
            clearPackedAssignment(variable)
            clearPublisher(variable)
        }
        sparseBoolAssignments?.clear()
        sparseBoolPublishers?.clear()
        boolReasons = MutableIntObjectMap()
        intFacts.clear()
        priorIntFactsAtLevel.clear()
        intFactEntries = 0
        priorIntFactsAtLevel.add(null)
        pendingAssertions.clear()
        boolTrail.clear()
        trailStartAtLevel.clear()
        trailStartAtLevel.add(0)
        premiseLevelStamps.clear()
        premiseLevelStamps.add(++premiseSerial)
    }

    fun publishIntFact(
        decision: SearchDecision,
        premise: SearchAtomPremise,
        context: SearchContext,
        source: SearchComponent? = null,
    ): ComponentResult {
        val before = intFacts[decision.intVariable()]
        val result = updateIntFact(decision, premise, context)
        if (result !is ComponentResult.Consistent || intFacts[decision.intVariable()] == before) return result
        pendingAssertions.addLast(PendingSearchAssertion(decision, source))
        return ComponentResult.Consistent
    }

    fun updateIntFact(
        decision: SearchDecision,
        lowerPremise: SearchAtomPremise,
        context: SearchContext,
        upperPremise: SearchAtomPremise = lowerPremise,
    ): ComponentResult {
        val variable = decision.intVariable()
        val prior = intFacts[variable]
        val values = when (decision) {
            is SearchDecision.IntAtMost -> IntFact(prior?.lower, minOf(prior?.upper ?: Long.MAX_VALUE, decision.upper))

            is SearchDecision.IntAtLeast -> IntFact(maxOf(prior?.lower ?: Long.MIN_VALUE, decision.lower), prior?.upper)

            is SearchDecision.IntEqual -> IntFact(
                maxOf(prior?.lower ?: Long.MIN_VALUE, decision.value),
                minOf(prior?.upper ?: Long.MAX_VALUE, decision.value),
            )

            is SearchDecision.Bool, is SearchDecision.Theory -> error("only integer decisions carry integer facts")
        }
        val candidate = values.copy(
            lowerPremise = if (values.lower == prior?.lower) {
                prior?.lowerPremise ?: SearchAtomPremise.Unavailable
            } else {
                lowerPremise
            },
            upperPremise = if (values.upper == prior?.upper) {
                prior?.upperPremise ?: SearchAtomPremise.Unavailable
            } else {
                upperPremise
            },
        )
        if (candidate.lower != null && candidate.upper != null && candidate.lower > candidate.upper) {
            return ComponentResult.Conflict(
                context.explainAtoms(SearchAtomPremise.All(listOf(candidate.lowerPremise, candidate.upperPremise))),
            )
        }
        if (candidate == prior) return ComponentResult.Consistent
        val changedAtLevel = priorIntFactsAtLevel[decisionLevel]
            ?: MutableIntObjectMap<IntFact?>().also { priorIntFactsAtLevel[decisionLevel] = it }
        if (!changedAtLevel.containsKey(variable)) {
            changedAtLevel.put(variable, prior)
            intFactEntries++
        }
        intFacts.put(variable, candidate)
        return ComponentResult.Consistent
    }

    private fun packedAssignment(variable: Int): Long {
        if (variable in denseBoolAssignments.indices) return denseBoolAssignments[variable]
        return sparseBoolAssignments?.getOrDefault(variable, -1L) ?: -1L
    }

    private fun putPackedAssignment(variable: Int, packed: Long) {
        if (variable in 0 until DENSE_BOOL_LIMIT) {
            ensureDenseAssignments(variable)
            denseBoolAssignments[variable] = packed
            return
        }
        val sparse = sparseBoolAssignments ?: MutableIntLongMap().also { sparseBoolAssignments = it }
        sparse.put(variable, packed)
    }

    private fun clearPackedAssignment(variable: Int) {
        if (variable in denseBoolAssignments.indices) {
            denseBoolAssignments[variable] = -1L
        } else {
            sparseBoolAssignments?.remove(variable)
        }
    }

    private fun ensureDenseAssignments(variable: Int) {
        val current = denseBoolAssignments
        if (variable < current.size) return
        val grown = nextDenseCapacity(current.size, variable + 1)
        val next = current.copyOf(grown)
        next.fill(-1L, current.size, grown)
        denseBoolAssignments = next
    }

    private fun ensureDensePublishers(variable: Int) {
        val current = denseBoolPublishers
        if (variable < current.size) return
        denseBoolPublishers = current.copyOf(nextDenseCapacity(current.size, variable + 1))
    }

    private fun clearPublisher(variable: Int) {
        if (variable in denseBoolPublishers.indices) denseBoolPublishers[variable] = 0
        sparseBoolPublishers?.remove(variable)
    }

    private fun publisherCode(publisher: SearchComponent): Int {
        for (index in publisherTable.indices) {
            if (publisherTable[index] === publisher) return index + 1
        }
        if (publisherTable.size >= MAX_DENSE_PUBLISHERS) return 0
        publisherTable.add(publisher)
        return publisherTable.size
    }

    private fun nextDenseCapacity(current: Int, required: Int): Int {
        val grown = current + (current ushr 1) + 16
        return maxOf(required, grown).coerceAtMost(DENSE_BOOL_LIMIT)
    }

    private fun SearchDecision.intVariable(): Int = when (this) {
        is SearchDecision.IntAtMost -> variable
        is SearchDecision.IntAtLeast -> variable
        is SearchDecision.IntEqual -> variable
        is SearchDecision.Bool, is SearchDecision.Theory -> error("only integer decisions carry an integer variable")
    }

    private data class IntFact(
        val lower: Long?,
        val upper: Long?,
        val lowerPremise: SearchAtomPremise = SearchAtomPremise.Unavailable,
        val upperPremise: SearchAtomPremise = SearchAtomPremise.Unavailable,
    )

    private companion object {
        const val DENSE_BOOL_LIMIT = 4_194_304
        const val MAX_DENSE_PUBLISHERS = 127
        val EMPTY_LONG_ARRAY = LongArray(0)
        val EMPTY_BYTE_ARRAY = ByteArray(0)
    }
}

internal data class PendingSearchAssertion(val decision: SearchDecision, val source: SearchComponent?) {
    var nextComponent: Int = 0
}

internal class SearchAssertionQueue : Iterable<PendingSearchAssertion> {
    private var data: Array<PendingSearchAssertion?> = arrayOfNulls(8)
    private var head = 0
    var size: Int = 0
        private set
    internal var ownershipRevision: Long = 0L
        private set
    val capacity: Int get() = data.size
    fun isEmpty(): Boolean = size == 0
    fun isNotEmpty(): Boolean = size > 0
    fun addLast(assertion: PendingSearchAssertion) {
        if (size == data.size) {
            val replacement = arrayOfNulls<PendingSearchAssertion>(data.size * 2)
            for (index in 0 until size) replacement[index] = data[(head + index) % data.size]
            data = replacement
            head = 0
        }
        data[(head + size++) % data.size] = assertion
        ownershipRevision++
    }
    fun removeFirst(): PendingSearchAssertion {
        check(size > 0)
        val assertion = checkNotNull(data[head])
        data[head] = null
        head = (head + 1) % data.size
        size--
        ownershipRevision++
        return assertion
    }
    fun first(): PendingSearchAssertion {
        check(size > 0)
        return checkNotNull(data[head])
    }
    fun clear() {
        ownershipRevision++
        data = arrayOfNulls(8)
        size = 0
        head = 0
    }
    override fun iterator(): Iterator<PendingSearchAssertion> = object : Iterator<PendingSearchAssertion> {
        private var position = 0
        override fun hasNext(): Boolean = position < size
        override fun next(): PendingSearchAssertion {
            if (!hasNext()) throw NoSuchElementException()
            return checkNotNull(data[(head + position++) % data.size])
        }
    }
}
