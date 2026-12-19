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
    private val boolAssignments = MutableIntLongMap()
    private var boolReasons = MutableIntObjectMap<SearchExplanation>()
    private val boolPublishers = MutableIntObjectMap<SearchComponent>()
    private val intFacts = MutableIntObjectMap<IntFact>()
    private val priorIntFactsAtLevel = ArrayList<MutableIntObjectMap<IntFact?>?>().apply { add(null) }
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
        val packed = boolAssignments.getOrDefault(literal ushr 1, -1L)
        return packed >= 0L && (packed ushr 32).toInt() < prefix.pins
    }

    val rootFixedCount: Int get() = levelEnd(0)
    val booleanCount: Int get() = boolAssignments.size
    fun rawBoolValue(variable: Int): Int {
        val packed = boolAssignments.getOrDefault(variable, -1L)
        return if (packed < 0L) -1 else (packed and 1L).toInt()
    }

    fun trailPosition(variable: Int): Int {
        val packed = boolAssignments.getOrDefault(variable, -1L)
        return if (packed < 0L) -1 else (packed ushr 32).toInt()
    }

    fun levelStart(level: Int): Int = trailStartAtLevel[level]

    fun levelEnd(level: Int): Int = if (level < decisionLevel) trailStartAtLevel[level + 1] else boolTrail.size

    fun contributeModel(model: SearchModel) {
        boolAssignments.forEach { variable, packed ->
            model.contribute(SearchBoolValue(variable), (packed and 1L) == 1L)
        }
    }

    fun boolValue(variable: Int): Boolean? = when (rawBoolValue(variable)) {
        0 -> false
        1 -> true
        else -> null
    }
    fun levelOf(literal: Int): Int {
        val packed = boolAssignments.getOrDefault(literal ushr 1, -1L)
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
    fun publisherOf(variable: Int): SearchComponent? = boolPublishers[variable]
    fun retainReason(variable: Int, reason: SearchExplanation) {
        boolReasons.put(variable, reason)
        ownershipRevision++
    }
    fun retainPublisher(variable: Int, publisher: SearchComponent) {
        boolPublishers.put(variable, publisher)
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
        boolAssignments.put(variable, packed)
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
            boolAssignments.remove(variable)
            boolReasons.remove(variable)
            boolPublishers.remove(variable)
            listener?.onUnassign(variable)
        }
        for (current in decisionLevel downTo level + 1) {
            priorIntFactsAtLevel.removeAt(current)?.forEach { variable, fact ->
                if (fact == null) intFacts.remove(variable) else intFacts.put(variable, fact)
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
        boolAssignments.clear()
        boolReasons = MutableIntObjectMap()
        boolPublishers.clear()
        intFacts.clear()
        priorIntFactsAtLevel.clear()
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
        premise: SearchAtomPremise,
        context: SearchContext,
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
                premise
            },
            upperPremise = if (values.upper == prior?.upper) {
                prior?.upperPremise ?: SearchAtomPremise.Unavailable
            } else {
                premise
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
        if (!changedAtLevel.containsKey(variable)) changedAtLevel.put(variable, prior)
        intFacts.put(variable, candidate)
        return ComponentResult.Consistent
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
