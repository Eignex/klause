package com.eignex.klause.solver.search

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap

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

    fun literalTruth(literal: Int): Int {
        val packed = packedAssignment(literal ushr 1)
        return if (packed < 0L) -1 else (packed.toInt() xor literal) and 1
    }

    fun truth(literal: Int): Boolean? {
        val value = literalTruth(literal)
        return if (value < 0) null else value == 1
    }

    fun isFalseLiteral(literal: Int): Boolean = rawBoolValue(literal ushr 1) == (literal and 1)

    fun boolValue(variable: Int): Boolean? = when (rawBoolValue(variable)) {
        0 -> false
        1 -> true
        else -> null
    }

    fun levelOf(literal: Int): Int {
        val packed = packedAssignment(literal ushr 1)
        return if (packed < 0L) 0 else packed.toInt() ushr 1
    }

    fun reasonFor(variable: Int): SearchExplanation? = boolReasons[variable]

    internal fun releaseLearning() {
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
    }

    fun retainPublisher(variable: Int, publisher: SearchComponent) {
        if (variable in 0 until TRAIL_DENSE_BOOL_LIMIT) {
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
        // Pack trail ordinal, decision level, and truth so citations and conflict resolution avoid extra maps.
        val packed = (boolTrail.size.toLong() shl 32) or (decisionLevel.toLong() shl 1) or value.toLong()
        putPackedAssignment(variable, packed)
        val literal = (variable shl 1) or if (value == 1) 0 else 1
        boolTrail.add(literal)
        atoms?.assertion(literal)?.let {
            pendingAssertions.addLast(PendingSearchAssertion(SearchDecision.Theory(it), source))
        }
    }

    fun retractTo(level: Int, listener: TrailUnassignListener?) {
        require(level in 0..decisionLevel) { "invalid search decision level $level" }
        if (level == decisionLevel) return
        val targetTrailSize = trailStartAtLevel[level + 1]
        for (position in boolTrail.size - 1 downTo targetTrailSize) {
            val literal = boolTrail[position]
            val variable = literal ushr 1
            clearPackedAssignment(variable)
            boolReasons.remove(variable)
            clearPublisher(variable)
            listener?.onUnassign(variable, (literal and 1) == 0)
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

    fun publishIntFact(
        decision: SearchDecision,
        premise: SearchAtomPremise,
        context: SearchContext,
        source: SearchComponent? = null,
    ): ComponentResult = recordIntFact(decision, premise, context, premise) {
        pendingAssertions.addLast(PendingSearchAssertion(decision, source))
    }

    fun updateIntFact(
        decision: SearchDecision,
        lowerPremise: SearchAtomPremise,
        context: SearchContext,
        upperPremise: SearchAtomPremise = lowerPremise,
    ): ComponentResult = recordIntFact(decision, lowerPremise, context, upperPremise) {}

    private inline fun recordIntFact(
        decision: SearchDecision,
        lowerPremise: SearchAtomPremise,
        context: SearchContext,
        upperPremise: SearchAtomPremise,
        onChange: () -> Unit,
    ): ComponentResult {
        val variable = decision.intVariable()
        val prior = intFacts[variable]
        var lower = prior?.lower
        var upper = prior?.upper
        when (decision) {
            is SearchDecision.IntAtMost -> upper = minOf(upper ?: Long.MAX_VALUE, decision.upper)
            is SearchDecision.IntAtLeast -> lower = maxOf(lower ?: Long.MIN_VALUE, decision.lower)
            is SearchDecision.IntEqual -> {
                lower = maxOf(lower ?: Long.MIN_VALUE, decision.value)
                upper = minOf(upper ?: Long.MAX_VALUE, decision.value)
            }
            is SearchDecision.Bool, is SearchDecision.Theory -> error("only integer decisions carry integer facts")
        }
        val changedLower = lower != prior?.lower
        val changedUpper = upper != prior?.upper
        if (!changedLower && !changedUpper) return ComponentResult.Consistent
        val candidate = IntFact(
            lower,
            upper,
            if (changedLower) lowerPremise else prior?.lowerPremise ?: SearchAtomPremise.Unavailable,
            if (changedUpper) upperPremise else prior?.upperPremise ?: SearchAtomPremise.Unavailable,
        )
        if (candidate.lower != null && candidate.upper != null && candidate.lower > candidate.upper) {
            return ComponentResult.Conflict(
                context.explainAtoms(SearchAtomPremise.All(listOf(candidate.lowerPremise, candidate.upperPremise))),
            )
        }
        val changedAtLevel = priorIntFactsAtLevel[decisionLevel]
            ?: MutableIntObjectMap<IntFact?>().also { priorIntFactsAtLevel[decisionLevel] = it }
        if (!changedAtLevel.containsKey(variable)) {
            changedAtLevel.put(variable, prior)
            intFactEntries++
        }
        intFacts.put(variable, candidate)
        onChange()
        return ComponentResult.Consistent
    }

    private fun packedAssignment(variable: Int): Long {
        if (variable in denseBoolAssignments.indices) return denseBoolAssignments[variable]
        return sparseBoolAssignments?.getOrDefault(variable, -1L) ?: -1L
    }

    private fun putPackedAssignment(variable: Int, packed: Long) {
        if (variable in 0 until TRAIL_DENSE_BOOL_LIMIT) {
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
        return maxOf(required, grown).coerceAtMost(TRAIL_DENSE_BOOL_LIMIT)
    }

    private fun SearchDecision.intVariable(): Int = when (this) {
        is SearchDecision.IntAtMost -> variable
        is SearchDecision.IntAtLeast -> variable
        is SearchDecision.IntEqual -> variable
        is SearchDecision.Bool, is SearchDecision.Theory -> error("only integer decisions carry an integer variable")
    }

    private class IntFact(
        val lower: Long?,
        val upper: Long?,
        val lowerPremise: SearchAtomPremise,
        val upperPremise: SearchAtomPremise,
    )

    private companion object {
        const val MAX_DENSE_PUBLISHERS = 127
        val EMPTY_LONG_ARRAY = LongArray(0)
        val EMPTY_BYTE_ARRAY = ByteArray(0)
    }
}

internal class PendingSearchAssertion(
    var decision: SearchDecision?,
    val source: SearchComponent?,
    var position: Int = -1,
) {
    var end = position + 1
    var nextComponent: Int = 0
}

internal class SearchAssertionQueue {
    private var data: Array<PendingSearchAssertion?> = arrayOfNulls(8)
    private var spareBoolean: PendingSearchAssertion? = null
    private var head = 0
    private var size = 0
    fun isEmpty(): Boolean = size == 0
    fun isNotEmpty(): Boolean = size > 0

    // Consecutive publications by one source borrow a range of the Boolean trail. Retraction
    // clears the queue, and any intervening theory or integer assertion ends the range.
    fun addBoolean(position: Int, source: SearchComponent?) {
        if (size > 0) {
            val last = checkNotNull(data[(head + size - 1) % data.size])
            if (last.position >= 0 && last.end == position && last.source === source) {
                last.end++
                return
            }
        }
        val spare = spareBoolean
        if (source == null && spare != null) {
            spareBoolean = null
            spare.position = position
            spare.end = position + 1
            addLast(spare)
        } else {
            addLast(PendingSearchAssertion(null, source, position))
        }
    }

    fun addLast(assertion: PendingSearchAssertion) {
        if (size == data.size) {
            val replacement = arrayOfNulls<PendingSearchAssertion>(data.size * 2)
            for (index in 0 until size) replacement[index] = data[(head + index) % data.size]
            data = replacement
            head = 0
        }
        data[(head + size++) % data.size] = assertion
    }
    fun removeFirst() {
        val assertion = first()
        if (assertion.position + 1 < assertion.end) {
            assertion.position++
            assertion.decision = null
            assertion.nextComponent = 0
            return
        }
        data[head] = null
        head = (head + 1) % data.size
        size--
        // Only a fully delivered range without a publisher can be retained between batches.
        if (assertion.position >= 0 && assertion.source == null) {
            assertion.decision = null
            assertion.nextComponent = 0
            spareBoolean = assertion
        }
    }
    fun first(): PendingSearchAssertion {
        check(size > 0)
        return checkNotNull(data[head])
    }
    fun clear() {
        data = arrayOfNulls(8)
        size = 0
        head = 0
    }
}
