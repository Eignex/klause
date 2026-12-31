package com.eignex.klause.solver.search

import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap

internal class SearchTrail {
    // Non-negative entries record Boolean decisions by literal; -1 delegates to [nonBoolDecisions].
    private val decisionLiterals = IntArrayList()
    private var nonBoolDecisions: ArrayList<SearchDecision?>? = null

    // Packed as (decisionLevel << 1) | value; negative marks unassigned. Trail ordinals live in a parallel array
    // that is never cleared on retract so watch scans and level lookups touch half as many bytes per variable.
    private var denseBoolLevelAndValue = EMPTY_INT_ARRAY
    private var denseBoolTrailPos = EMPTY_INT_ARRAY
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
    val decisionLevel: Int get() = decisionLiterals.size

    fun decisionPrefix(root: Int): List<SearchDecision> {
        val count = decisionLevel - root
        if (count <= 0) return emptyList()
        val explicit = nonBoolDecisions
        return List(count) { offset ->
            val index = root + offset
            val literal = decisionLiterals[index]
            if (literal >= 0) SearchDecision.Bool(literal) else checkNotNull(explicit?.get(index))
        }
    }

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
        val pos = trailPosition(literal ushr 1)
        return pos >= 0 && pos < prefix.pins
    }

    val rootFixedCount: Int get() = levelEnd(0)
    val booleanCount: Int get() = boolTrail.size

    fun denseLevelAndValueOrNull(): IntArray? =
        if (sparseBoolAssignments == null) denseBoolLevelAndValue else null

    // One entry per Boolean assignment and per integer variable whose facts changed at a level, the trail a
    // restart policy compares against its recent average.
    val size: Int get() = boolTrail.size + intFactEntries

    fun rawBoolValue(variable: Int): Int {
        if (variable in denseBoolLevelAndValue.indices) {
            val lv = denseBoolLevelAndValue[variable]
            return (lv and 1) or (lv shr 31)
        }
        val packed = sparseBoolAssignments?.getOrDefault(variable, -1L) ?: -1L
        return if (packed < 0L) -1 else (packed and 1L).toInt()
    }

    fun trailPosition(variable: Int): Int {
        if (variable in denseBoolLevelAndValue.indices) {
            return if (denseBoolLevelAndValue[variable] < 0) -1 else denseBoolTrailPos[variable]
        }
        val packed = sparseBoolAssignments?.getOrDefault(variable, -1L) ?: -1L
        return if (packed < 0L) -1 else (packed ushr 32).toInt()
    }

    fun levelStart(level: Int): Int = trailStartAtLevel[level]

    fun levelEnd(level: Int): Int = if (level < decisionLevel) trailStartAtLevel[level + 1] else boolTrail.size

    fun literalTruth(literal: Int): Int {
        val variable = literal ushr 1
        if (variable < denseBoolLevelAndValue.size) {
            val lv = denseBoolLevelAndValue[variable]
            return ((lv xor literal) and 1) or (lv shr 31)
        }
        val packed = sparseBoolAssignments?.getOrDefault(variable, -1L) ?: -1L
        return if (packed < 0L) -1 else (packed.toInt() xor literal) and 1
    }

    fun truth(literal: Int): Boolean? {
        val value = literalTruth(literal)
        return if (value < 0) null else value == 1
    }

    fun isFalseLiteral(literal: Int): Boolean {
        val variable = literal ushr 1
        if (variable < denseBoolLevelAndValue.size) {
            val lv = denseBoolLevelAndValue[variable]
            return (((lv xor literal) and 1) or (lv shr 31)) == 0
        }
        val packed = sparseBoolAssignments?.getOrDefault(variable, -1L) ?: -1L
        return packed >= 0L && ((packed.toInt() xor literal) and 1) == 0
    }

    fun boolValue(variable: Int): Boolean? = when (rawBoolValue(variable)) {
        0 -> false
        1 -> true
        else -> null
    }

    fun levelOf(literal: Int): Int {
        val variable = literal ushr 1
        if (variable < denseBoolLevelAndValue.size) {
            val lv = denseBoolLevelAndValue[variable]
            return if (lv < 0) 0 else lv ushr 1
        }
        val packed = sparseBoolAssignments?.getOrDefault(variable, -1L) ?: -1L
        return if (packed < 0L) 0 else packed.toInt() ushr 1
    }

    // Returns the decision level of [literal] when assigned true, or -1 when false or unassigned.
    fun trueLiteralLevel(literal: Int): Int {
        val variable = literal ushr 1
        if (variable < denseBoolLevelAndValue.size) {
            val lv = denseBoolLevelAndValue[variable]
            return if (lv >= 0 && ((lv xor literal) and 1) == 1) lv ushr 1 else -1
        }
        val packed = sparseBoolAssignments?.getOrDefault(variable, -1L) ?: -1L
        return if (packed >= 0L && ((packed.toInt() xor literal) and 1) == 1) packed.toInt() ushr 1 else -1
    }

    fun levelStamp(level: Int): Long = premiseLevelStamps[level]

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

    fun enterBool(literal: Int) {
        if (literal < 0) {
            enter(SearchDecision.Bool(literal))
            return
        }
        decisionLiterals.add(literal)
        nonBoolDecisions?.add(null)
        trailStartAtLevel.add(boolTrail.size)
        premiseLevelStamps.add(++premiseSerial)
        priorIntFactsAtLevel.add(null)
    }

    fun enter(decision: SearchDecision) {
        if (decision is SearchDecision.Bool && decision.literal >= 0) {
            enterBool(decision.literal)
            return
        }
        val level = decisionLiterals.size
        decisionLiterals.add(-1)
        val explicit = nonBoolDecisions ?: ArrayList<SearchDecision?>(level + 1).also { list ->
            repeat(level) { list.add(null) }
            nonBoolDecisions = list
        }
        explicit.add(decision)
        trailStartAtLevel.add(boolTrail.size)
        premiseLevelStamps.add(++premiseSerial)
        priorIntFactsAtLevel.add(null)
    }

    fun assignBool(variable: Int, value: Int, source: SearchComponent?, atoms: SearchAtomRegistry?) {
        putPackedAssignment(variable, boolTrail.size, (decisionLevel shl 1) or value)
        val literal = (variable shl 1) or if (value == 1) 0 else 1
        boolTrail.add(literal)
        if (atoms != null && atoms.hasRegisteredTheoryAssertions) {
            atoms.assertion(literal)?.let {
                pendingAssertions.addDecision(SearchDecision.Theory(it), source)
            }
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
            if (!boolReasons.isEmpty()) boolReasons.remove(variable)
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
        nonBoolDecisions?.subList(level, decisionLevel)?.clear()
        decisionLiterals.truncateTo(level)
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
        pendingAssertions.addDecision(decision, source)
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

    private fun putPackedAssignment(variable: Int, trailOrdinal: Int, levelAndValue: Int) {
        if (variable in 0 until TRAIL_DENSE_BOOL_LIMIT) {
            ensureDenseAssignments(variable)
            denseBoolLevelAndValue[variable] = levelAndValue
            denseBoolTrailPos[variable] = trailOrdinal
            return
        }
        val sparse = sparseBoolAssignments ?: MutableIntLongMap().also { sparseBoolAssignments = it }
        sparse.put(variable, (trailOrdinal.toLong() shl 32) or (levelAndValue.toLong() and 0xFFFF_FFFFL))
    }

    private fun clearPackedAssignment(variable: Int) {
        if (variable in denseBoolLevelAndValue.indices) {
            denseBoolLevelAndValue[variable] = -1
        } else {
            sparseBoolAssignments?.remove(variable)
        }
    }

    private fun ensureDenseAssignments(variable: Int) {
        val current = denseBoolLevelAndValue
        if (variable < current.size) return
        val grown = nextDenseCapacity(current.size, variable + 1)
        val next = current.copyOf(grown)
        next.fill(-1, current.size, grown)
        denseBoolLevelAndValue = next
        denseBoolTrailPos = denseBoolTrailPos.copyOf(grown)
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
        val EMPTY_INT_ARRAY = IntArray(0)
        val EMPTY_BYTE_ARRAY = ByteArray(0)
    }
}

internal inline fun denseBoolValue(levelAndValue: IntArray, variable: Int): Int {
    if (variable < 0 || variable >= levelAndValue.size) return -1
    val lv = levelAndValue[variable]
    return (lv and 1) or (lv shr 31)
}

internal inline fun denseLiteralTruth(levelAndValue: IntArray, literal: Int): Int {
    val variable = literal ushr 1
    if (variable >= levelAndValue.size) return -1
    val lv = levelAndValue[variable]
    return ((lv xor literal) and 1) or (lv shr 31)
}

internal inline fun denseIsFalseLiteral(levelAndValue: IntArray, literal: Int): Boolean {
    val variable = literal ushr 1
    if (variable >= levelAndValue.size) return false
    val lv = levelAndValue[variable]
    return (((lv xor literal) and 1) or (lv shr 31)) == 0
}

internal inline fun denseIsAssigned(levelAndValue: IntArray, variable: Int): Boolean =
    variable >= 0 && variable < levelAndValue.size && levelAndValue[variable] >= 0

// Flat power-of-two ring buffer for pending assertions. A non-negative position stores a Boolean trail range
// [position, end) with decisions[slot] == null; a negative position stores an explicit decision in decisions[slot].
internal class SearchAssertionQueue {
    private var positions = IntArray(ASSERTION_QUEUE_INITIAL_CAPACITY)
    private var ends = IntArray(ASSERTION_QUEUE_INITIAL_CAPACITY)
    private var sources = arrayOfNulls<SearchComponent>(ASSERTION_QUEUE_INITIAL_CAPACITY)
    private var decisions = arrayOfNulls<SearchDecision>(ASSERTION_QUEUE_INITIAL_CAPACITY)
    private var head = 0
    private var size = 0
    var headNextComponent: Int = 0

    fun isEmpty(): Boolean = size == 0
    fun isNotEmpty(): Boolean = size > 0

    val headPosition: Int
        get() {
            check(size > 0)
            return positions[head]
        }

    val headEnd: Int
        get() {
            check(size > 0)
            return ends[head]
        }

    val headSource: SearchComponent?
        get() {
            check(size > 0)
            return sources[head]
        }

    val headDecision: SearchDecision
        get() {
            check(size > 0)
            return checkNotNull(decisions[head])
        }

    // Consecutive publications by one source borrow a range of the Boolean trail. Retraction
    // clears the queue, and any intervening theory or integer assertion ends the range.
    fun addBoolean(position: Int, source: SearchComponent?) {
        val currentSize = size
        if (currentSize == 0) {
            positions[0] = position
            ends[0] = position + 1
            if (source != null) sources[0] = source
            size = 1
            return
        }
        val last = (head + currentSize - 1) and (positions.size - 1)
        if (positions[last] >= 0 && ends[last] == position && sources[last] === source) {
            ends[last] = position + 1
            return
        }
        appendBoolean(position, source)
    }

    private fun appendBoolean(position: Int, source: SearchComponent?) {
        val currentSize = size
        if (currentSize == positions.size) grow()
        val tail = (head + currentSize) and (positions.size - 1)
        positions[tail] = position
        ends[tail] = position + 1
        if (source != null) sources[tail] = source
        size = currentSize + 1
    }

    fun addDecision(decision: SearchDecision, source: SearchComponent?) {
        val currentSize = size
        if (currentSize == positions.size) grow()
        val tail = (head + currentSize) and (positions.size - 1)
        positions[tail] = -1
        ends[tail] = 0
        decisions[tail] = decision
        if (source != null) sources[tail] = source
        size = currentSize + 1
    }

    fun advanceHeadPosition(position: Int) {
        check(size > 0)
        val slot = head
        if (positions[slot] != position) {
            positions[slot] = position
            headNextComponent = 0
        }
    }

    fun removeFirst() {
        check(size > 0)
        val slot = head
        val next = positions[slot] + 1
        if (next < ends[slot]) {
            positions[slot] = next
            headNextComponent = 0
            return
        }
        popHead()
    }

    fun popHead() {
        check(size > 0)
        val slot = head
        if (sources[slot] != null) sources[slot] = null
        if (decisions[slot] != null) decisions[slot] = null
        headNextComponent = 0
        val remaining = size - 1
        size = remaining
        head = if (remaining == 0) 0 else (slot + 1) and (positions.size - 1)
    }

    fun clear() {
        if (positions.size > ASSERTION_QUEUE_INITIAL_CAPACITY) {
            positions = IntArray(ASSERTION_QUEUE_INITIAL_CAPACITY)
            ends = IntArray(ASSERTION_QUEUE_INITIAL_CAPACITY)
            sources = arrayOfNulls(ASSERTION_QUEUE_INITIAL_CAPACITY)
            decisions = arrayOfNulls(ASSERTION_QUEUE_INITIAL_CAPACITY)
        } else if (size > 0) {
            val mask = positions.size - 1
            for (index in 0 until size) {
                val slot = (head + index) and mask
                if (sources[slot] != null) sources[slot] = null
                if (decisions[slot] != null) decisions[slot] = null
            }
        }
        head = 0
        size = 0
        headNextComponent = 0
    }

    private fun grow() {
        val oldCapacity = positions.size
        val newCapacity = oldCapacity shl 1
        val mask = oldCapacity - 1
        val newPositions = IntArray(newCapacity)
        val newEnds = IntArray(newCapacity)
        val newSources = arrayOfNulls<SearchComponent>(newCapacity)
        val newDecisions = arrayOfNulls<SearchDecision>(newCapacity)
        for (index in 0 until size) {
            val slot = (head + index) and mask
            newPositions[index] = positions[slot]
            newEnds[index] = ends[slot]
            newSources[index] = sources[slot]
            newDecisions[index] = decisions[slot]
        }
        positions = newPositions
        ends = newEnds
        sources = newSources
        decisions = newDecisions
        head = 0
    }
}
