package com.eignex.klause.solver.search

import com.eignex.klause.util.SharingMemoryObservation
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.storage.borrowBackingArray
import com.eignex.util.collections.storage.forEachValueSlot
import com.eignex.util.collections.storage.primitiveCapacityBytes
import com.eignex.util.collections.storage.referenceCapacity
import com.eignex.util.collections.storage.valueStorageIdentity

// The store owns the watch invariant; the host owns what an implication or a conflict means.
internal interface ClauseWatchHost {
    fun truth(literal: Int): Boolean?

    // 0 when the literal's variable is unassigned.
    fun levelOf(literal: Int): Int

    fun implied(clause: Int, literal: Int): ComponentResult

    fun conflicted(clause: Int): ComponentResult
}

// Watched literals sit at positions zero and one. The watch machinery owns each clause's literal order,
// so callers never retain the array. Two-watched-literal scheme of Moskewicz, Madigan, Zhao, Zhang and
// Malik, "Chaff: Engineering an Efficient SAT Solver", DAC 2001, https://doi.org/10.1145/378239.379017.
internal class WatchedClauseStore(
    private val deduplicate: Boolean = true,
    private val trackMetadata: Boolean = true,
    initialClauses: Int = 8,
    initialLiterals: Int = 32,
    denseLiteralCapacity: Int = 0,
) {
    // Watch entries and retracted-implication literals inspected by propagation.
    var watchVisits: Long = 0
        private set
    internal var ownershipRevision: Long = 0L
        private set
    private var literalPool = IntArray(initialLiterals.coerceAtLeast(8))
    private var literalSize = 0
    private var clauseStarts = IntArray(initialClauses.coerceAtLeast(8) + 1)
    private var clauseCount = 0
    private val lbds = if (trackMetadata) IntArrayList(initialClauses.coerceAtLeast(1)) else null
    private val used = if (trackMetadata) IntArrayList(initialClauses.coerceAtLeast(1)) else null
    private val attached = if (trackMetadata) IntArrayList(initialClauses.coerceAtLeast(1)) else null
    private val denseWatchers: Array<IntArrayList?>? =
        if (denseLiteralCapacity > 0) arrayOfNulls(denseLiteralCapacity) else null
    private var sparseWatchers: MutableIntObjectMap<IntArrayList>? =
        if (denseLiteralCapacity > 0) null else MutableIntObjectMap()
    private var signatureBuckets: IntArray = if (deduplicate) IntArray(16) { -1 } else EMPTY_INT_ARRAY
    private var signatureNext: IntArray =
        if (deduplicate) IntArray(initialClauses.coerceAtLeast(8)) { -1 } else EMPTY_INT_ARRAY
    private var signatureHashes: IntArray =
        if (deduplicate) IntArray(initialClauses.coerceAtLeast(8)) else EMPTY_INT_ARRAY
    private var signatureCount = 0
    private val unitClauses = IntArrayList()

    internal val literalCount: Long get() = literalSize.toLong()

    internal fun memory(sample: SharingMemoryObservation, protectedClause: (Int) -> Boolean = { false }): Boolean {
        var watchBytes = 0L
        forEachWatcherList { list ->
            sample.step()
            watchBytes += list.borrowBackingArray().size.toLong() * Int.SIZE_BYTES
        }
        val signatureBytes = if (deduplicate) {
            (signatureBuckets.size.toLong() + signatureNext.size + signatureHashes.size) * Int.SIZE_BYTES
        } else {
            0L
        }
        val payload = literalSize.toLong() * Int.SIZE_BYTES
        val denseRefs = denseWatchers?.size?.toLong() ?: 0L
        val sparsePrimBytes = sparseWatchers?.primitiveCapacityBytes ?: 0L
        val sparseRefs = sparseWatchers?.referenceCapacity?.toLong() ?: 0L
        val metadataBytes = ((lbds?.borrowBackingArray()?.size?.toLong() ?: 0L) +
            (used?.borrowBackingArray()?.size?.toLong() ?: 0L) +
            (attached?.borrowBackingArray()?.size?.toLong() ?: 0L)) * Int.SIZE_BYTES
        sample.record(mapOf(
            "sharedLearnedObjects" to clauseCount.toLong(),
            "sharedLearnedPayloadBytes" to payload,
            "sharedLearnedIndexCapacityBytes" to watchBytes + signatureBytes + sparsePrimBytes +
                clauseStarts.size.toLong() * Int.SIZE_BYTES + metadataBytes +
                unitClauses.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
            "sharedLearnedReferenceSlots" to denseRefs + sparseRefs,
        ))
        val protectedIds = sample.seenIds()
        for (index in 0 until clauseCount) {
            sample.step()
            if (protectedClause(index)) sample.retain(protectedIds, index)
        }
        val protected = protectedIds.size > 0
        sample.owned(literalPool, literalPool.size.toLong() * Int.SIZE_BYTES, protected)
        sample.owned(clauseStarts, clauseStarts.size.toLong() * Int.SIZE_BYTES, protected)
        used?.let {
            sample.owned(it.borrowBackingArray(), it.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, protected)
        }
        lbds?.let {
            sample.owned(it.borrowBackingArray(), it.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, protected)
        }
        attached?.let {
            sample.owned(it.borrowBackingArray(), it.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, protected)
        }
        sample.owned(
            unitClauses.borrowBackingArray(),
            unitClauses.borrowBackingArray().size.toLong() * Int.SIZE_BYTES,
            protected,
        )
        var protectedWatches = false
        forEachWatcherList { list ->
            sample.step()
            var protectedPosting = false
            for (position in 0 until list.size) {
                sample.step()
                if (sample.contains(protectedIds, list[position])) {
                    protectedPosting = true
                    break
                }
            }
            protectedWatches = protectedWatches || protectedPosting
            sample.owned(list, list.borrowBackingArray().size.toLong() * Int.SIZE_BYTES, protectedPosting)
        }
        denseWatchers?.let { sample.ownedReferences(it, it.size.toLong(), protectedWatches) }
        sparseWatchers?.let { watchers ->
            sample.owned(watchers, watchers.primitiveCapacityBytes, protectedWatches)
            sample.ownedReferences(watchers.valueStorageIdentity, watchers.referenceCapacity.toLong(), protectedWatches)
        }
        if (deduplicate) {
            sample.owned(signatureBuckets, signatureBuckets.size.toLong() * Int.SIZE_BYTES, protected)
            sample.owned(signatureNext, signatureNext.size.toLong() * Int.SIZE_BYTES, protected)
            sample.owned(signatureHashes, signatureHashes.size.toLong() * Int.SIZE_BYTES, protected)
        }
        return protected
    }

    val size: Int get() = clauseCount

    val units: IntArrayList get() = unitClauses

    fun literalsAt(index: Int): IntArray = literalPool.copyOfRange(clauseStarts[index], clauseStarts[index + 1])

    fun lbdAt(index: Int): Int = checkNotNull(lbds)[index]

    // Whether the clause has implied or conflicted since the last reduction.
    fun usedAt(index: Int): Boolean = used?.get(index) != 0

    fun markUsed(index: Int) {
        used?.set(index, 1)
    }

    fun watchersOf(literal: Int): IntArrayList? {
        val dense = denseWatchers
        if (dense != null && literal in dense.indices) return dense[literal]
        return sparseWatchers?.get(literal)
    }

    fun addWatcher(literal: Int, index: Int) {
        val dense = denseWatchers
        val list = if (dense != null && literal in dense.indices) {
            dense[literal] ?: IntArrayList(INITIAL_WATCH_CAPACITY).also { dense[literal] = it }
        } else {
            val sparse = sparseWatchers ?: MutableIntObjectMap<IntArrayList>().also { sparseWatchers = it }
            sparse.getOrPut(literal) { IntArrayList(INITIAL_WATCH_CAPACITY) }
        }
        list.add(index)
        ownershipRevision++
    }

    // Retains the clause unwatched, or returns -1 when deduplication finds an equivalent clause. Watches
    // depend on the assignment when the clause is first examined, so attaching is a separate step.
    fun add(literals: IntArray, lbd: Int): Int {
        if (literals.isEmpty()) return -1
        val signature = if (deduplicate) signatureOf(literals) else 0
        if (deduplicate && containsSignature(signature, literals)) return -1
        val index = clauseCount
        ensureClauseCapacity(index + 1)
        ensureLiteralCapacity(literalSize + literals.size)
        literals.copyInto(literalPool, literalSize)
        literalSize += literals.size
        clauseStarts[index + 1] = literalSize
        clauseCount = index + 1
        if (deduplicate) insertSignature(index, signature)
        lbds?.add(lbd)
        used?.add(0)
        attached?.add(0)
        ownershipRevision++
        return index
    }

    fun watch(index: Int) {
        attached?.set(index, 1)
        val start = clauseStarts[index]
        val length = clauseStarts[index + 1] - start
        addWatcher(literalPool[start], index)
        if (length == 1) unitClauses.add(index) else addWatcher(literalPool[start + 1], index)
    }

    fun clearUsed() {
        val flags = used ?: return
        for (index in 0 until flags.size) flags[index] = 0
    }

    private inline fun forEachWatcherList(action: (IntArrayList) -> Unit) {
        denseWatchers?.let { dense ->
            for (list in dense) if (list != null) action(list)
        }
        sparseWatchers?.forEachValueSlot { list ->
            if (list != null) action(list)
        }
    }

    private fun ensureClauseCapacity(required: Int) {
        if (required + 1 > clauseStarts.size) {
            var next = clauseStarts.size
            while (next < required + 1) next = maxOf(next * 2, required + 1)
            clauseStarts = clauseStarts.copyOf(next)
        }
        if (deduplicate && required > signatureNext.size) {
            val previous = signatureNext.size
            var next = previous
            while (next < required) next = maxOf(next * 2, required)
            signatureNext = signatureNext.copyOf(next)
            signatureNext.fill(-1, previous, next)
            signatureHashes = signatureHashes.copyOf(next)
        }
    }

    private fun ensureLiteralCapacity(required: Int) {
        if (required <= literalPool.size) return
        var next = literalPool.size
        while (next < required) {
            val doubled = next * 2
            next = if (doubled > next) doubled else required
        }
        literalPool = literalPool.copyOf(next)
    }

    private fun containsSignature(signature: Int, candidate: IntArray): Boolean {
        val bucket = mixBucket(signature, signatureBuckets.size - 1)
        var cursor = signatureBuckets[bucket]
        while (cursor >= 0) {
            if (signatureHashes[cursor] == signature && sameLiterals(cursor, candidate)) return true
            cursor = signatureNext[cursor]
        }
        return false
    }

    private fun insertSignature(index: Int, signature: Int) {
        if ((signatureCount + 1) * 4 >= signatureBuckets.size * 3) growSignatureBuckets()
        val bucket = mixBucket(signature, signatureBuckets.size - 1)
        signatureHashes[index] = signature
        signatureNext[index] = signatureBuckets[bucket]
        signatureBuckets[bucket] = index
        signatureCount++
    }

    private fun growSignatureBuckets() {
        val next = IntArray(signatureBuckets.size * 2) { -1 }
        val mask = next.size - 1
        for (index in 0 until clauseCount) {
            val bucket = mixBucket(signatureHashes[index], mask)
            signatureNext[index] = next[bucket]
            next[bucket] = index
        }
        signatureBuckets = next
    }

    private fun mixBucket(signature: Int, mask: Int): Int = (signature xor (signature ushr SHIFT_HIGH)) and mask

    // Order-insensitive, so a permutation of a stored clause lands in the same bucket. Avalanching
    // before summing keeps sets with equal raw sums apart.
    private fun signatureOf(literals: IntArray): Int {
        var accumulated = 0
        for (literal in literals) accumulated += avalanche(literal)
        return accumulated * SIGNATURE_SIZE_FACTOR + literals.size
    }

    private fun avalanche(value: Int): Int {
        var mixed = value xor (value ushr SHIFT_HIGH)
        mixed *= MIX_FIRST
        mixed = mixed xor (mixed ushr SHIFT_MID)
        mixed *= MIX_SECOND
        return mixed xor (mixed ushr SHIFT_HIGH)
    }

    private fun sameLiterals(index: Int, candidate: IntArray): Boolean {
        val start = clauseStarts[index]
        val end = clauseStarts[index + 1]
        if (end - start != candidate.size) return false
        val left = literalPool.copyOfRange(start, end).also(IntArray::sort)
        val right = candidate.copyOf().also(IntArray::sort)
        return left.contentEquals(right)
    }

    fun attach(index: Int, host: ClauseWatchHost): ComponentResult {
        val start = clauseStarts[index]
        val end = clauseStarts[index + 1]
        orderWatches(start, end, host)
        watch(index)
        val watched = literalPool[start]
        val watchedTruth = host.truth(watched)
        if (watchedTruth == true) return ComponentResult.Consistent
        if (watchedTruth == false) return conflictOn(index, host)
        if (end - start > 1 && host.truth(literalPool[start + 1]) != false) return ComponentResult.Consistent
        return implyFrom(index, watched, host)
    }

    fun recheck(index: Int, host: ClauseWatchHost): ComponentResult {
        var unit = -1
        val start = clauseStarts[index]
        val end = clauseStarts[index + 1]
        for (position in start until end) {
            val literal = literalPool[position]
            watchVisits++
            when (host.truth(literal)) {
                true -> return ComponentResult.Consistent
                null -> if (unit >= 0) return ComponentResult.Consistent else unit = literal
                false -> Unit
            }
        }
        return if (unit < 0) conflictOn(index, host) else implyFrom(index, unit, host)
    }

    // A unit clause is woken by no assignment, so callers run this whenever a retraction may have
    // unassigned a unit literal. Returns the first non-consistent result so the caller can stay pending.
    fun propagateUnits(host: ClauseWatchHost): ComponentResult {
        unitClauses.forEach { index ->
            val literal = literalPool[clauseStarts[index]]
            when (host.truth(literal)) {
                true -> Unit

                false -> return conflictOn(index, host)

                null -> {
                    val result = implyFrom(index, literal, host)
                    if (result !is ComponentResult.Consistent) return result
                }
            }
        }
        return ComponentResult.Consistent
    }

    fun propagate(falsified: Int, host: ClauseWatchHost): ComponentResult {
        val watching = watchersOf(falsified) ?: return ComponentResult.Consistent
        var source = 0
        var target = 0
        var outcome: ComponentResult = ComponentResult.Consistent
        while (source < watching.size) {
            watchVisits++
            val index = watching[source++]
            val start = clauseStarts[index]
            val end = clauseStarts[index + 1]
            if (literalPool[start] == falsified && end - start > 1) {
                literalPool[start] = literalPool[start + 1]
                literalPool[start + 1] = falsified
            }
            val other = literalPool[start]
            if (host.truth(other) == true) {
                watching[target++] = index
                continue
            }
            val replacement = replacementWatch(start, end, host)
            if (replacement >= 0) {
                val moved = literalPool[replacement]
                literalPool[start + 1] = moved
                literalPool[replacement] = falsified
                addWatcher(moved, index)
                continue
            }
            watching[target++] = index
            outcome = if (host.truth(other) == false) {
                conflictOn(index, host)
            } else {
                implyFrom(index, other, host)
            }
            if (outcome !is ComponentResult.Consistent) break
        }
        while (source < watching.size) watching[target++] = watching[source++]
        watching.truncateTo(target)
        return outcome
    }

    // Copied because the watch machinery reorders the stored literals.
    fun explanationOf(index: Int): SearchExplanation =
        SearchExplanation(literalPool.copyOfRange(clauseStarts[index], clauseStarts[index + 1]))

    // Among falsified literals the deepest is preferred: it is unassigned first, so the watch stays
    // valid after a backjump.
    private fun orderWatches(start: Int, end: Int, host: ClauseWatchHost) {
        val slots = minOf(2, end - start)
        for (slot in 0 until slots) {
            var best = start + slot
            var bestRank = watchRank(literalPool[best], host)
            for (candidate in start + slot + 1 until end) {
                val rank = watchRank(literalPool[candidate], host)
                if (rank > bestRank) {
                    best = candidate
                    bestRank = rank
                }
            }
            val swapped = literalPool[start + slot]
            literalPool[start + slot] = literalPool[best]
            literalPool[best] = swapped
        }
    }

    private fun watchRank(literal: Int, host: ClauseWatchHost): Int = when (host.truth(literal)) {
        true -> SATISFIED_WATCH_RANK
        null -> UNASSIGNED_WATCH_RANK
        false -> host.levelOf(literal)
    }

    private fun replacementWatch(start: Int, end: Int, host: ClauseWatchHost): Int {
        for (position in start + 2 until end) {
            if (host.truth(literalPool[position]) != false) return position
        }
        return -1
    }

    private fun conflictOn(index: Int, host: ClauseWatchHost): ComponentResult {
        markUsed(index)
        return host.conflicted(index)
    }

    private fun implyFrom(index: Int, literal: Int, host: ClauseWatchHost): ComponentResult {
        markUsed(index)
        return host.implied(index, literal)
    }

    private companion object {
        const val UNASSIGNED_WATCH_RANK = Int.MAX_VALUE - 1
        const val SATISFIED_WATCH_RANK = Int.MAX_VALUE
        const val INITIAL_WATCH_CAPACITY = 2
        const val SIGNATURE_SIZE_FACTOR = 31
        const val SHIFT_HIGH = 16
        const val SHIFT_MID = 13
        const val MIX_FIRST = -2048144789
        const val MIX_SECOND = -1028477387
        val EMPTY_INT_ARRAY = IntArray(0)
    }
}
