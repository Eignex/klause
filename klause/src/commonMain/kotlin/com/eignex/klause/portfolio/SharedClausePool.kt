@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.portfolio

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.ConditionedClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.util.heapSort
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.storage.hashTableCapacity
import com.eignex.util.concurrent.Mutex
import com.eignex.util.hash.fibonacciHash
import kotlin.concurrent.atomics.AtomicInt
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

// Append-only, de-duplicated pool of learned nogoods shared across the backtrack arms of one problem. Across
// segments it is also the memory that survives a backtrack arm's handle being rebuilt, so even a single lane
// uses it, with a no-op lock.
//
// Each published clause receives a strictly increasing sequence number (`seq >= 1`). A publish that would overflow
// `cap` compacts the pool to half in O(N) via bucketed selection, keeping globally published nogoods ahead of the
// best glue by (LBD, length) while preserving insertion order and each survivor's original sequence number. Readers
// snapshot the active store lock-free through `storeRef` and `publishedSize`, binary-searching by monotonic cursor so
// compaction never forces peers to re-drain already-seen clauses. A parallel lock-free unit index lets short-lived
// repair sessions drain only unit clauses without scanning multi-literal glue. Evicted keys leave the de-dup set, so
// a re-derived clause can re-enter with a new sequence number and arm-side `seen` sets suppress duplicates.
//
// Glue clauses and the literal block distance (LBD) follow G. Audemard, L. Simon, "Predicting learnt clauses quality
// in modern SAT solvers", IJCAI 2009, https://www.ijcai.org/Proceedings/09/Papers/074.pdf.
internal class SharedClausePool(
    private val lock: Mutex = Mutex(concurrent = false),
    private val cap: Int = SHARED_CLAUSE_POOL_CAP,
    // The pool carries the glue export filter so every arm of one portfolio shares it.
    val shareMaxLbd: Int = CLAUSE_SHARE_MAX_LBD,
    val shareMaxLen: Int = CLAUSE_SHARE_MAX_LEN,
    internal val reclamationWork: Long = CLAUSE_RECLAMATION_WORK,
    internal val reclamationScratchEntries: Int = CLAUSE_RECLAMATION_SCRATCH,
    private val booleanOnly: Boolean = false,
) {
    private var store = Store(0, booleanOnly)
    private var unitStore = UnitStore(0)
    private val storeRef = AtomicReference(store)
    private val unitStoreRef = AtomicReference(unitStore)
    private var nextSeq = 0L

    init {
        require(cap > 0)
        require(reclamationWork >= 0L && reclamationScratchEntries >= 0)
    }

    // isGlobal gives a nogood retention priority over filtered glue. A clause already pooled keeps the arm that
    // published it first. With stableGenerationOnly, a batch that could require compaction returns -1 unpublished.
    fun publish(
        batch: List<SharedClause>,
        origin: Int = NO_ORIGIN,
        isGlobal: Boolean = false,
        maxWork: Long = reclamationWork,
        maxScratchEntries: Int = reclamationScratchEntries,
        stableGenerationOnly: Boolean = false,
        cancelled: () -> Boolean = { false },
        charge: () -> Unit = {},
    ): Int = lock.withLock {
        if (stableGenerationOnly && batch.size > cap - store.size) return@withLock -1
        val budget = Budget(maxWork, maxScratchEntries, cancelled, charge)
        var published = 0
        try {
            budget.checkpoint()
            for (c in batch) {
                budget.step()
                if (booleanOnly && c.atomQuads.isNotEmpty()) continue
                if (store.contains(c.key, budget)) continue
                val isUnit = lengthOf(c) == 1
                if (store.size >= cap) compact(budget)
                if (store.size >= cap) continue
                if (store.size == store.capacity) grow(budget)
                if (isUnit && unitStore.size == unitStore.capacity) growUnits(budget)
                val seq = nextSeq + 1L
                store.append(c, isGlobal, origin, seq, budget)
                nextSeq = seq
                if (isUnit) unitStore.append(c, origin, seq)
                published++
            }
            budget.checkpoint()
        } catch (_: Stopped) {
            // The clauses published before the stop stay pooled.
        } finally {
            store.commitPublished()
            unitStore.commitPublished()
        }
        published
    }

    // Lock-free snapshot drain of entries published after `cursor` (monotonic sequence), bounded by `maxClauses`.
    fun drainSince(cursor: Long, maxClauses: Int = Int.MAX_VALUE): Drained {
        if (maxClauses <= 0) return Drained(emptyList(), emptyIntArray(), cursor)
        val snap = storeRef.load()
        val size = snap.publishedSize.load()
        if (size == 0) return Drained(emptyList(), emptyIntArray(), cursor)
        val lastSeq = snap.seqs[size - 1]
        if (cursor >= lastSeq) return Drained(emptyList(), emptyIntArray(), cursor)
        val from = firstIndexAfter(snap.seqs, size, cursor)
        if (from >= size) return Drained(emptyList(), emptyIntArray(), maxOf(cursor, lastSeq))
        val count = minOf(size - from, maxClauses)
        val advanced = snap.seqs[from + count - 1]
        return Drained(
            List(count) { snap.clause(from + it) },
            IntArray(count) { snap.origins[from + it] },
            advanced,
        )
    }

    // Lock-free snapshot drain of unit clauses (length 1) published after `cursor`, bounded by `maxClauses`.
    fun drainUnitsSince(cursor: Long, maxClauses: Int = Int.MAX_VALUE): Drained {
        if (maxClauses <= 0) return Drained(emptyList(), emptyIntArray(), cursor)
        val snap = unitStoreRef.load()
        val size = snap.publishedSize.load()
        if (size == 0) return Drained(emptyList(), emptyIntArray(), cursor)
        val lastSeq = snap.seqs[size - 1]
        if (cursor >= lastSeq) return Drained(emptyList(), emptyIntArray(), cursor)
        val from = firstIndexAfter(snap.seqs, size, cursor)
        if (from >= size) return Drained(emptyList(), emptyIntArray(), maxOf(cursor, lastSeq))
        val count = minOf(size - from, maxClauses)
        val advanced = snap.seqs[from + count - 1]
        return Drained(
            List(count) { snap.clause(from + it) },
            IntArray(count) { snap.origins[from + it] },
            advanced,
        )
    }

    private fun grow(budget: Budget) {
        val replacement = preparedStore(minOf(cap, maxOf(1, store.capacity * 2)), budget)
        for (i in 0 until store.size) {
            budget.step()
            replacement.append(store.clause(i), store.global[i], store.origins[i], store.seqs[i], budget)
        }
        budget.step()
        budget.checkpoint()
        replacement.commitPublished()
        store = replacement
        storeRef.store(replacement)
    }

    private fun growUnits(budget: Budget) {
        val nextCapacity = minOf(cap, maxOf(1, unitStore.capacity * 2))
        budget.reserve(UnitStore.scratchEntries(nextCapacity))
        val replacement = UnitStore(nextCapacity)
        for (i in 0 until unitStore.size) {
            budget.step()
            replacement.append(unitStore.clause(i), unitStore.origins[i], unitStore.seqs[i])
        }
        budget.step()
        budget.checkpoint()
        replacement.commitPublished()
        unitStore = replacement
        unitStoreRef.store(replacement)
    }

    private fun compact(budget: Budget) {
        val target = minOf(cap / 2, store.size / 2)
        // Allocate the full pool capacity so appending immediately after compaction does not trigger a second grow.
        val replacement = preparedStore(cap, budget)
        if (target == 0) {
            budget.step()
            budget.checkpoint()
            commitStores(replacement, UnitStore(0))
            return
        }
        val counts = IntArray(COMPACT_BUCKETS)
        for (i in 0 until store.size) {
            budget.step()
            counts[bucketOf(i)]++
        }
        var keptBeforeCut = 0
        var cutBucket = 0
        while (cutBucket < COMPACT_BUCKETS && keptBeforeCut + counts[cutBucket] < target) {
            keptBeforeCut += counts[cutBucket++]
        }
        val needInCut = target - keptBeforeCut
        val cutKeep = if (needInCut in 1 until counts[cutBucket] && !isExactBucket(cutBucket)) {
            selectFromMixedBucket(cutBucket, counts[cutBucket], needInCut, budget)
        } else {
            null
        }
        var cutKept = 0
        var unitCount = 0
        for (i in 0 until store.size) {
            budget.step()
            val bucket = bucketOf(i)
            val keep = when {
                bucket < cutBucket -> true
                bucket > cutBucket -> false
                cutKeep != null -> cutKeep[i]
                cutKept < needInCut -> {
                    cutKept++
                    true
                }
                else -> false
            }
            if (!keep) continue
            val clause = store.clause(i)
            replacement.append(clause, store.global[i], store.origins[i], store.seqs[i], budget)
            if (lengthOf(clause) == 1) unitCount++
        }
        val replacementUnits = if (unitCount == 0) UnitStore(0) else buildUnitsFrom(replacement, unitCount, budget)
        budget.step()
        budget.checkpoint()
        // Retiring only the optional pool references preserves previously drained clauses
        // and attached reasons. Cancellation before this checkpoint leaves the current snapshot intact.
        commitStores(replacement, replacementUnits)
    }

    private fun bucketOf(index: Int): Int {
        if (store.global[index]) return BUCKET_GLOBAL
        val clause = store.clause(index)
        val lbd = clause.lbd
        if (lbd < 0) return BUCKET_NEG_LBD
        if (lbd >= CLAUSE_COMPACT_FAST_LBD_BUCKETS) return BUCKET_OVERFLOW
        val len = lengthOf(clause).coerceIn(0, CLAUSE_COMPACT_FAST_LEN_BUCKETS - 1)
        return BUCKET_FAST_BASE + lbd * CLAUSE_COMPACT_FAST_LEN_BUCKETS + len
    }

    private fun selectFromMixedBucket(cutBucket: Int, count: Int, need: Int, budget: Budget): BooleanArray {
        budget.reserve(count.toLong() + store.size.toLong())
        val order = IntArray(count)
        var pos = 0
        for (i in 0 until store.size) {
            budget.step()
            if (bucketOf(i) == cutBucket) order[pos++] = i
        }
        sort(order, budget)
        val keep = BooleanArray(store.size)
        for (k in 0 until need) {
            budget.step()
            keep[order[k]] = true
        }
        return keep
    }

    private fun buildUnitsFrom(source: Store, unitCount: Int, budget: Budget): UnitStore {
        budget.reserve(UnitStore.scratchEntries(unitCount))
        val units = UnitStore(unitCount)
        for (i in 0 until source.size) {
            budget.step()
            val clause = source.clause(i)
            if (lengthOf(clause) == 1) units.append(clause, source.origins[i], source.seqs[i])
        }
        return units
    }

    private fun commitStores(nextStore: Store, nextUnits: UnitStore) {
        nextStore.commitPublished()
        nextUnits.commitPublished()
        store = nextStore
        unitStore = nextUnits
        storeRef.store(nextStore)
        unitStoreRef.store(nextUnits)
    }

    private fun preparedStore(capacity: Int, budget: Budget): Store {
        budget.reserve(Store.scratchEntries(capacity))
        return Store(capacity, booleanOnly)
    }

    private fun sort(order: IntArray, budget: Budget) {
        fun compare(left: Int, right: Int): Int {
            budget.step()
            val a = store.clause(left)
            val b = store.clause(right)
            return when {
                store.global[left] != store.global[right] -> if (store.global[left]) -1 else 1
                a.lbd != b.lbd -> a.lbd.compareTo(b.lbd)
                lengthOf(a) != lengthOf(b) -> lengthOf(a).compareTo(lengthOf(b))
                else -> left.compareTo(right)
            }
        }
        heapSort(
            order.size,
            follows = { a, b -> compare(order[a], order[b]) > 0 },
            swap = { a, b -> order[a] = order[b].also { order[b] = order[a] } },
            visit = { budget.step() },
        )
    }

    private class Store(val capacity: Int, private val booleanOnly: Boolean) {
        val clauses = arrayOfNulls<SharedClause>(capacity)
        val global = BooleanArray(capacity)
        val origins = IntArray(capacity)
        val seqs = LongArray(capacity)
        private val keyCapacity = if (capacity == 0) 0 else hashTableCapacity(capacity)
        private val keys = LongArray(keyCapacity)
        private val used = BooleanArray(keyCapacity)
        var size = 0
        val publishedSize = AtomicInt(0)

        fun clause(index: Int): SharedClause = checkNotNull(clauses[index])

        fun contains(key: Long, budget: Budget): Boolean = size > 0 && used[keySlot(key, budget)]

        private fun keySlot(key: Long, budget: Budget): Int {
            var index = fibonacciHash(key) and (keyCapacity - 1)
            while (true) {
                budget.step()
                if (!used[index] || keys[index] == key) return index
                index = (index + 1) and (keyCapacity - 1)
            }
        }

        fun append(clause: SharedClause, isGlobal: Boolean, origin: Int, seq: Long, budget: Budget) {
            val key = keySlot(clause.key, budget)
            if (clause.boolLits.isNotEmpty()) budget.step()
            if (!booleanOnly && clause.atomQuads.isNotEmpty()) budget.step()
            budget.step()
            keys[key] = clause.key
            used[key] = true
            val slot = size
            clauses[slot] = clause
            global[slot] = isGlobal
            origins[slot] = origin
            seqs[slot] = seq
            size = slot + 1
        }

        fun commitPublished() {
            publishedSize.store(size)
        }

        companion object {
            fun scratchEntries(capacity: Int): Long =
                if (capacity == 0) 0L else capacity.toLong() * 4L + hashTableCapacity(capacity).toLong() * 2L
        }
    }

    private class UnitStore(val capacity: Int) {
        val clauses = arrayOfNulls<SharedClause>(capacity)
        val origins = IntArray(capacity)
        val seqs = LongArray(capacity)
        var size = 0
        val publishedSize = AtomicInt(0)

        fun clause(index: Int): SharedClause = checkNotNull(clauses[index])

        fun append(clause: SharedClause, origin: Int, seq: Long) {
            val slot = size
            clauses[slot] = clause
            origins[slot] = origin
            seqs[slot] = seq
            size = slot + 1
        }

        fun commitPublished() {
            publishedSize.store(size)
        }

        companion object {
            fun scratchEntries(capacity: Int): Long = if (capacity == 0) 0L else capacity.toLong() * 3L
        }
    }

    private class Budget(
        private val maxWork: Long,
        private val maxScratchEntries: Int,
        private val cancelled: () -> Boolean,
        private val charge: () -> Unit,
    ) {
        private var work = 0L
        private var scratchEntries = 0
        private var countdown = 0

        init {
            require(maxWork >= 0L && maxScratchEntries >= 0)
        }

        fun step() {
            if (work >= maxWork) throw Stopped()
            if (countdown-- <= 0) checkpoint()
            charge()
            work++
        }

        fun checkpoint() {
            countdown = 255
            if (cancelled()) throw Stopped()
        }

        fun reserve(entries: Long) {
            step()
            if (entries > maxScratchEntries - scratchEntries) throw Stopped()
            var remaining = entries
            while (remaining-- > 0L) step()
            scratchEntries += entries.toInt()
            checkpoint()
        }
    }

    private class Stopped : RuntimeException()

    internal class Drained(val clauses: List<SharedClause>, val origins: IntArray, val cursor: Long)

    internal companion object {
        const val NO_ORIGIN = -1

        private const val BUCKET_GLOBAL = 0
        private const val BUCKET_NEG_LBD = 1
        private const val BUCKET_FAST_BASE = 2
        private const val BUCKET_OVERFLOW =
            BUCKET_FAST_BASE + CLAUSE_COMPACT_FAST_LBD_BUCKETS * CLAUSE_COMPACT_FAST_LEN_BUCKETS
        private const val COMPACT_BUCKETS = BUCKET_OVERFLOW + 1

        private fun isExactBucket(bucket: Int): Boolean =
            bucket in BUCKET_FAST_BASE until BUCKET_OVERFLOW &&
                ((bucket - BUCKET_FAST_BASE) % CLAUSE_COMPACT_FAST_LEN_BUCKETS) < CLAUSE_COMPACT_FAST_LEN_BUCKETS - 1

        private fun firstIndexAfter(seqs: LongArray, size: Int, cursor: Long): Int {
            if (cursor < seqs[0]) return 0
            var lo = 0
            var hi = size
            while (lo < hi) {
                val mid = (lo + hi) ushr 1
                if (seqs[mid] <= cursor) lo = mid + 1 else hi = mid
            }
            return lo
        }

        private fun lengthOf(c: SharedClause): Int = c.boolLits.size + c.atomQuads.size / SharedClause.QUAD
    }
}

// The `seen` key-set holds every key this arm has imported or exported, so it never re-imports its own clauses
// nor re-exports one twice; the pool de-dups globally on top.
internal class PoolClauseExchange(
    private val pool: SharedClausePool,
    private val origin: Int = SharedClausePool.NO_ORIGIN,
    private val tally: ContributionTally? = null,
    private val maxLbd: Int = pool.shareMaxLbd,
    private val maxLen: Int = pool.shareMaxLen,
    // Permanent clauses (incumbent objective bound, blocking nogoods) learned under assumptions or an
    // incumbent hold only under those pins, so sharing them globally is unsound.
    private val skipPermanent: Boolean = false,
    // An arm learning under pins derives Farkas nogoods that are not globally valid.
    private val shareGlobalNogoods: Boolean = true,
    private val meter: SharingMeter? = null,
    // Augmented searches append private Boolean variables above the shared model; only original-model
    // Boolean variables (< maxExportBoolVars) may leave the worker.
    private val maxExportBoolVars: Int = Int.MAX_VALUE,
    // Short-lived repair sessions import only unit clauses up to `maxSessionImports` instead of draining all glue.
    private val unitsOnly: Boolean = false,
    private val maxSessionImports: Int = Int.MAX_VALUE,
) : ClauseExchange {
    private var cursor = 0L
    private val seen = LongHashSet()
    private var sessionIdentity: Any? = null
    private var exportAdmissionCursor = 0L
    private var sessionImports = 0

    internal fun conditioned(): ClauseExchange {
        val exchange = PoolClauseExchange(
            pool,
            origin,
            tally,
            maxLbd,
            maxLen,
            skipPermanent = true,
            shareGlobalNogoods = false,
            meter = meter,
            maxExportBoolVars = maxExportBoolVars,
            unitsOnly = unitsOnly,
            maxSessionImports = maxSessionImports,
        )
        return object : ClauseExchange by exchange, ConditionedClauseExchange {}
    }

    private fun retainSession(session: PropagationSession) {
        if (sessionIdentity == null) {
            sessionIdentity = session.sharingIdentity
            meter?.clauseCount("sessions", 1L)
        }
    }

    override fun onRestart(session: PropagationSession) = meter.metered(SharingChannel.Clauses) {
        retainSession(session)
        val remainingImports = if (maxSessionImports == Int.MAX_VALUE) {
            Int.MAX_VALUE
        } else {
            (maxSessionImports - sessionImports).coerceAtLeast(0)
        }
        val drained = when {
            remainingImports == 0 -> null
            unitsOnly -> pool.drainUnitsSince(cursor, remainingImports)
            else -> pool.drainSince(cursor, remainingImports)
        }
        var imported = 0
        var duplicates = 0
        var interrupted = false
        val before = session.work
        var literalVisits = 0L
        val inspected = drained?.clauses?.size ?: 0
        if (drained != null && drained.clauses.isNotEmpty()) {
            session.chargeSharingWork(inspected.toLong())
            for (i in drained.clauses.indices) {
                val c = drained.clauses[i]
                // An arm's own clause, re-imported into a rebuilt session, earns it nothing.
                val from = drained.origins[i].takeIf { it != origin } ?: SharedClausePool.NO_ORIGIN
                if (seen.add(c.key)) {
                    literalVisits += c.boolLits.size + c.atomQuads.size / SharedClause.QUAD
                    if (session.tryImportClause(c, from)) {
                        imported++
                        sessionImports++
                    } else {
                        seen.remove(c.key)
                        interrupted = true
                        break
                    }
                } else {
                    duplicates++
                }
            }
            if (!interrupted) cursor = drained.cursor
        } else if (drained != null) {
            cursor = drained.cursor
        }
        meter?.clauseCount("inspected", inspected.toLong())
        meter?.clauseCount("translatedLiterals", literalVisits)
        meter?.clauseCount("importWork", session.work - before)
        meter?.clauseMemory(
            mapOf(
                "drainReferenceSlots" to inspected.toLong(),
                "drainOriginBytes" to (drained?.origins?.size ?: 0).toLong() * Int.SIZE_BYTES,
            ),
        )
        meter?.imported(SharingChannel.Clauses, imported, cursor)
        meter?.duplicates(SharingChannel.Clauses, duplicates)
        if (!interrupted) {
            countUses(session)
            export(session, retiring = false)
        }
    }

    override fun onSearchStart(session: PropagationSession) {
        // A fresh native store needs the pool's retained clauses, including this arm's old exports.
        // Rebinding assumptions on the same store preserves its imports and duplicate filter.
        if (sessionIdentity !== session.sharingIdentity) {
            cursor = 0L
            seen.release()
            sessionIdentity = session.sharingIdentity
            exportAdmissionCursor = 0L
            sessionImports = 0
            meter?.clauseCount("sessions", 1L)
        }
        onRestart(session)
    }

    override fun onSearchPause(session: PropagationSession) = meter.metered(SharingChannel.Clauses) {
        retainSession(session)
        if (!session.cancelRequested) {
            // Pause has no root-fixpoint settlement path, so keep it export-and-credit-only at every level.
            countUses(session)
            export(session, retiring = false)
        }
    }

    override fun onSearchEnd(session: PropagationSession) = onSearchPause(session)

    override fun onSearchClose(session: PropagationSession) = meter.metered(SharingChannel.Clauses) {
        if (sessionIdentity != null && sessionIdentity !== session.sharingIdentity) return@metered
        if (!session.cancelRequested) {
            countUses(session)
            export(session, retiring = true)
        }
        if (sessionIdentity == null || sessionIdentity === session.sharingIdentity) {
            sessionIdentity = null
            cursor = 0L
            exportAdmissionCursor = 0L
            sessionImports = 0
            seen.release()
            meter?.clauseMemory(mapOf("seenKeys" to 0L, "seenCapacityBytes" to 0L))
        }
    }

    private fun countUses(session: PropagationSession) {
        if (tally == null && meter == null) return
        session.drainImportUses { from, uses ->
            tally?.note(Contribution.Clause, from, uses.toDouble())
            meter?.clauseCount("uses", uses)
        }
    }

    // Bypasses the LBD/length filter.
    override fun publishGlobal(clause: SharedClause) {
        if (!shareGlobalNogoods || !withinExportBoolVars(clause)) return
        meter.metered(SharingChannel.Clauses) {
            if (seen.add(clause.key)) {
                val published = pool.publish(listOf(clause), origin, isGlobal = true)
                meter?.exported(SharingChannel.Clauses, published)
            }
        }
    }

    // Safe at any decision level: read-only on the trail.
    private fun export(session: PropagationSession, retiring: Boolean) {
        if (session.withholdsExports) return
        val sameSession = sessionIdentity === session.sharingIdentity
        val since = if (sameSession) exportAdmissionCursor else 0L
        val candidates = exportCandidates(session, since) ?: return
        if (sameSession) exportAdmissionCursor = session.exportedLearnedAdmissions
        if (retiring && candidates.isNotEmpty() &&
            !seen.canAddWithoutGrowing(candidates.size)
        ) {
            val published = pool.publish(candidates, origin,
                isGlobal = false,
                maxWork = pool.reclamationWork,
                maxScratchEntries = pool.reclamationScratchEntries,
                stableGenerationOnly = true,
                cancelled = { session.cancelRequested },
                charge = { session.chargeSharingWork(1L) },
            )
            if (published >= 0) {
                meter?.exported(SharingChannel.Clauses, published)
                return
            }
        }
        val fresh = candidates.filter { seen.add(it.key) }
        val published = if (fresh.isEmpty()) 0 else pool.publish(
            fresh,
            origin,
            cancelled = { session.cancelRequested },
            charge = { session.chargeSharingWork(1L) },
        )
        meter?.exported(SharingChannel.Clauses, published)
    }

    private fun exportLookup(): ((Long) -> Boolean?)? {
        if (seen.isEmpty()) return null
        return { key ->
            val known = key in seen
            if (known) meter?.clauseCount("exportDuplicates", 1L)
            known
        }
    }

    private fun exportCandidates(session: PropagationSession, minAdmissionKey: Long): List<SharedClause>? {
        val exported = session.exportGlueClausesBounded(
            maxLbd,
            maxLen,
            skipPermanent,
            alreadyShared = exportLookup(),
            minAdmissionKey = minAdmissionKey,
            cancelled = { session.cancelRequested },
        ) ?: return null
        return if (maxExportBoolVars == Int.MAX_VALUE) exported else exported.filter(::withinExportBoolVars)
    }

    private fun withinExportBoolVars(clause: SharedClause): Boolean =
        clause.boolLits.all { Lit.variable(it) < maxExportBoolVars }
}
