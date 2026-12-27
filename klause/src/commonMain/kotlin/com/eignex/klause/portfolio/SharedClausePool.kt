package com.eignex.klause.portfolio

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.ClauseExchange
import com.eignex.klause.propagation.ConditionedClauseExchange
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.stats.SharingChannel
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.storage.hashTableCapacity
import com.eignex.util.concurrent.Mutex
import com.eignex.util.hash.fibonacciHash

// Append-only, de-duplicated pool of learned nogoods shared across the backtrack arms of one problem. Across
// segments it is also the memory that survives a backtrack arm's handle being rebuilt, so even a single lane
// uses it, with a no-op lock.
//
// A publish that would overflow cap first compacts the pool to half, keeping globally published nogoods ahead of
// the best glue by (LBD, length), so publishing keeps working for the whole solve. Compaction bumps a generation
// stamp in the high bits of every cursor: an older cursor re-drains the whole pool, and the arm-side `seen` set
// makes that re-drain duplicate-free, so eviction never loses or double-registers a clause. Evicted keys leave the
// de-dup set, so a re-derived clause can re-enter.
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
    private var generation = 0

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
                if (store.size >= cap) compact(budget)
                if (store.size >= cap) continue
                if (store.size == store.capacity) grow(budget)
                store.append(c, isGlobal, origin, budget)
                published++
            }
            budget.checkpoint()
        } catch (_: Stopped) {
            // The clauses published before the stop stay pooled.
        }
        published
    }

    // A cursor from an older generation restarts at index 0.
    fun drainSince(cursor: Long): Drained = lock.withLock {
        val from = if (generationOf(cursor) == generation) indexOf(cursor) else 0
        val size = store.size
        val advanced = cursorOf(generation, size)
        if (from >= size) {
            Drained(emptyList(), emptyIntArray(), advanced)
        } else {
            Drained(List(size - from) { store.clause(from + it) },
                IntArray(size - from) { store.origins[from + it] }, advanced)
        }
    }

    private fun grow(budget: Budget) {
        val replacement = preparedStore(minOf(cap, maxOf(1, store.capacity * 2)), budget)
        for (i in 0 until store.size) {
            budget.step()
            replacement.append(store.clause(i), store.global[i], store.origins[i], budget)
        }
        budget.step()
        budget.checkpoint()
        store = replacement
    }

    private fun compact(budget: Budget) {
        budget.reserve(store.size * 2L)
        val order = IntArray(store.size) {
            budget.step()
            it
        }
        sort(order, budget)
        val target = minOf(cap / 2, store.size / 2)
        val replacement = preparedStore(target, budget)
        val keep = BooleanArray(store.size)
        for (i in order) {
            budget.step()
            if (replacement.size >= target) break
            replacement.append(store.clause(i), store.global[i], store.origins[i], budget)
            keep[i] = true
        }
        // Restore insertion order without retaining another set of payload or index arrays.
        var next = 0
        for (i in keep.indices) {
            budget.step()
            if (!keep[i]) continue
            replacement.clauses[next] = store.clause(i)
            replacement.global[next] = store.global[i]
            replacement.origins[next++] = store.origins[i]
        }
        budget.step()
        budget.checkpoint()
        // Retiring only the optional pool references preserves previously drained clauses
        // and attached reasons. Cancellation before this checkpoint leaves the generation intact.
        store = replacement
        generation++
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
        fun sift(start: Int, end: Int) {
            var root = start
            while (root * 2 + 1 < end) {
                budget.step()
                var child = root * 2 + 1
                if (child + 1 < end && compare(order[child], order[child + 1]) < 0) child++
                if (compare(order[root], order[child]) >= 0) break
                val value = order[root]
                order[root] = order[child]
                order[child] = value
                root = child
            }
        }
        for (i in order.size / 2 - 1 downTo 0) sift(i, order.size)
        for (end in order.lastIndex downTo 1) {
            budget.step()
            val value = order[0]
            order[0] = order[end]
            order[end] = value
            sift(0, end)
        }
    }

    private class Store(val capacity: Int, private val booleanOnly: Boolean) {
        val clauses = arrayOfNulls<SharedClause>(capacity)
        val global = BooleanArray(capacity)
        val origins = IntArray(capacity)
        private val keyCapacity = if (capacity == 0) 0 else hashTableCapacity(capacity)
        private val keys = LongArray(keyCapacity)
        private val used = BooleanArray(keyCapacity)
        var size = 0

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

        fun append(clause: SharedClause, isGlobal: Boolean, origin: Int, budget: Budget) {
            val key = keySlot(clause.key, budget)
            if (clause.boolLits.isNotEmpty()) budget.step()
            if (!booleanOnly && clause.atomQuads.isNotEmpty()) budget.step()
            budget.step()
            keys[key] = clause.key
            used[key] = true
            clauses[size] = clause
            global[size] = isGlobal
            origins[size++] = origin
        }

        companion object {
            fun scratchEntries(capacity: Int): Long =
                if (capacity == 0) 0L else capacity.toLong() * 3L + hashTableCapacity(capacity).toLong() * 2L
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

        private fun cursorOf(generation: Int, index: Int): Long = (generation.toLong() shl 32) or index.toLong()
        private fun generationOf(cursor: Long): Int = (cursor ushr 32).toInt()
        private fun indexOf(cursor: Long): Int = cursor.toInt()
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
) : ClauseExchange {
    private var cursor = 0L
    private val seen = LongHashSet()
    private var sessionIdentity: Any? = null
    private var exportAdmissionCursor = 0L

    internal fun conditioned(): ClauseExchange {
        val exchange = PoolClauseExchange(pool, origin, tally, maxLbd, maxLen,
            skipPermanent = true, shareGlobalNogoods = false, meter = meter, maxExportBoolVars = maxExportBoolVars)
        return object : ClauseExchange by exchange, ConditionedClauseExchange {}
    }

    private fun retainSession(session: PropagationSession) {
        if (sessionIdentity == null) {
            sessionIdentity = session.sharingIdentity
            meter?.clauseCount("sessions", 1L)
        }
    }

    override fun onRestart(session: PropagationSession) = metered {
        retainSession(session)
        val drained = pool.drainSince(cursor)
        var imported = 0
        var duplicates = 0
        var interrupted = false
        val before = session.work
        session.chargeSharingWork(drained.clauses.size.toLong())
        var literalVisits = 0L
        for (i in drained.clauses.indices) {
            val c = drained.clauses[i]
            // An arm's own clause, re-imported into a rebuilt session, earns it nothing.
            val from = drained.origins[i].takeIf { it != origin } ?: SharedClausePool.NO_ORIGIN
            if (seen.add(c.key)) {
                literalVisits += c.boolLits.size + c.atomQuads.size / SharedClause.QUAD
                if (session.tryImportClause(c, from)) {
                    imported++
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
        meter?.clauseCount("inspected", drained.clauses.size.toLong())
        meter?.clauseCount("translatedLiterals", literalVisits)
        meter?.clauseCount("importWork", session.work - before)
        meter?.clauseMemory(mapOf("drainReferenceSlots" to drained.clauses.size.toLong(),
            "drainOriginBytes" to drained.origins.size.toLong() * Int.SIZE_BYTES))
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
            meter?.clauseCount("sessions", 1L)
        }
        onRestart(session)
    }

    override fun onSearchPause(session: PropagationSession) = metered {
        retainSession(session)
        if (!session.cancelRequested) {
            // Pause has no root-fixpoint settlement path, so keep it export-and-credit-only at every level.
            countUses(session)
            export(session, retiring = false)
        }
    }

    override fun onSearchEnd(session: PropagationSession) = metered {
        retainSession(session)
        if (!session.cancelRequested) {
            countUses(session)
            export(session, retiring = false)
        }
    }

    override fun onSearchClose(session: PropagationSession) = metered {
        if (sessionIdentity != null && sessionIdentity !== session.sharingIdentity) return@metered
        if (!session.cancelRequested) {
            countUses(session)
            export(session, retiring = true)
        }
        if (sessionIdentity == null || sessionIdentity === session.sharingIdentity) {
            sessionIdentity = null
            cursor = 0L
            exportAdmissionCursor = 0L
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
        metered {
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
            cancelled = { session.cancelRequested },
            minAdmissionKey = minAdmissionKey,
        ) ?: return null
        return if (maxExportBoolVars == Int.MAX_VALUE) exported else exported.filter(::withinExportBoolVars)
    }

    private fun withinExportBoolVars(clause: SharedClause): Boolean =
        clause.boolLits.all { Lit.variable(it) < maxExportBoolVars }

    private inline fun metered(crossinline block: () -> Unit) {
        val m = meter
        if (m == null) block() else m.timed(SharingChannel.Clauses) { block() }
    }
}
