package com.eignex.klause.solver.search

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.GenerationMarks
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap

// Flat primitive-array learned-clause store with 2-watched literals, blocker literals, binary-clause fast paths,
// O(1) LBD-tier reduction buckets, trail-synchronized permanent-clause tracking, and incremental 3-phase reclamation.
@InternalKlauseApi
class FlatLearnedClauseStore(
    private val glueLbd: Int,
    private val charge: WorkMeter? = null,
    private val meterSource: (() -> WorkMeter?)? = null,
) : WatchedLiteralPool(MAX_DENSE_CLAUSE_LITERAL, initialDense = 0) {
    private val midLbd = maxOf(glueLbd, DEFAULT_MID_LBD)

    // One row per clause id, retired ones included until their id is recycled. A retired clause has no serial, so its
    // admission key records the retirement order instead.
    private val rows = LearnedPolicyRows(Column.COUNT, objectColumns = false, reserve = false)

    // The columns this store adds to the shared policy columns.
    private object Column {
        const val HASH = 6
        const val SIG_NEXT = 7
        const val SIG_PREV = 8
        const val BUCKET_PREV = 9
        const val BUCKET_NEXT = 10
        const val BUCKET = 11
        const val USE_EPOCH = 12
        const val COUNT = 13
    }

    // What watching, implying and undoing a literal touch stays out of the rows, in one dense array a field: reaching a
    // row costs several cache misses once a search holds many clauses.
    private val coreIds = DynamicBits()
    private var markBits = ByteArray(0)

    // How many current assignments cite each clause as their reason.
    private var reasonCounts = IntArray(0)

    // Clause c has the posting indices of its two watched literals at 2c and 2c + 1, kept aligned across watch-list
    // swaps and compactions so watch replacement is O(1).
    private var watchPositions = IntArray(0)

    // Store-local mark bits occupying the two LearnedRowStage positions unused by FlatLearnedClauseStore's dense
    // markBits cache (16 = PURE_BOOL, 64 = MISMATCHED_LEVEL_PIN). All other mark bits come from LearnedRowStage.
    private object StoreMark {
        const val ATTACHED = 16
        const val FREED = 64
    }

    // Order-independent signature hash table for clause deduplication, with doubly-linked chains for O(1) unlink.
    // Heads encode id + 1 so growing the table needs no eager fill pass.
    private var sigHead = IntArray(LEARNED_INITIAL_SIG_CAPACITY)
    private var migratingHead: IntArray? = null
    private var migratingSlot = 0
    private var sigCount = 0

    // Intrusive doubly-linked LBD-tier buckets over reducible clause ids (oldest at head, newest at tail).
    // Bands: 0 = MID_USED, 1 = MID_IDLE, 2 = LOCAL. Higher band/LBD/age are evicted first.
    private val bucketHead = IntArray(NUM_BUCKETS) { -1 }
    private val bucketTail = IntArray(NUM_BUCKETS) { -1 }

    private val watchScan = WatchScan()
    private val watchOrder = WatchOrder()
    private val unitClauses = IntArrayList()
    private var unitRead = 0
    private var unitWrite = 0
    private val freeClauseIds = IntArrayList()

    // Permanent non-unit clauses with a witness-level-tracked cursor so unassignedPermanentLiteral is amortized O(1).
    // Root-satisfied clauses leave the active scan list; non-root witnesses push strict prefix maxima of their
    // witness level onto the rewind stack so backtracking rewinds only to the first affected clause. Each complete
    // block of 2^PERMANENT_WITNESS_BLOCK_SHIFT clauses caches its max witness level and trail level stamp so rewound
    // blocks whose witnesses survived backtracking are skipped in O(1).
    private val permanentClauses = IntArrayList()
    private val permanentWitness = IntArrayList()
    private var permanentCursor = 0
    private var permanentLitOffset = 2
    private var permanentUnassigned = -1
    private var permanentSettledLevel = -1
    private val permanentRewindLevel = IntArrayList()
    private val permanentRewindCursor = IntArrayList()
    private val permanentBlockMaxLevel = IntArrayList()
    private val permanentBlockStamp = LongArrayList()
    private var permanentBlockTrail: SearchTrail? = null

    // Reusable scratch for O(k) LBD recomputation and clause equality checks.
    private val marks = GenerationMarks(16)
    private val storedMarks = GenerationMarks(16)

    // Incremental reduction cursor kept consistent across bucket unlinks.
    internal var capActive = false
    internal var capBucket = -1
    internal var capCursor = -1
    internal var capBoundary = -1L
    var capRemaining = 0
    internal var capUseEpoch = 0L
    internal var capDropped = false
    private var prevReductionEpoch = -1L
    private var agingBucket = -1
    private var agingCursor = -1
    private var demotionPending = false
    private var agingDue = false

    // Incremental 3-phase reclamation state (resumable across bounded reclamation windows).
    private var reclaimPhase = RECLAIM_IDLE
    private var reclaimIdBoundary = 0
    private var reclaimRetireCutoff = 0L
    private var reclaimDenseLimit = 0
    private var reclaimWatchIdx = 0
    private var reclaimWatchListCursor = -1
    private var reclaimSparse: SparseWatch? = null
    private var reclaimUnitCursor = 0
    private var reclaimClauseCursor = 0

    // The intrusive list keeps the sweep position stable across sparse map growth and deletion.
    private class SparseWatch(val key: Int, var next: SparseWatch?) {
        val entries = LongArrayList(INITIAL_WATCH_CAPACITY)
        var previous: SparseWatch? = null
    }

    private var sparseHead: SparseWatch? = null
    private var sparseIndex: MutableIntObjectMap<SparseWatch>? = null

    override fun sparseList(literal: Int, create: Boolean): LongArrayList? {
        if (!create) return sparseIndex?.get(literal)?.entries
        val index = sparseIndex ?: MutableIntObjectMap<SparseWatch>().also { sparseIndex = it }
        return index.getOrPut(literal) {
            SparseWatch(literal, sparseHead).also {
                sparseHead?.previous = it
                sparseHead = it
            }
        }.entries
    }

    private fun removeSparse(literal: Int) {
        val node = sparseIndex?.get(literal) ?: return
        if (reclaimSparse === node) {
            reclaimSparse = node.next
            if (reclaimWatchIdx >= reclaimDenseLimit) reclaimWatchListCursor = -1
        }
        if (sparseHead === node) sparseHead = node.next
        node.previous?.next = node.next
        node.next?.previous = node.previous
        sparseIndex?.remove(literal)
    }

    private var nextSerial = 0L
    private var nextRetireSerial = 0L
    var size = 0
        private set
    private var permanentCount = 0
    var retiredSlots = 0
        private set
    val unitCount: Int get() = unitClauses.size
    var useEpoch = 0L
        private set
    var watchVisits = 0L
        private set
    var lastPropagatedTrail = 0
        private set
    var signatureUnlinkVisits = 0L
        private set

    private fun activeMeter(): WorkMeter? = charge ?: meterSource?.invoke()

    val allocatedSlots: Int get() = rows.size
    val usedLiteralInts: Int
        get() = (0 until clauses.size step ClausePages.PAGE_SIZE).sumOf { clauses.pageOrNull(it)?.slab?.size ?: 0 }
    val hasPermanent: Boolean get() = permanentClauses.size > 0
    val reclaimActive: Boolean get() = reclaimPhase != RECLAIM_IDLE

    private fun hasMark(id: Int, mark: Int): Boolean = markBits[id].toInt() and mark != 0

    private fun addMark(id: Int, mark: Int) {
        markBits[id] = (markBits[id].toInt() or mark).toByte()
    }

    private fun clearMark(id: Int, mark: Int) {
        markBits[id] = (markBits[id].toInt() and mark.inv()).toByte()
    }

    // True on the first mark of the clause's lifetime.
    private fun markOnce(id: Int, mark: Int): Boolean {
        if (hasMark(id, mark)) return false
        addMark(id, mark)
        return true
    }

    fun isRetired(id: Int): Boolean = hasMark(id, LearnedRowStage.RETIRED)
    fun isPermanent(id: Int): Boolean = rows[id, LearnedRowColumn.PERMANENT] == 1
    fun isAttached(id: Int): Boolean = hasMark(id, StoreMark.ATTACHED)
    fun isPendingAttach(id: Int): Boolean = hasMark(id, LearnedRowStage.PENDING_ATTACH)
    fun isPendingRecheck(id: Int): Boolean = hasMark(id, LearnedRowStage.RECHECK_QUEUED)
    fun setPendingAttach(id: Int) = addMark(id, LearnedRowStage.PENDING_ATTACH)
    fun clearPendingAttach(id: Int) = clearMark(id, LearnedRowStage.PENDING_ATTACH)
    fun setPendingRecheck(id: Int) = addMark(id, LearnedRowStage.RECHECK_QUEUED)
    fun clearPendingRecheck(id: Int) = clearMark(id, LearnedRowStage.RECHECK_QUEUED)
    fun markAsserted(id: Int): Boolean = markOnce(id, LearnedRowStage.ASSERTED)
    fun markConsumed(id: Int): Boolean = markOnce(id, LearnedRowStage.CONSUMED)
    fun lbdOf(id: Int): Int = rows[id, LearnedRowColumn.LBD]
    private fun reasonCountOf(id: Int): Int = reasonCounts[id]
    fun lengthOf(id: Int): Int = clauses.length(id)
    fun incrementReasonCount(id: Int) {
        reasonCounts[id]++
    }

    fun decrementReasonCount(id: Int) {
        reasonCounts[id]--
    }

    fun explanationOf(id: Int): SearchExplanation {
        chargeExplanation(id)
        return copyExplanation(id)
    }

    fun chargeExplanation(id: Int) {
        activeMeter()?.charge(lengthOf(id).toLong() + 4L)
    }

    fun copyExplanation(id: Int): SearchExplanation = SearchExplanation(clauses[id])

    // Returns clauseId when newly inserted, or -1 when empty or already present.
    fun add(literals: IntArray, lbd: Int): Int {
        val encoded = addOrFind(literals, lbd)
        return if (encoded >= 0 && (encoded and EXISTING_BIT) == 0) encoded else -1
    }

    // Returns encoded result: bit 31 clear = newly inserted clauseId, bit 31 set = existing clauseId, -1 = empty.
    fun addOrFind(literals: IntArray, lbd: Int): Int = findOrAdd(literals, lbd, permanent = false)

    // Returns encoded result: bit 31 clear = newly inserted clauseId, bit 31 set = existing clauseId, -1 = empty.
    fun addPermanent(literals: IntArray, lbd: Int): Int = findOrAdd(literals, lbd, permanent = true)

    fun isExistingResult(encoded: Int): Boolean = (encoded and EXISTING_BIT) != 0
    fun decodeClauseId(encoded: Int): Int = encoded and CLAUSE_ID_MASK

    private fun findOrAdd(literals: IntArray, lbd: Int, permanent: Boolean): Int {
        if (literals.isEmpty()) return -1
        val meter = activeMeter()
        var hash = 0
        for (literal in literals) {
            meter?.charge(1L)
            hash += mix(literal)
        }
        hash = hash * 31 + literals.size
        var existing = findSignature(sigHead, hash, literals, meter)
        val old = migratingHead
        if (existing < 0 && old != null) existing = findSignature(old, hash, literals, meter)
        if (existing >= 0) {
            if (permanent && !isPermanent(existing)) promoteToPermanent(existing)
            return existing or EXISTING_BIT
        }

        // All interruptible work precedes reserving the id or publishing any part of the insertion.
        advanceSignatures(meter)
        meter?.charge(literals.size.toLong() + 16L)
        val reuseFree = reclaimPhase == RECLAIM_IDLE && freeClauseIds.size > 0
        val id = if (reuseFree) freeClauseIds[freeClauseIds.size - 1] else rows.size
        if (reuseFree) {
            freeClauseIds.truncateTo(freeClauseIds.size - 1)
            rows.renew(id, lbd, permanent, nextSerial++)
        } else {
            val held = markBits.size
            val grown = if (id < held) held else maxOf(id + 1, held * 2)
            meter?.charge(rows.growthWork + if (grown == held) 0L else (held.toLong() + grown) * DENSE_SLOTS)
            if (grown != held) {
                markBits = markBits.copyOf(grown)
                reasonCounts = reasonCounts.copyOf(grown)
                watchPositions = watchPositions.copyOf(2 * grown)
            }
            rows.add(0, lbd, permanent, OWN_ORIGIN, nextSerial++, null)
        }
        clauses.addAt(id, literals)

        val row = rows.rowValues(id)
        val at = rows.rowOffset(id)
        row[at + Column.USE_EPOCH] = -1
        row[at + Column.HASH] = hash
        row[at + Column.BUCKET_PREV] = -1
        row[at + Column.BUCKET_NEXT] = -1
        row[at + Column.BUCKET] = -1
        coreIds[id] = false
        reasonCounts[id] = 0
        markBits[id] = 0
        forgetWatches(id)

        linkSignature(id, hash)
        if (permanent) {
            permanentCount++
            keepPermanently(id)
        } else if (literals.size == 1 || lbd <= glueLbd) {
            settle(id)
        } else {
            val tier = if (lbd <= midLbd) ClauseTier.MID else ClauseTier.LOCAL
            row[at + LearnedRowColumn.TIER] = tier.ordinal
            linkBucket(id, bucketIndex(tier, used = false, lbd))
        }
        size++
        return id
    }

    // Core clauses stay out of the reduction buckets for their entire remaining lifetime.
    private fun settle(id: Int) {
        rows[id, LearnedRowColumn.TIER] = ClauseTier.CORE.ordinal
        coreIds.set(id)
    }

    private fun forgetWatches(id: Int) {
        watchPositions[2 * id] = -1
        watchPositions[2 * id + 1] = -1
    }

    private fun promoteToPermanent(id: Int) {
        if (isPermanent(id)) return
        permanentCount++
        rows[id, LearnedRowColumn.PERMANENT] = 1
        unlinkBucket(id)
        keepPermanently(id)
    }

    private fun keepPermanently(id: Int) {
        settle(id)
        if (lengthOf(id) >= 2) {
            permanentClauses.add(id)
            permanentWitness.add(-1)
        }
    }

    fun beginUseWindow(): Long = useEpoch++

    fun onRetraction(decisionLevel: Int) {
        watchScan.reset()
        watchOrder.reset()
        unitRead = 0
        unitWrite = 0
        var top = permanentRewindLevel.size - 1
        while (top >= 0 && permanentRewindLevel[top] > decisionLevel) {
            permanentCursor = permanentRewindCursor[top]
            top--
        }
        permanentRewindLevel.truncateTo(top + 1)
        permanentRewindCursor.truncateTo(top + 1)
        resetPermanentLitScan()
    }

    fun isProtected(id: Int): Boolean =
        hasMark(id, LearnedRowStage.RETIRED or LearnedRowStage.PENDING_ATTACH) || isPermanent(id) ||
            lengthOf(id) == 1 || lbdOf(id) <= glueLbd || reasonCountOf(id) > 0

    fun retire(id: Int, budget: ReclamationPreparation) {
        check(
            !isPermanent(id) &&
                !hasMark(id, LearnedRowStage.RETIRED or LearnedRowStage.PENDING_ATTACH) &&
                reasonCountOf(id) == 0,
        )
        budget.fund(LEARNED_RETIRE_WORK)
        retireUnchecked(id)
    }

    fun retireScoped(id: Int) {
        check(!isPermanent(id)) { "permanent root-valid lemmas are not retired when a binding ends" }
        check(reasonCountOf(id) == 0)
        retireUnchecked(id)
    }

    fun sweepRetiredUnits() {
        unitRead = 0
        unitWrite = 0
        if (unitClauses.size == 0) return
        unitClauses.compactRetiredIds { id -> id < 0 || isRetired(id) }
    }

    private fun retireUnchecked(id: Int) {
        if (watchOrder.clause == id) watchOrder.reset()
        unlinkBucket(id)
        unlinkSignature(id)
        addMark(id, LearnedRowStage.RETIRED)
        clauses.release(id)
        forgetWatches(id)
        rows.setAdmission(id, nextRetireSerial++)
        size--
        retiredSlots++
    }

    // Resets all storage when no live clauses remain (for example after retiring a binding scope with empty base).
    fun clearAll() {
        check(size == 0)
        clauses.trimTo(0)
        rows.truncateTo(0)
        coreIds.reset()
        permanentCount = 0
        retiredSlots = 0
        sigCount = 0
        sigHead.fill(0)
        migratingHead = null
        migratingSlot = 0
        bucketHead.fill(-1)
        bucketTail.fill(-1)
        unitClauses.clear()
        watchScan.reset()
        watchOrder.reset()
        unitRead = 0
        unitWrite = 0
        permanentClauses.clear()
        permanentWitness.clear()
        permanentCursor = 0
        resetPermanentLitScan()
        permanentRewindLevel.clear()
        permanentRewindCursor.clear()
        permanentBlockMaxLevel.clear()
        permanentBlockStamp.clear()
        permanentBlockTrail = null
        freeClauseIds.clear()
        clearDenseWatches()
        sparseHead = null
        sparseIndex = null
        capActive = false
        agingBucket = -1
        agingCursor = -1
        demotionPending = false
        agingDue = false
        prevReductionEpoch = -1L
        reclaimPhase = RECLAIM_IDLE
        reclaimDenseLimit = 0
        reclaimWatchListCursor = -1
        reclaimSparse = null
    }

    // Steps the LBD-tier reduction pass within [budget], retiring eligible clauses worst-tier / highest-LBD /
    // newest-first. Invokes [onReductionStarted] immediately on the first retirement of a pass so an interrupted
    // attempt still records the reduction.
    fun reduceToCap(
        cap: Int,
        budget: ReclamationPreparation,
        onReductionStarted: () -> Unit,
        onRetired: (Int) -> Unit,
    ) {
        val learnedCount = size - permanentCount
        if (!capActive) {
            if (agingBucket >= 0 || (learnedCount <= cap && agingDue)) ageMidUsed(budget)
            if (learnedCount <= cap) return
            budget.fund(8L)
            capActive = true
            capBucket = NUM_BUCKETS - 1
            capBoundary = nextSerial - 1L
            capRemaining = learnedCount - cap
            capUseEpoch = beginUseWindow()
            capDropped = false
            capCursor = bucketTail[capBucket]
        }
        while (capRemaining > 0) {
            while (capCursor < 0) {
                capBucket--
                if (capBucket < 0) {
                    capActive = false
                    prevReductionEpoch = capUseEpoch
                    agingDue = true
                    return
                }
                capCursor = bucketTail[capBucket]
            }
            val id = capCursor
            budget.fund(1L)
            val prev = rows[id, Column.BUCKET_PREV]
            if (rows.admission(id) <= capBoundary && !isProtected(id) && useEpochOf(id) < capUseEpoch) {
                retire(id, budget)
                onRetired(id)
                if (!capDropped) {
                    capDropped = true
                    onReductionStarted()
                }
                capRemaining--
            }
            // unlinkBucket inside retire already advances capCursor when id was retired; otherwise step manually.
            if (capCursor == id) capCursor = prev
        }
        capActive = false
        prevReductionEpoch = capUseEpoch
        ageMidUsed(budget)
    }

    // Demotes stale MID_USED clauses untouched across the prior reduction window back to MID_IDLE or LOCAL.
    private fun ageMidUsed(budget: ReclamationPreparation) {
        if (prevReductionEpoch < 0L) return
        if (agingBucket < 0) {
            agingDue = false
            agingBucket = MAX_TRACKED_LBD - 1
            agingCursor = bucketTail[agingBucket]
        }
        while (agingBucket >= 0) {
            if (agingCursor < 0) {
                agingBucket--
                if (agingBucket >= 0) agingCursor = bucketTail[agingBucket]
                continue
            }
            val id = agingCursor
            if (!demotionPending) budget.fund(1L)
            // A clause can be used again between paying for inspection and funding the move.
            if (useEpochOf(id) < prevReductionEpoch) {
                demotionPending = true
                budget.fund(1L)
                val lbd = lbdOf(id)
                moveBucket(id, if (lbd <= midLbd) ClauseTier.MID else ClauseTier.LOCAL, used = false, lbd)
            } else {
                demotionPending = false
                agingCursor = rows[id, Column.BUCKET_PREV]
            }
        }
    }

    @Suppress("LongParameterList")
    private fun orderLearnedWatches(
        id: Int,
        literals: IntArray,
        start: Int,
        end: Int,
        host: ClauseWatchHost,
        cancelled: () -> Boolean,
        trailSize: Int,
        meter: WorkMeter?,
    ): Boolean = orderWatches(
        literals, start, end, host, stopped = cancelled, order = watchOrder, clause = id,
        trailSize = trailSize, charge = { meter?.charge(it) },
    )

    fun attach(
        id: Int,
        host: ClauseWatchHost,
        cancelled: () -> Boolean = { false },
        trailSize: Int = -1,
        meter: WorkMeter? = activeMeter(),
    ): ComponentResult {
        val clause = clauses.pageFor(id)
        val literals = clause.slab
        val start = clause.offsets[id and ClausePages.PAGE_MASK]
        val len = clause.lengths[id and ClausePages.PAGE_MASK]
        meter?.charge(if (len == 1) 4L else 8L)
        if (!orderLearnedWatches(id, literals, start, start + len, host, cancelled, trailSize, meter)) {
            return ComponentResult.Indeterminate
        }
        val l0 = literals[start]
        if (len == 1) {
            addMark(id, StoreMark.ATTACHED)
            val truth0 = host.truth(l0)
            if (truth0 == true) {
                // Level-0 unit assignments are never retracted, so they do not need re-propagation on backjump.
                if (host.levelOf(l0) > 0) unitClauses.add(id)
                return ComponentResult.Consistent
            }
            if (truth0 == false) {
                unitClauses.add(id)
                return conflict(id, host)
            }
            val result = imply(id, l0, host)
            if (result !is ComponentResult.Consistent || host.truth(l0) != true || host.levelOf(l0) > 0) {
                unitClauses.add(id)
            }
            return result
        }
        val l1 = literals[start + 1]
        val binary = len == 2
        watchPositions[2 * id] = addWatch(l0, blocker = l1, clause = id, binary = binary)
        watchPositions[2 * id + 1] = addWatch(l1, blocker = l0, clause = id, binary = binary)
        addMark(id, StoreMark.ATTACHED)
        return deduceFromWatches(id, l0, l1, host)
    }

    @Suppress("LongParameterList")
    fun recheck(
        id: Int,
        host: ClauseWatchHost,
        preserveReason: ((Int) -> Unit)? = null,
        cancelled: () -> Boolean = { false },
        trailSize: Int = -1,
        meter: WorkMeter? = activeMeter(),
        trail: SearchTrail? = null,
    ): ComponentResult {
        if (isRetired(id)) return ComponentResult.Consistent
        if (!isAttached(id)) return attach(id, host, cancelled, trailSize, meter)
        val clause = clauses.pageFor(id)
        val literals = clause.slab
        val start = clause.offsets[id and ClausePages.PAGE_MASK]
        val len = clause.lengths[id and ClausePages.PAGE_MASK]
        if (len == 1) {
            meter?.charge(1L)
            watchVisits++
            val lit = literals[start]
            val truth = if (trail != null) trail.literalTruth(lit) else host.truth(lit)?.let { if (it) 1 else 0 } ?: -1
            return when (truth) {
                1 -> ComponentResult.Consistent
                0 -> conflict(id, host)
                else -> imply(id, lit, host)
            }
        }
        val old0 = literals[start]
        val old1 = literals[start + 1]
        val watchesValid = if (trail != null) {
            !trail.isFalseLiteral(old0) && !trail.isFalseLiteral(old1)
        } else {
            host.truth(old0) != false && host.truth(old1) != false
        }
        if (watchesValid) {
            meter?.charge(1L)
            watchVisits++
            return ComponentResult.Consistent
        }
        // Re-learning can reorder the literals of a pinned reason before its first read.
        if (reasonCountOf(id) > 0 && preserveReason != null) {
            val implied = if (host.truth(old0) == true) old0 else old1
            preserveReason(implied ushr 1)
        }
        // Fund watch replacement before reordering so a work stop leaves the literals and watch lists aligned.
        if (len > 2) meter?.charge(4L)
        // Restore the two-watched-literal invariant when backtracking or re-learning left a falsified watch.
        if (!orderLearnedWatches(id, literals, start, start + len, host, cancelled, trailSize, meter)) {
            return ComponentResult.Indeterminate
        }
        val new0 = literals[start]
        val new1 = literals[start + 1]
        updateRecheckedWatches(id, len, old0, old1, new0, new1)
        watchVisits++
        return deduceFromWatches(id, new0, new1, host)
    }

    @Suppress("LongParameterList")
    private fun updateRecheckedWatches(id: Int, len: Int, old0: Int, old1: Int, new0: Int, new1: Int) {
        if (new0 == old0 && new1 == old1) return
        val positions = watchPositions
        val first = 2 * id
        val second = first + 1
        if (new0 == old1 && new1 == old0) {
            val tmp = positions[first]
            positions[first] = positions[second]
            positions[second] = tmp
            return
        }
        if (len <= 2) return
        when {
            new0 == old0 -> {
                removeWatchSlot(old1, positions, second)
                updateWatchBlocker(new0, positions[first], new1, id)
                positions[second] = addWatch(new1, blocker = new0, clause = id, binary = false)
            }
            new1 == old1 -> {
                removeWatchSlot(old0, positions, first)
                updateWatchBlocker(new1, positions[second], new0, id)
                positions[first] = addWatch(new0, blocker = new1, clause = id, binary = false)
            }
            new0 == old1 -> {
                removeWatchSlot(old0, positions, first)
                val kept = positions[second]
                positions[first] = kept
                positions[second] = -1
                updateWatchBlocker(new0, kept, new1, id)
                positions[second] = addWatch(new1, blocker = new0, clause = id, binary = false)
            }
            new1 == old0 -> {
                removeWatchSlot(old1, positions, second)
                val kept = positions[first]
                positions[second] = kept
                positions[first] = -1
                updateWatchBlocker(new1, kept, new0, id)
                positions[first] = addWatch(new0, blocker = new1, clause = id, binary = false)
            }
            else -> {
                removeWatchSlot(old0, positions, first)
                removeWatchSlot(old1, positions, second)
                positions[first] = addWatch(new0, blocker = new1, clause = id, binary = false)
                positions[second] = addWatch(new1, blocker = new0, clause = id, binary = false)
            }
        }
    }

    private fun deduceFromWatches(id: Int, l0: Int, l1: Int, host: ClauseWatchHost): ComponentResult =
        when (host.truth(l0)) {
            true -> ComponentResult.Consistent
            false -> conflict(id, host)
            null -> if (host.truth(l1) != false) ComponentResult.Consistent else imply(id, l0, host)
        }

    fun propagateUnits(
        host: ClauseWatchHost,
        cancelled: () -> Boolean = { false },
        meter: WorkMeter? = activeMeter(),
        trail: SearchTrail? = null,
    ): ComponentResult {
        var steps = 0
        while (unitRead < unitClauses.size) {
            if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return ComponentResult.Indeterminate
            val id = unitClauses[unitRead]
            var result: ComponentResult = ComponentResult.Consistent
            if (id >= 0 && !isRetired(id)) {
                val lit = clauses.literalAt(id, 0)
                if (host.truth(lit) != true || host.levelOf(lit) != 0) {
                    result = recheck(id, host, cancelled = cancelled, meter = meter, trail = trail)
                    if (result is ComponentResult.Indeterminate) return result
                    if (result is ComponentResult.Conflict || host.truth(lit) != true || host.levelOf(lit) != 0) {
                        unitClauses[unitWrite++] = id
                    }
                }
            }
            if (unitWrite <= unitRead) unitClauses[unitRead] = -1
            unitRead++
            if (result is ComponentResult.Conflict) {
                unitRead = 0
                unitWrite = 0
                return result
            }
        }
        unitClauses.truncateTo(unitWrite)
        unitRead = 0
        unitWrite = 0
        return ComponentResult.Consistent
    }

    // Short lists share one polling window across the trail. Include the literal itself,
    // even when it has no watches. A fresh drain or a retry always checks the stop first.
    fun trailPollDue(bounded: Boolean, first: Boolean): Boolean {
        if (!bounded) {
            watchScan.steps = 0
            return true
        }
        val due = first || watchScan.steps >= CANCELLATION_POLL_MAX_INTERVAL
        watchScan.steps = if (due) 1 else watchScan.steps + 1
        return due
    }

    @Suppress("LongParameterList")
    fun propagateTrail(
        host: ClauseWatchHost,
        trail: SearchTrail,
        startTrail: Int,
        bounded: Boolean,
        cancelled: () -> Boolean,
        meter: WorkMeter?,
    ): ComponentResult {
        val boolTrail = trail.boolTrail
        var pos = startTrail
        val first = pos
        val checkRetired = retiredSlots > 0
        var emptyWork = 0L
        while (pos < boolTrail.size) {
            if (trailPollDue(bounded, pos == first)) {
                if (emptyWork > 0L) {
                    meter?.charge(emptyWork)
                    emptyWork = 0L
                }
                if (cancelled()) {
                    lastPropagatedTrail = pos
                    return ComponentResult.Indeterminate
                }
            }
            val falsified = boolTrail[pos] xor 1
            val watching = watchesOf(falsified)
            if (watching == null) {
                emptyWork++
                pos++
                continue
            }
            val outcome = propagateWatching(
                falsified, watching, host, trail, checkRetired, cancelled, meter, emptyWork + 1L,
            )
            emptyWork = 0L
            if (outcome !is ComponentResult.Consistent) {
                lastPropagatedTrail = pos
                return outcome
            }
            pos++
        }
        if (emptyWork > 0L) meter?.charge(emptyWork)
        lastPropagatedTrail = pos
        return ComponentResult.Consistent
    }

    fun propagate(
        falsified: Int,
        host: ClauseWatchHost,
        trail: SearchTrail,
        cancelled: () -> Boolean = { false },
    ): ComponentResult {
        val meter = activeMeter()
        val watching = watchesOf(falsified)
        if (watching == null) {
            meter?.charge(1L)
            return ComponentResult.Consistent
        }
        return propagateWatching(falsified, watching, host, trail, retiredSlots > 0, cancelled, meter, 1L)
    }

    @Suppress("LongParameterList")
    private fun propagateWatching(
        falsified: Int,
        watching: LongArrayList,
        host: ClauseWatchHost,
        trail: SearchTrail,
        checkRetired: Boolean,
        cancelled: () -> Boolean,
        meter: WorkMeter?,
        initialWork: Long,
    ): ComponentResult {
        // Cache the dense level/value array across the watch scan, refreshing only when an implication may grow it.
        var dense = trail.denseLevelAndValueOrNull()
        var visits = 0L
        // A charge climbs every enclosing control, so the visits add up here and are charged together.
        var work = initialWork
        val outcome = propagateWatches(
            falsified, watching,
            admit = { entry ->
                work++
                val live = !checkRetired || !isRetired(watchPostingClause(entry))
                if (live) visits++
                live
            },
            truth = { literal ->
                val arr = dense
                if (arr != null) denseLiteralTruth(arr, literal) else trail.literalTruth(literal)
            },
            isFalse = { literal ->
                val arr = dense
                if (arr != null) denseIsFalseLiteral(arr, literal) else trail.isFalseLiteral(literal)
            },
            charge = { work += it },
            imply = { id, literal ->
                val result = imply(id, literal, host)
                dense = trail.denseLevelAndValueOrNull()
                result
            },
            conflict = { id -> conflict(id, host) },
            scan = watchScan,
            stopped = {
                meter?.charge(work)
                work = 0L
                cancelled()
            },
            onSwapWatches = { clause, source ->
                if (watchOrder.clause == clause) watchOrder.reset()
                resetPermanentLitScanIfCursor(clause)
                val positions = watchPositions
                val first = 2 * clause
                if (positions[first] == source) {
                    positions[first] = positions[first + 1]
                    positions[first + 1] = source
                }
            },
            onWatchReplaced = { clause, addedPos ->
                if (watchOrder.clause == clause) watchOrder.reset()
                resetPermanentLitScanIfCursor(clause)
                watchPositions[2 * clause + 1] = addedPos
            },
            onWatchMoved = { entry, from, to ->
                onWatchMoved(falsified, entry, from, to)
            },
        )
        watchVisits += visits
        if (work > 0) meter?.charge(work)
        if (watching.size == 0 && (falsified < 0 || falsified >= MAX_DENSE_CLAUSE_LITERAL)) {
            removeSparse(falsified)
        }
        return outcome
    }

    fun noteUsedInConflict(id: Int, host: ClauseWatchHost) {
        if (isRetired(id)) return
        rows[id, Column.USE_EPOCH] = useEpoch.toInt()
        if (isPermanent(id) || lengthOf(id) <= 1) return
        val newLbd = computeLbd(id, host)
        if (newLbd < lbdOf(id)) {
            rows[id, LearnedRowColumn.LBD] = newLbd
            if (newLbd <= glueLbd) {
                unlinkBucket(id)
                settle(id)
                return
            }
        }
        if (lbdOf(id) > glueLbd) keepAsUsed(id)
    }

    private fun noteUsed(id: Int) {
        if (coreIds[id]) return
        rows[id, Column.USE_EPOCH] = useEpoch.toInt()
        keepAsUsed(id)
    }

    private fun keepAsUsed(id: Int) {
        if (!hasMark(id, LearnedRowStage.USED)) moveBucket(id, ClauseTier.MID, used = true, lbdOf(id))
    }

    private fun useEpochOf(id: Int): Int = rows[id, Column.USE_EPOCH]

    private fun imply(id: Int, literal: Int, host: ClauseWatchHost): ComponentResult {
        noteUsed(id)
        return host.implied(id, literal)
    }

    private fun conflict(id: Int, host: ClauseWatchHost): ComponentResult {
        noteUsedInConflict(id, host)
        return host.conflicted(id)
    }

    fun watchRecheckLevel(id: Int, host: ClauseWatchHost): Int {
        if (isRetired(id)) return 0
        val page = clauses.pageOrNull(id) ?: return 0
        val slot = id and ClausePages.PAGE_MASK
        if (slot >= page.lengths.size || page.lengths[slot] < 2) return 0
        val start = page.offsets[slot]
        val l1 = page.slab[start + 1]
        if (host.truth(l1) != false) return 0
        val l0 = page.slab[start]
        if (host.truth(l0) == null) return 0
        val level0 = host.levelOf(l0)
        val level1 = host.levelOf(l1)
        return if (level0 > level1) level0 else 0
    }

    // Amortized O(1) scan of unsatisfied permanent lemmas using a witness-level cursor, per-clause witness, and
    // per-block trail-stamp skipping. Returns a literal >= 0, [PERMANENT_SCAN_NONE] when all are satisfied, or
    // [PERMANENT_SCAN_CANCELLED] on stop.
    @Suppress("ReturnCount", "CyclomaticComplexMethod")
    fun unassignedPermanentLiteral(
        trail: SearchTrail,
        cancelled: () -> Boolean = { false },
    ): Int {
        if (permanentBlockTrail !== trail) {
            permanentBlockMaxLevel.clear()
            permanentBlockStamp.clear()
            permanentBlockTrail = trail
        }
        val meter = activeMeter()
        val ids = permanentClauses
        val witnesses = permanentWitness
        val rewindLevels = permanentRewindLevel
        val rewindCursors = permanentRewindCursor
        val decisionLevel = trail.decisionLevel
        var scan = permanentCursor
        var cursor = scan
        var maxRewindLevel = if (rewindLevels.size > 0) rewindLevels[rewindLevels.size - 1] else -1
        var trackedBlock = -1
        var trackedBlockMax = 0
        var steps = 0
        var work = 0L

        while (scan < ids.size) {
            if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) {
                if (work > 0L) meter?.charge(work)
                permanentCursor = cursor
                return PERMANENT_SCAN_CANCELLED
            }
            if (scan == cursor && (scan and PERMANENT_WITNESS_BLOCK_MASK) == 0) {
                val block = scan ushr PERMANENT_WITNESS_BLOCK_SHIFT
                if (trackedBlock >= 0 && trackedBlockMax > 0) {
                    recordPermanentBlock(trackedBlock, trackedBlockMax, trail.levelStamp(trackedBlockMax))
                    trackedBlock = -1
                }
                val hasFullBlock = scan + PERMANENT_WITNESS_BLOCK_SIZE <= ids.size
                val blockLevel = if (hasFullBlock && permanentLitOffset == 2) {
                    validPermanentBlockLevel(block, decisionLevel, trail)
                } else {
                    -1
                }
                if (blockLevel > 0) {
                    work++
                    if (blockLevel > maxRewindLevel) {
                        rewindLevels.add(blockLevel)
                        rewindCursors.add(cursor)
                        maxRewindLevel = blockLevel
                    }
                    cursor += PERMANENT_WITNESS_BLOCK_SIZE
                    scan = cursor
                    continue
                }
                if (hasFullBlock) {
                    trackedBlock = block
                    trackedBlockMax = 0
                }
            }
            work++
            val cached = witnesses[scan]
            val cachedLevel = if (cached >= 0) trail.trueLiteralLevel(cached) else -1
            val settledLevel = if (cachedLevel >= 0) {
                cachedLevel
            } else {
                when (val outcome = scanPermanentClause(scan, cursor, trail, meter, cancelled)) {
                    PERMANENT_CLAUSE_SATISFIED -> permanentSettledLevel
                    PERMANENT_CLAUSE_FALSIFIED -> {
                        if (scan == cursor) resetPermanentLitScan()
                        trackedBlock = -1
                        scan++
                        continue
                    }
                    else -> {
                        if (work > 0L) meter?.charge(work)
                        permanentCursor = cursor
                        return outcome
                    }
                }
            }
            if (settledLevel == 0) {
                permanentCursor = cursor
                dropPermanentAt(scan)
                trackedBlock = -1
                continue
            }
            if (scan == cursor) {
                if (settledLevel > maxRewindLevel) {
                    rewindLevels.add(settledLevel)
                    rewindCursors.add(cursor)
                    maxRewindLevel = settledLevel
                }
                if (trackedBlock >= 0 && settledLevel > trackedBlockMax) trackedBlockMax = settledLevel
                cursor++
                if (permanentLitOffset != 2) resetPermanentLitScan()
            }
            scan++
        }
        if (trackedBlock >= 0 && trackedBlockMax > 0 && scan == cursor &&
            (scan and PERMANENT_WITNESS_BLOCK_MASK) == 0
        ) {
            recordPermanentBlock(trackedBlock, trackedBlockMax, trail.levelStamp(trackedBlockMax))
        }
        if (work > 0L) meter?.charge(work)
        permanentCursor = cursor
        return PERMANENT_SCAN_NONE
    }

    @Suppress("ReturnCount", "CyclomaticComplexMethod")
    private fun scanPermanentClause(
        scan: Int,
        cursor: Int,
        trail: SearchTrail,
        meter: WorkMeter?,
        cancelled: () -> Boolean,
    ): Int {
        val id = permanentClauses[scan]
        val clause = clauses.pageFor(id)
        val slot = id and ClausePages.PAGE_MASK
        val literals = clause.slab
        val start = clause.offsets[slot]
        val dense = trail.denseLevelAndValueOrNull()
        val l0 = literals[start]
        val t0 = if (dense != null) denseLiteralTruth(dense, l0) else trail.literalTruth(l0)
        if (t0 == 1) {
            val level = if (dense != null) dense[l0 ushr 1] ushr 1 else trail.levelOf(l0)
            if (level > 0) permanentWitness[scan] = l0
            permanentSettledLevel = level
            return PERMANENT_CLAUSE_SATISFIED
        }
        val l1 = literals[start + 1]
        val t1 = if (dense != null) denseLiteralTruth(dense, l1) else trail.literalTruth(l1)
        if (t1 == 1) {
            val level = if (dense != null) dense[l1 ushr 1] ushr 1 else trail.levelOf(l1)
            if (level > 0) permanentWitness[scan] = l1
            permanentSettledLevel = level
            return PERMANENT_CLAUSE_SATISFIED
        }
        val length = clause.lengths[slot]
        val end = start + length
        var witness = -1
        var witnessLevel = -1
        var resuming = scan == cursor && permanentLitOffset > 2
        if (resuming && permanentUnassigned >= 0) {
            val tu = if (dense != null) {
                denseLiteralTruth(dense, permanentUnassigned)
            } else {
                trail.literalTruth(permanentUnassigned)
            }
            if (tu == 0) {
                resetPermanentLitScan()
                resuming = false
            }
        }
        var unassigned = -1
        if (resuming && permanentUnassigned >= 0) {
            val tu = if (dense != null) {
                denseLiteralTruth(dense, permanentUnassigned)
            } else {
                trail.literalTruth(permanentUnassigned)
            }
            if (tu < 0) {
                unassigned = permanentUnassigned
            } else if (tu == 1) {
                witness = permanentUnassigned
                witnessLevel = if (dense != null) {
                    dense[permanentUnassigned ushr 1] ushr 1
                } else {
                    trail.levelOf(permanentUnassigned)
                }
            }
        } else if (!resuming) {
            if (t0 < 0) unassigned = l0 else if (t1 < 0) unassigned = l1
        }
        val startOffset = if (resuming && permanentLitOffset < length) permanentLitOffset else 2
        if (witness < 0) {
            var innerSteps = 1
            var innerWork = 0L
            for (pos in start + startOffset until end) {
                if ((innerSteps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) {
                    if (innerWork > 0L) meter?.charge(innerWork)
                    if (scan == cursor) {
                        permanentLitOffset = pos - start
                        permanentUnassigned = unassigned
                    }
                    return PERMANENT_SCAN_CANCELLED
                }
                innerWork++
                val lit = literals[pos]
                val truth = if (dense != null) denseLiteralTruth(dense, lit) else trail.literalTruth(lit)
                if (truth < 0) {
                    if (unassigned < 0) unassigned = lit
                } else if (truth == 1) {
                    witness = lit
                    witnessLevel = if (dense != null) dense[lit ushr 1] ushr 1 else trail.levelOf(lit)
                    break
                }
            }
            if (innerWork > 0L) meter?.charge(innerWork)
        }
        if (witness >= 0) {
            if (witnessLevel > 0) permanentWitness[scan] = witness
            permanentSettledLevel = witnessLevel
            return PERMANENT_CLAUSE_SATISFIED
        }
        if (unassigned >= 0) {
            if (scan == cursor) resetPermanentLitScan()
            return unassigned
        }
        return PERMANENT_CLAUSE_FALSIFIED
    }

    private fun validPermanentBlockLevel(block: Int, decisionLevel: Int, trail: SearchTrail): Int {
        if (block >= permanentBlockStamp.size) return -1
        val stamp = permanentBlockStamp[block]
        if (stamp == 0L) return -1
        val blockLevel = permanentBlockMaxLevel[block]
        if (blockLevel <= decisionLevel && trail.levelStamp(blockLevel) == stamp) return blockLevel
        permanentBlockStamp[block] = 0L
        return -1
    }

    private fun recordPermanentBlock(block: Int, maxLevel: Int, stamp: Long) {
        while (permanentBlockStamp.size <= block) {
            permanentBlockMaxLevel.add(0)
            permanentBlockStamp.add(0L)
        }
        permanentBlockMaxLevel[block] = maxLevel
        permanentBlockStamp[block] = stamp
    }

    private fun invalidatePermanentBlock(block: Int) {
        if (block < permanentBlockStamp.size) permanentBlockStamp[block] = 0L
    }

    private fun dropPermanentAt(scan: Int) {
        val last = permanentClauses.size - 1
        if (scan != last) {
            permanentClauses[scan] = permanentClauses[last]
            permanentWitness[scan] = permanentWitness[last]
        }
        permanentClauses.truncateTo(last)
        permanentWitness.truncateTo(last)
        invalidatePermanentBlock(scan ushr PERMANENT_WITNESS_BLOCK_SHIFT)
        invalidatePermanentBlock(last ushr PERMANENT_WITNESS_BLOCK_SHIFT)
        if (scan == permanentCursor) resetPermanentLitScan()
    }

    private fun resetPermanentLitScanIfCursor(clause: Int) {
        if (permanentCursor < permanentClauses.size && permanentClauses[permanentCursor] == clause) {
            resetPermanentLitScan()
        }
    }

    private fun resetPermanentLitScan() {
        permanentLitOffset = 2
        permanentUnassigned = -1
    }

    fun shouldReclaim(): Boolean = reclaimActive ||
        (!capActive && retiredSlots > size && retiredSlots >= LEARNED_COMPACTION_MIN_RETIRED)

    // Incremental 3-phase reclamation that progresses across bounded budgets regardless of total slot count:
    // Phase 1 sweeps retired entries from watch lists, unit clauses, and caller queues.
    // Phase 2 recycles clause ids retired prior to Phase 1 onto freeClauseIds.
    // Phase 3 compacts the clause pages whose literals grew sparse.
    fun advanceReclamation(budget: ReclamationPreparation, sweepExternalQueues: (ReclamationPreparation) -> Unit) {
        if (reclaimPhase == RECLAIM_IDLE) {
            if (!shouldReclaim()) return
            budget.fund(8L)
            reclaimPhase = RECLAIM_SWEEP_WATCHES
            reclaimIdBoundary = rows.size
            reclaimRetireCutoff = nextRetireSerial
            reclaimDenseLimit = denseWatchCount
            reclaimWatchIdx = 0
            reclaimWatchListCursor = -1
            reclaimSparse = sparseHead
            reclaimUnitCursor = unitClauses.size
        }
        if (reclaimPhase == RECLAIM_SWEEP_WATCHES) {
            sweepWatchesStep(budget, sweepExternalQueues)
        }
        if (reclaimPhase == RECLAIM_COLLECT_IDS) {
            collectFreeIdsStep(budget)
        }
        if (reclaimPhase == RECLAIM_COMPACT_LITERALS) {
            compactLiteralsStep(budget)
        }
    }

    private fun sweepWatchesStep(
        budget: ReclamationPreparation,
        sweepExternalQueues: (ReclamationPreparation) -> Unit,
    ) {
        while (reclaimWatchIdx < reclaimDenseLimit) {
            val list = denseWatchAt(reclaimWatchIdx)
            if (list != null && list.size > 0) {
                sweepWatchList(reclaimWatchIdx, list, budget)
            } else {
                reclaimWatchListCursor = -1
                if ((reclaimWatchIdx and WATCH_PAGE_MASK) == 0) {
                    budget.fund(1L)
                }
            }
            reclaimWatchIdx++
        }
        while (true) {
            val node = reclaimSparse ?: break
            if (reclaimWatchListCursor < 0) budget.fund(1L)
            sweepWatchList(node.key, node.entries, budget)
            reclaimSparse = node.next
            if (node.entries.size == 0) removeSparse(node.key)
        }
        reclaimUnitCursor = minOf(reclaimUnitCursor, unitClauses.size)
        while (reclaimUnitCursor > 0) {
            budget.fund(1L)
            val index = --reclaimUnitCursor
            if (unitClauses[index] < 0 || isRetired(unitClauses[index])) {
                unitRead = 0
                unitWrite = 0
                val last = unitClauses.size - 1
                unitClauses[index] = unitClauses[last]
                unitClauses.truncateTo(last)
            }
        }
        sweepExternalQueues(budget)
        reclaimPhase = RECLAIM_COLLECT_IDS
        reclaimClauseCursor = 0
    }

    // Sweeps backwards with swap-remove so every entry at >= cursor is already checked or newly appended,
    // keeping live postings contiguous across interruptions and preserving the invariant under left-compacting
    // watch updates (propagation), swap-removes (recheck), and tail appends (addWatch).
    private fun sweepWatchList(literal: Int, list: LongArrayList, budget: ReclamationPreparation) {
        var cursor = if (reclaimWatchListCursor < 0) list.size else minOf(reclaimWatchListCursor, list.size)
        reclaimWatchListCursor = cursor
        while (cursor > 0) {
            budget.fund(1L)
            val next = cursor - 1
            if (list[next] == DEAD_WATCH || isRetired(watchPostingClause(list[next]))) {
                if (watchScan.list === list) watchScan.reset()
                val last = list.size - 1
                if (next != last) {
                    val moved = list[last]
                    list[next] = moved
                    onWatchMoved(literal, moved, last, next)
                }
                list.truncateTo(last)
            }
            cursor = next
            reclaimWatchListCursor = cursor
        }
        reclaimWatchListCursor = -1
    }

    private fun collectFreeIdsStep(budget: ReclamationPreparation) {
        while (reclaimClauseCursor < reclaimIdBoundary) {
            val id = reclaimClauseCursor
            budget.fund(1L)
            if (isRetired(id) && !hasMark(id, StoreMark.FREED) &&
                rows.admission(id) < reclaimRetireCutoff
            ) {
                addMark(id, StoreMark.FREED)
                freeClauseIds.add(id)
                retiredSlots--
            }
            reclaimClauseCursor++
        }
        reclaimPhase = RECLAIM_COMPACT_LITERALS
        reclaimClauseCursor = 0
    }

    private fun compactLiteralsStep(budget: ReclamationPreparation) {
        while (reclaimClauseCursor < clauses.size) {
            budget.fund(1L)
            clauses.pageOrNull(reclaimClauseCursor)?.compactSlabIfSparse(budget)
            reclaimClauseCursor += ClausePages.PAGE_SIZE
        }
        reclaimPhase = RECLAIM_IDLE
    }

    private fun computeLbd(id: Int, host: ClauseWatchHost): Int {
        val page = clauses.pageFor(id)
        val slot = id and ClausePages.PAGE_MASK
        val start = page.offsets[slot]
        val end = start + page.lengths[slot]
        marks.clear()
        var distinct = 0
        for (pos in start until end) {
            val level = host.levelOf(page.slab[pos])
            marks.ensureCapacity(level + 1)
            if (marks.add(level)) distinct++
        }
        return distinct
    }

    private fun removeWatchSlot(literal: Int, positions: IntArray, index: Int) {
        val pos = positions[index]
        positions[index] = -1
        if (pos < 0) return
        val list = watchesOf(literal) ?: return
        if (watchScan.list === list) watchScan.reset()
        val last = list.size - 1
        if (pos != last) {
            val moved = list[last]
            list[pos] = moved
            onWatchMoved(literal, moved, last, pos)
        }
        list.truncateTo(last)
        if (last == 0 && (literal < 0 || literal >= MAX_DENSE_CLAUSE_LITERAL)) {
            removeSparse(literal)
        }
    }

    private fun updateWatchBlocker(literal: Int, pos: Int, blocker: Int, clauseId: Int) {
        val list = watchesOf(literal) ?: return
        list[pos] = packWatchPosting(blocker, clauseId, binary = false)
    }

    private fun onWatchMoved(listLiteral: Int, entry: Long, from: Int, to: Int) {
        if (entry == DEAD_WATCH) return
        val id = watchPostingClause(entry)
        val positions = watchPositions
        val first = 2 * id
        val p0 = positions[first]
        val p1 = positions[first + 1]
        if (p0 == from) {
            if (p1 != from || clauses.literalAt(id, 0) == listLiteral) {
                positions[first] = to
            } else {
                positions[first + 1] = to
            }
        } else if (p1 == from) {
            positions[first + 1] = to
        }
    }

    private fun findSignature(head: IntArray, hash: Int, literals: IntArray, meter: WorkMeter?): Int {
        var id = head[hash and (head.size - 1)] - 1
        while (id >= 0) {
            meter?.charge(1L)
            if (rows[id, Column.HASH] == hash && sameLiterals(id, literals, meter)) return id
            id = rows[id, Column.SIG_NEXT]
        }
        return -1
    }

    private fun linkSignature(id: Int, hash: Int) {
        prependSignature(id, hash)
        sigCount++
    }

    private fun prependSignature(id: Int, hash: Int) {
        val bucket = hash and (sigHead.size - 1)
        val next = sigHead[bucket] - 1
        rows[id, Column.SIG_NEXT] = next
        rows[id, Column.SIG_PREV] = -1
        if (next >= 0) rows[next, Column.SIG_PREV] = id
        sigHead[bucket] = id + 1
    }

    private fun unlinkSignature(id: Int) {
        signatureUnlinkVisits++
        val prev = rows[id, Column.SIG_PREV]
        val next = rows[id, Column.SIG_NEXT]
        if (prev >= 0) {
            rows[prev, Column.SIG_NEXT] = next
        } else {
            val hash = rows[id, Column.HASH]
            val bucket = hash and (sigHead.size - 1)
            if (sigHead[bucket] == id + 1) {
                sigHead[bucket] = next + 1
            } else {
                val old = checkNotNull(migratingHead)
                val oldBucket = hash and (old.size - 1)
                check(old[oldBucket] == id + 1)
                old[oldBucket] = next + 1
            }
        }
        if (next >= 0) rows[next, Column.SIG_PREV] = prev
        rows[id, Column.SIG_PREV] = -1
        rows[id, Column.SIG_NEXT] = -1
        sigCount--
    }

    private fun advanceSignatures(meter: WorkMeter?) {
        if (migratingHead == null && sigCount >= sigHead.size - sigHead.size / 4) {
            val next = IntArray(sigHead.size * 2)
            migratingHead = sigHead
            migratingSlot = 0
            sigHead = next
        }
        val old = migratingHead ?: return
        // N slots and at most 3N/4 links must move before the next 3N/4 insertions. Three steps
        // per insertion suffice even when every signature collides in a single bucket.
        repeat(3) {
            meter?.charge(1L)
            val id = old[migratingSlot] - 1
            if (id >= 0) {
                val next = rows[id, Column.SIG_NEXT]
                old[migratingSlot] = next + 1
                if (next >= 0) rows[next, Column.SIG_PREV] = -1
                prependSignature(id, rows[id, Column.HASH])
            } else if (++migratingSlot == old.size) {
                migratingHead = null
                return
            }
        }
    }

    private fun bucketIndex(tier: ClauseTier, used: Boolean, lbd: Int): Int {
        val band = if (used) BAND_MID_USED else if (tier == ClauseTier.MID) BAND_MID_IDLE else BAND_LOCAL
        return band * MAX_TRACKED_LBD + (lbd.coerceIn(1, MAX_TRACKED_LBD) - 1)
    }

    private fun linkBucket(id: Int, bucket: Int) {
        val tail = bucketTail[bucket]
        rows[id, Column.BUCKET_PREV] = tail
        rows[id, Column.BUCKET_NEXT] = -1
        if (tail >= 0) rows[tail, Column.BUCKET_NEXT] = id else bucketHead[bucket] = id
        bucketTail[bucket] = id
        rows[id, Column.BUCKET] = bucket
    }

    private fun unlinkBucket(id: Int) {
        val bucket = rows[id, Column.BUCKET]
        if (bucket < 0) return
        val prev = rows[id, Column.BUCKET_PREV]
        val next = rows[id, Column.BUCKET_NEXT]
        if (capActive && capBucket == bucket && capCursor == id) {
            capCursor = prev
        }
        if (agingCursor == id) {
            agingCursor = prev
            demotionPending = false
        }
        if (prev >= 0) rows[prev, Column.BUCKET_NEXT] = next else bucketHead[bucket] = next
        if (next >= 0) rows[next, Column.BUCKET_PREV] = prev else bucketTail[bucket] = prev
        rows[id, Column.BUCKET_PREV] = -1
        rows[id, Column.BUCKET_NEXT] = -1
        rows[id, Column.BUCKET] = -1
    }

    // A used row is in the middle tier whatever its LBD, until a reduction finds it idle.
    private fun moveBucket(id: Int, tier: ClauseTier, used: Boolean, lbd: Int) {
        if (used) agingDue = true
        rows[id, LearnedRowColumn.TIER] = tier.ordinal
        if (used) addMark(id, LearnedRowStage.USED) else clearMark(id, LearnedRowStage.USED)
        val target = bucketIndex(tier, used, lbd)
        if (rows[id, Column.BUCKET] == target) return
        unlinkBucket(id)
        linkBucket(id, target)
    }

    private fun sameLiterals(id: Int, right: IntArray, meter: WorkMeter?): Boolean {
        val page = clauses.pageFor(id)
        val slot = id and ClausePages.PAGE_MASK
        val literals = page.slab
        val start = page.offsets[slot]
        val len = page.lengths[slot]
        if (len != right.size) return false
        if (len == 1) return literals[start] == right[0]
        if (len == 2) {
            val a = literals[start]
            val b = literals[start + 1]
            return (a == right[0] && b == right[1]) || (a == right[1] && b == right[0])
        }
        // O(k) stamp check for the common distinct-literal case with dense literal ids.
        var maxLit = -1
        for (i in 0 until len) {
            meter?.charge(1L)
            val l = literals[start + i]
            if (l < 0 || l >= LEARNED_MAX_DENSE_EQ_LITERAL) {
                return sameLiteralsSparse(literals, start, len, right, meter)
            }
            if (l > maxLit) maxLit = l
        }
        storedMarks.ensureCapacity(maxLit + 1)
        storedMarks.clear()
        for (i in 0 until len) {
            if (!storedMarks.add(literals[start + i])) return sameLiteralsSparse(literals, start, len, right, meter)
        }
        marks.ensureCapacity(maxLit + 1)
        marks.clear()
        for (l in right) {
            meter?.charge(1L)
            if (l < 0 || l > maxLit || l !in storedMarks || !marks.add(l)) return false
        }
        return true
    }

    private fun sameLiteralsSparse(
        literals: IntArray,
        start: Int,
        len: Int,
        right: IntArray,
        meter: WorkMeter?,
    ): Boolean {
        val counts = MutableIntIntMap()
        for (i in 0 until len) {
            meter?.charge(1L)
            counts.addTo(literals[start + i], 1)
        }
        for (literal in right) {
            meter?.charge(1L)
            val count = counts.getOrDefault(literal, 0)
            if (count == 0) return false
            counts.put(literal, count - 1)
        }
        return true
    }

    private fun mix(value: Int): Int {
        var mixed = value xor (value ushr 16)
        mixed *= -2048144789
        mixed = mixed xor (mixed ushr 13)
        mixed *= -1028477387
        return mixed xor (mixed ushr 16)
    }

    internal companion object {
        const val PERMANENT_SCAN_NONE = -1
        const val PERMANENT_SCAN_CANCELLED = Int.MIN_VALUE

        private const val PERMANENT_CLAUSE_SATISFIED = -2
        private const val PERMANENT_CLAUSE_FALSIFIED = -3
        private const val PERMANENT_WITNESS_BLOCK_SIZE = 1 shl PERMANENT_WITNESS_BLOCK_SHIFT
        private const val PERMANENT_WITNESS_BLOCK_MASK = PERMANENT_WITNESS_BLOCK_SIZE - 1

        private const val BAND_MID_USED = 0
        private const val BAND_MID_IDLE = 1
        private const val BAND_LOCAL = 2
        private const val NUM_BUCKETS = 3 * MAX_TRACKED_LBD

        private const val RECLAIM_IDLE = 0
        private const val RECLAIM_SWEEP_WATCHES = 1
        private const val RECLAIM_COLLECT_IDS = 2
        private const val RECLAIM_COMPACT_LITERALS = 3

        // Array slots a clause takes in the dense arrays.
        private const val DENSE_SLOTS = 4

        private const val EXISTING_BIT = Int.MIN_VALUE
        private const val CLAUSE_ID_MASK = Int.MAX_VALUE
    }
}
