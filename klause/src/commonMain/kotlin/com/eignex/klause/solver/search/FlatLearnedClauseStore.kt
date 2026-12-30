package com.eignex.klause.solver.search

import com.eignex.klause.util.GenerationMarks
import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableIntObjectMap

// Flat primitive-array learned-clause store with 2-watched literals, blocker literals, binary-clause fast paths,
// O(1) LBD-tier reduction buckets, trail-synchronized permanent-clause tracking, and incremental 3-phase reclamation.
internal class FlatLearnedClauseStore(
    private val glueLbd: Int,
    private val charge: WorkMeter? = null,
    private val meterSource: (() -> WorkMeter?)? = null,
) : WatchedLiteralPool(LEARNED_INITIAL_LITERAL_CAPACITY, MAX_DENSE_CLAUSE_LITERAL, initialDense = 0) {
    private val midLbd = maxOf(glueLbd, DEFAULT_MID_LBD)

    // Each clause entry in literalPool is stored as [length, clauseId, lit_0, ..., lit_{length-1}];
    // clauseStart[id] points to lit_0. The 2-int header allows resumable in-place left-to-right arena compaction.
    private var literalSize = 0

    // Paged parallel-array metadata indexed by (id ushr PAGE_SHIFT, id and PAGE_MASK).
    // Page 0 grows from LEARNED_INITIAL_CLAUSE_CAPACITY up to LEARNED_CLAUSE_PAGE_SIZE; later pages allocate full size
    // with zero copying. Slots >= nextClauseId are never read before findOrAdd initializes every field.
    private class ClausePage(capacity: Int) {
        var start = IntArray(capacity)
        var length = IntArray(capacity)
        var lbd = IntArray(capacity)
        var tier = ByteArray(capacity)
        var flags = ByteArray(capacity)
        var usedEpoch = LongArray(capacity)
        var serial = LongArray(capacity)
        var reasonCount = IntArray(capacity)
        var hash = IntArray(capacity)

        // Posting indices for each attached non-unit clause's two watched literals (slots `slot shl 1` and
        // `(slot shl 1) + 1`), kept aligned across watch-list swaps and compactions so watch replacement is O(1).
        var watchPos = IntArray(capacity shl 1)
        var sigNext = IntArray(capacity)
        var sigPrev = IntArray(capacity)
        var bucketPrev = IntArray(capacity)
        var bucketNext = IntArray(capacity)
        var bucketOfClause = IntArray(capacity)

        val capacity: Int get() = start.size

        fun growTo(nextCapacity: Int) {
            start = start.copyOf(nextCapacity)
            length = length.copyOf(nextCapacity)
            lbd = lbd.copyOf(nextCapacity)
            tier = tier.copyOf(nextCapacity)
            flags = flags.copyOf(nextCapacity)
            usedEpoch = usedEpoch.copyOf(nextCapacity)
            serial = serial.copyOf(nextCapacity)
            reasonCount = reasonCount.copyOf(nextCapacity)
            hash = hash.copyOf(nextCapacity)
            watchPos = watchPos.copyOf(nextCapacity shl 1)
            sigNext = sigNext.copyOf(nextCapacity)
            sigPrev = sigPrev.copyOf(nextCapacity)
            bucketPrev = bucketPrev.copyOf(nextCapacity)
            bucketNext = bucketNext.copyOf(nextCapacity)
            bucketOfClause = bucketOfClause.copyOf(nextCapacity)
        }
    }

    private var pages: Array<ClausePage?> = EMPTY_PAGES

    private fun pageOf(id: Int): ClausePage = checkNotNull(pages[id ushr LEARNED_CLAUSE_PAGE_SHIFT])
    private fun slotOf(id: Int): Int = id and LEARNED_CLAUSE_PAGE_MASK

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
    // witness level onto the rewind stack so backtracking rewinds only to the first affected clause.
    private val permanentClauses = IntArrayList()
    private val permanentWitness = IntArrayList()
    private var permanentCursor = 0
    private var permanentLitOffset = 2
    private var permanentUnassigned = -1
    private val permanentRewindLevel = IntArrayList()
    private val permanentRewindCursor = IntArrayList()

    // Reusable scratch for O(k) LBD recomputation and clause equality checks.
    private val marks = GenerationMarks(16)
    private val storedMarks = GenerationMarks(16)

    // Incremental reduction cursor kept consistent across bucket unlinks.
    internal var capActive = false
    internal var capBucket = -1
    internal var capCursor = -1
    internal var capBoundary = -1L
    internal var capRemaining = 0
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
    private var slidingId = -1
    private var slidingEnd = 0
    private var slidingCursor = 0
    private var reclaimClauseCursor = 0
    private var reclaimReadLit = 0
    private var reclaimWriteLit = 0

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

    // The copied prefix and the unread suffix form one mutable clause until its start can be published.
    override fun physical(index: Int): Int =
        if (slidingId >= 0 && index >= reclaimReadLit && index < slidingCursor) {
            reclaimWriteLit + (index - reclaimReadLit)
        } else {
            index
        }

    private var nextClauseId = 0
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
    var signatureUnlinkVisits = 0L
        private set

    private fun activeMeter(): WorkMeter? = charge ?: meterSource?.invoke()

    val allocatedSlots: Int get() = nextClauseId
    val usedLiteralInts: Int get() = literalSize
    val hasPermanent: Boolean get() = permanentClauses.size > 0
    val reclaimActive: Boolean get() = reclaimPhase != RECLAIM_IDLE
    val scratchBytes: Long get() = 64L

    fun isRetired(id: Int): Boolean = (pageOf(id).flags[slotOf(id)].toInt() and FLAG_RETIRED) != 0
    fun isFreed(id: Int): Boolean = (pageOf(id).flags[slotOf(id)].toInt() and FLAG_FREED) != 0
    fun isPermanent(id: Int): Boolean = (pageOf(id).flags[slotOf(id)].toInt() and FLAG_PERMANENT) != 0
    fun isAttached(id: Int): Boolean = (pageOf(id).flags[slotOf(id)].toInt() and FLAG_ATTACHED) != 0
    fun isPendingAttach(id: Int): Boolean = (pageOf(id).flags[slotOf(id)].toInt() and FLAG_PENDING_ATTACH) != 0
    fun isPendingRecheck(id: Int): Boolean = (pageOf(id).flags[slotOf(id)].toInt() and FLAG_PENDING_RECHECK) != 0
    fun isAsserted(id: Int): Boolean = (pageOf(id).flags[slotOf(id)].toInt() and FLAG_ASSERTED) != 0
    fun isConsumed(id: Int): Boolean = (pageOf(id).flags[slotOf(id)].toInt() and FLAG_CONSUMED) != 0

    fun setPendingAttach(id: Int) {
        val page = pageOf(id)
        val slot = slotOf(id)
        page.flags[slot] = (page.flags[slot].toInt() or FLAG_PENDING_ATTACH).toByte()
    }

    fun clearPendingAttach(id: Int) {
        val page = pageOf(id)
        val slot = slotOf(id)
        page.flags[slot] = (page.flags[slot].toInt() and FLAG_PENDING_ATTACH.inv()).toByte()
    }

    fun setPendingRecheck(id: Int) {
        val page = pageOf(id)
        val slot = slotOf(id)
        page.flags[slot] = (page.flags[slot].toInt() or FLAG_PENDING_RECHECK).toByte()
    }

    fun clearPendingRecheck(id: Int) {
        val page = pageOf(id)
        val slot = slotOf(id)
        page.flags[slot] = (page.flags[slot].toInt() and FLAG_PENDING_RECHECK.inv()).toByte()
    }

    fun markAsserted(id: Int): Boolean {
        val page = pageOf(id)
        val slot = slotOf(id)
        val flags = page.flags[slot].toInt()
        if ((flags and FLAG_ASSERTED) != 0) return false
        page.flags[slot] = (flags or FLAG_ASSERTED).toByte()
        return true
    }

    fun markConsumed(id: Int): Boolean {
        val page = pageOf(id)
        val slot = slotOf(id)
        val flags = page.flags[slot].toInt()
        if ((flags and FLAG_CONSUMED) != 0) return false
        page.flags[slot] = (flags or FLAG_CONSUMED).toByte()
        return true
    }

    fun lbdOf(id: Int): Int = pageOf(id).lbd[slotOf(id)]
    fun lengthOf(id: Int): Int = pageOf(id).length[slotOf(id)]
    fun incrementReasonCount(id: Int) {
        pageOf(id).reasonCount[slotOf(id)]++
    }

    fun decrementReasonCount(id: Int) {
        pageOf(id).reasonCount[slotOf(id)]--
    }

    fun explanationOf(id: Int): SearchExplanation {
        chargeExplanation(id)
        return copyExplanation(id)
    }

    fun chargeExplanation(id: Int) {
        activeMeter()?.charge(lengthOf(id).toLong() + 4L)
    }

    fun copyExplanation(id: Int): SearchExplanation {
        val page = pageOf(id)
        val slot = slotOf(id)
        val start = page.start[slot]
        val len = page.length[slot]
        if (id == slidingId) return SearchExplanation(IntArray(len) { literalPool[physical(start + it)] })
        return SearchExplanation(literalPool.copyOfRange(start, start + len))
    }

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
        val id = if (reuseFree) freeClauseIds[freeClauseIds.size - 1] else nextClauseId
        ensureClauseCapacity(id + 1, meter)
        if (reuseFree) {
            freeClauseIds.truncateTo(freeClauseIds.size - 1)
        } else {
            nextClauseId++
        }
        ensureLiteralCapacity(literalSize + literals.size + LITERAL_HEADER_INTS)
        literalPool[literalSize] = literals.size
        literalPool[literalSize + 1] = id
        val start = literalSize + LITERAL_HEADER_INTS
        literals.copyInto(literalPool, start)
        literalSize = start + literals.size

        val page = pageOf(id)
        val slot = slotOf(id)
        page.start[slot] = start
        page.length[slot] = literals.size
        page.lbd[slot] = lbd
        page.flags[slot] = if (permanent) FLAG_PERMANENT.toByte() else 0
        page.usedEpoch[slot] = -1L
        page.serial[slot] = nextSerial++
        page.reasonCount[slot] = 0
        page.hash[slot] = hash
        page.bucketPrev[slot] = -1
        page.bucketNext[slot] = -1
        page.bucketOfClause[slot] = -1
        val watchBase = slot shl 1
        page.watchPos[watchBase] = -1
        page.watchPos[watchBase + 1] = -1

        linkSignature(id, hash)
        if (permanent) {
            permanentCount++
            keepPermanently(id)
        } else if (literals.size == 1 || lbd <= glueLbd) {
            page.tier[slot] = TIER_CORE
        } else {
            val tier = if (lbd <= midLbd) TIER_MID_IDLE else TIER_LOCAL
            page.tier[slot] = tier
            linkBucket(id, bucketIndex(tier, lbd))
        }
        size++
        return id
    }

    private fun promoteToPermanent(id: Int) {
        val page = pageOf(id)
        val slot = slotOf(id)
        val flags = page.flags[slot].toInt()
        if ((flags and FLAG_PERMANENT) != 0) return
        permanentCount++
        page.flags[slot] = (flags or FLAG_PERMANENT).toByte()
        unlinkBucket(id)
        keepPermanently(id)
    }

    private fun keepPermanently(id: Int) {
        val page = pageOf(id)
        val slot = slotOf(id)
        page.tier[slot] = TIER_CORE
        if (page.length[slot] >= 2) {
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

    fun isProtected(id: Int): Boolean {
        val page = pageOf(id)
        val slot = slotOf(id)
        val flags = page.flags[slot].toInt()
        return (flags and (FLAG_RETIRED or FLAG_PERMANENT or FLAG_PENDING_ATTACH)) != 0 ||
            page.length[slot] == 1 ||
            page.lbd[slot] <= glueLbd ||
            page.reasonCount[slot] > 0
    }

    fun retire(id: Int, budget: SharedReclamationBudget) {
        val page = pageOf(id)
        val slot = slotOf(id)
        val flags = page.flags[slot].toInt()
        check((flags and (FLAG_RETIRED or FLAG_PENDING_ATTACH)) == 0 && page.reasonCount[slot] == 0)
        budget.pay(LEARNED_RETIRE_WORK, scratchBytes)
        retireUnchecked(id)
    }

    fun retireScoped(id: Int) {
        val page = pageOf(id)
        val slot = slotOf(id)
        check((page.flags[slot].toInt() and FLAG_PERMANENT) == 0) {
            "permanent root-valid lemmas are not retired when a binding ends"
        }
        check(page.reasonCount[slot] == 0)
        retireUnchecked(id)
    }

    fun sweepRetiredUnits() {
        unitRead = 0
        unitWrite = 0
        if (unitClauses.size == 0) return
        var write = 0
        for (i in 0 until unitClauses.size) {
            val id = unitClauses[i]
            if (id >= 0 && !isRetired(id)) unitClauses[write++] = id
        }
        unitClauses.truncateTo(write)
    }

    private fun retireUnchecked(id: Int) {
        if (watchOrder.clause == id) watchOrder.reset()
        unlinkBucket(id)
        unlinkSignature(id)
        val page = pageOf(id)
        val slot = slotOf(id)
        page.flags[slot] = (page.flags[slot].toInt() or FLAG_RETIRED).toByte()
        page.start[slot] = -1
        page.length[slot] = 0
        val watchBase = slot shl 1
        page.watchPos[watchBase] = -1
        page.watchPos[watchBase + 1] = -1
        // Retired clauses no longer track usage epochs; reuse the slot to record retirement order for safe recycling.
        page.usedEpoch[slot] = nextRetireSerial++
        size--
        retiredSlots++
    }

    // Resets all storage when no live clauses remain (for example after retiring a binding scope with empty base).
    fun clearAll() {
        check(size == 0)
        literalSize = 0
        nextClauseId = 0
        permanentCount = 0
        retiredSlots = 0
        sigCount = 0
        sigHead.fill(0)
        migratingHead = null
        migratingSlot = 0
        pages = if (pages.isNotEmpty() && pages[0] != null) arrayOf(pages[0]) else EMPTY_PAGES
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
        freeClauseIds.clear()
        for (i in denseWatches.indices) denseWatches[i]?.clear()
        sparseHead = null
        sparseIndex = null
        slidingId = -1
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
        budget: SharedReclamationBudget,
        onReductionStarted: () -> Unit,
        onRetired: (Int) -> Unit,
    ) {
        val learnedCount = size - permanentCount
        if (!capActive) {
            if (agingBucket >= 0 || (learnedCount <= cap && agingDue)) ageMidUsed(budget)
            if (learnedCount <= cap) return
            budget.pay(8L, scratchBytes)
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
            budget.pay(1L, scratchBytes)
            val page = pageOf(id)
            val slot = slotOf(id)
            val prev = page.bucketPrev[slot]
            if (page.serial[slot] <= capBoundary && !isProtected(id) && page.usedEpoch[slot] < capUseEpoch) {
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
    private fun ageMidUsed(budget: SharedReclamationBudget) {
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
            if (!demotionPending) budget.pay(1L, scratchBytes)
            val page = pageOf(id)
            val slot = slotOf(id)
            // A clause can be used again between paying for inspection and funding the move.
            if (page.usedEpoch[slot] < prevReductionEpoch) {
                demotionPending = true
                budget.pay(1L, scratchBytes)
                val lbd = page.lbd[slot]
                val target = if (lbd <= midLbd) TIER_MID_IDLE else TIER_LOCAL
                moveBucket(id, target, lbd)
            } else {
                demotionPending = false
                agingCursor = page.bucketPrev[slot]
            }
        }
    }

    fun attach(
        id: Int,
        host: ClauseWatchHost,
        cancelled: () -> Boolean = { false },
        trailSize: Int = -1,
    ): ComponentResult {
        val meter = activeMeter()
        val page = pageOf(id)
        val slot = slotOf(id)
        val start = page.start[slot]
        val len = page.length[slot]
        val end = start + len
        meter?.charge(if (len == 1) 4L else 8L)
        if (!orderWatches(
                start, end, host, stopped = cancelled, order = watchOrder, clause = id,
                trailSize = trailSize, charge = { meter?.charge(it) },
            )
        ) {
            return ComponentResult.Indeterminate
        }
        val l0 = literalPool[physical(start)]
        if (len == 1) {
            page.flags[slot] = (page.flags[slot].toInt() or FLAG_ATTACHED).toByte()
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
        val l1 = literalPool[physical(start + 1)]
        val binary = len == 2
        val base = slot shl 1
        page.watchPos[base] = addWatch(l0, blocker = l1, clause = id, binary = binary)
        page.watchPos[base + 1] = addWatch(l1, blocker = l0, clause = id, binary = binary)
        page.flags[slot] = (page.flags[slot].toInt() or FLAG_ATTACHED).toByte()
        return deduceFromWatches(id, l0, l1, host)
    }

    fun recheck(
        id: Int,
        host: ClauseWatchHost,
        preserveReason: ((Int) -> Unit)? = null,
        cancelled: () -> Boolean = { false },
        trailSize: Int = -1,
    ): ComponentResult {
        val page = pageOf(id)
        val slot = slotOf(id)
        val flags = page.flags[slot].toInt()
        if ((flags and FLAG_RETIRED) != 0) return ComponentResult.Consistent
        if ((flags and FLAG_ATTACHED) == 0) return attach(id, host, cancelled, trailSize)
        val meter = activeMeter()
        val start = page.start[slot]
        val len = page.length[slot]
        if (len == 1) {
            meter?.charge(1L)
            watchVisits++
            val lit = literalPool[physical(start)]
            return when (host.truth(lit)) {
                true -> ComponentResult.Consistent
                false -> conflict(id, host)
                null -> imply(id, lit, host)
            }
        }
        val old0 = literalPool[physical(start)]
        val old1 = literalPool[physical(start + 1)]
        if (host.truth(old0) != false && host.truth(old1) != false) {
            meter?.charge(1L)
            watchVisits++
            return ComponentResult.Consistent
        }
        // Re-learning can reorder the literals of a pinned reason before its first read.
        if (page.reasonCount[slot] > 0 && preserveReason != null) {
            val implied = if (host.truth(old0) == true) old0 else old1
            preserveReason(implied ushr 1)
        }
        // Fund watch replacement before reordering so a work stop leaves literalPool and watch lists aligned.
        if (len > 2) meter?.charge(4L)
        // Restore the two-watched-literal invariant when backtracking or re-learning left a falsified watch.
        if (!orderWatches(
                start, start + len, host, stopped = cancelled, order = watchOrder, clause = id,
                trailSize = trailSize, charge = { meter?.charge(it) },
            )
        ) {
            return ComponentResult.Indeterminate
        }
        val new0 = literalPool[physical(start)]
        val new1 = literalPool[physical(start + 1)]
        updateRecheckedWatches(id, len, old0, old1, new0, new1)
        watchVisits++
        return deduceFromWatches(id, new0, new1, host)
    }

    @Suppress("LongParameterList")
    private fun updateRecheckedWatches(id: Int, len: Int, old0: Int, old1: Int, new0: Int, new1: Int) {
        if (new0 == old0 && new1 == old1) return
        val watchPos = pageOf(id).watchPos
        val base = slotOf(id) shl 1
        if (new0 == old1 && new1 == old0) {
            val tmp = watchPos[base]
            watchPos[base] = watchPos[base + 1]
            watchPos[base + 1] = tmp
            return
        }
        if (len <= 2) return
        when {
            new0 == old0 -> {
                removeWatchSlot(old1, watchPos, base + 1)
                updateWatchBlocker(new0, watchPos[base], new1, id)
                watchPos[base + 1] = addWatch(new1, blocker = new0, clause = id, binary = false)
            }
            new1 == old1 -> {
                removeWatchSlot(old0, watchPos, base)
                updateWatchBlocker(new1, watchPos[base + 1], new0, id)
                watchPos[base] = addWatch(new0, blocker = new1, clause = id, binary = false)
            }
            new0 == old1 -> {
                removeWatchSlot(old0, watchPos, base)
                val kept = watchPos[base + 1]
                watchPos[base] = kept
                watchPos[base + 1] = -1
                updateWatchBlocker(new0, kept, new1, id)
                watchPos[base + 1] = addWatch(new1, blocker = new0, clause = id, binary = false)
            }
            new1 == old0 -> {
                removeWatchSlot(old1, watchPos, base + 1)
                val kept = watchPos[base]
                watchPos[base + 1] = kept
                watchPos[base] = -1
                updateWatchBlocker(new1, kept, new0, id)
                watchPos[base] = addWatch(new0, blocker = new1, clause = id, binary = false)
            }
            else -> {
                removeWatchSlot(old0, watchPos, base)
                removeWatchSlot(old1, watchPos, base + 1)
                watchPos[base] = addWatch(new0, blocker = new1, clause = id, binary = false)
                watchPos[base + 1] = addWatch(new1, blocker = new0, clause = id, binary = false)
            }
        }
    }

    private fun deduceFromWatches(id: Int, l0: Int, l1: Int, host: ClauseWatchHost): ComponentResult =
        when (host.truth(l0)) {
            true -> ComponentResult.Consistent
            false -> conflict(id, host)
            null -> if (host.truth(l1) != false) ComponentResult.Consistent else imply(id, l0, host)
        }

    fun propagateUnits(host: ClauseWatchHost, cancelled: () -> Boolean = { false }): ComponentResult {
        var steps = 0
        while (unitRead < unitClauses.size) {
            if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return ComponentResult.Indeterminate
            val id = unitClauses[unitRead]
            var result: ComponentResult = ComponentResult.Consistent
            if (id >= 0 && !isRetired(id)) {
                val lit = literalPool[physical(pageOf(id).start[slotOf(id)])]
                if (host.truth(lit) != true || host.levelOf(lit) != 0) {
                    result = recheck(id, host, cancelled = cancelled)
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
        // A charge climbs every enclosing control, so the visits add up here and are charged together.
        var work = 1L
        val outcome = propagateWatches(
            falsified, watching,
            admit = { entry ->
                work++
                val live = !isRetired(watchClause(entry))
                if (live) watchVisits++
                live
            },
            truth = { trail.literalTruth(it) },
            isFalse = { trail.isFalseLiteral(it) },
            charge = { work += it },
            startOf = { id -> pageOf(id).start[slotOf(id)] },
            endOf = { id, start -> start + pageOf(id).length[slotOf(id)] },
            imply = { id, literal -> imply(id, literal, host) },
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
                val watchPos = pageOf(clause).watchPos
                val base = slotOf(clause) shl 1
                if (watchPos[base] == source) {
                    val tmp = watchPos[base]
                    watchPos[base] = watchPos[base + 1]
                    watchPos[base + 1] = tmp
                }
            },
            onWatchReplaced = { clause, addedPos ->
                if (watchOrder.clause == clause) watchOrder.reset()
                resetPermanentLitScanIfCursor(clause)
                pageOf(clause).watchPos[(slotOf(clause) shl 1) + 1] = addedPos
            },
            onWatchMoved = { entry, from, to ->
                onWatchMoved(falsified, entry, from, to)
            },
        )
        if (work > 0) meter?.charge(work)
        if (watching.size == 0 && (falsified < 0 || falsified >= MAX_DENSE_CLAUSE_LITERAL)) {
            removeSparse(falsified)
        }
        return outcome
    }

    fun noteUsedInConflict(id: Int, host: ClauseWatchHost) {
        val page = pageOf(id)
        val slot = slotOf(id)
        val flags = page.flags[slot].toInt()
        if ((flags and FLAG_RETIRED) != 0) return
        page.usedEpoch[slot] = useEpoch
        if ((flags and FLAG_PERMANENT) != 0 || page.length[slot] <= 1) return
        val newLbd = computeLbd(id, host)
        if (newLbd < page.lbd[slot]) {
            page.lbd[slot] = newLbd
            if (newLbd <= glueLbd) {
                unlinkBucket(id)
                page.tier[slot] = TIER_CORE
                return
            }
        }
        val lbd = page.lbd[slot]
        if (lbd > glueLbd && page.tier[slot] != TIER_MID_USED) {
            moveBucket(id, TIER_MID_USED, lbd)
        }
    }

    private fun noteUsed(id: Int) {
        val page = pageOf(id)
        val slot = slotOf(id)
        page.usedEpoch[slot] = useEpoch
        val lbd = page.lbd[slot]
        if ((page.flags[slot].toInt() and FLAG_PERMANENT) == 0 && page.length[slot] > 1 &&
            lbd > glueLbd && page.tier[slot] != TIER_MID_USED
        ) {
            moveBucket(id, TIER_MID_USED, lbd)
        }
    }

    private fun imply(id: Int, literal: Int, host: ClauseWatchHost): ComponentResult {
        noteUsed(id)
        return host.implied(id, literal)
    }

    private fun conflict(id: Int, host: ClauseWatchHost): ComponentResult {
        noteUsedInConflict(id, host)
        return host.conflicted(id)
    }

    fun watchRecheckLevel(id: Int, host: ClauseWatchHost): Int {
        val page = pageOf(id)
        val slot = slotOf(id)
        if ((page.flags[slot].toInt() and FLAG_RETIRED) != 0) return 0
        val len = page.length[slot]
        if (len < 2) return 0
        val start = page.start[slot]
        val l1 = literalPool[physical(start + 1)]
        if (host.truth(l1) != false) return 0
        val l0 = literalPool[physical(start)]
        if (host.truth(l0) == null) return 0
        val level0 = host.levelOf(l0)
        val level1 = host.levelOf(l1)
        return if (level0 > level1) level0 else 0
    }

    // Amortized O(1) scan of unsatisfied permanent lemmas using a witness-level cursor and per-clause witness.
    // Returns a literal >= 0, [PERMANENT_SCAN_NONE] when all are satisfied, or [PERMANENT_SCAN_CANCELLED] on stop.
    fun unassignedPermanentLiteral(
        host: ClauseWatchHost,
        cancelled: () -> Boolean = { false },
    ): Int {
        val meter = activeMeter()
        var scan = permanentCursor
        var steps = 0
        while (scan < permanentClauses.size) {
            if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) return PERMANENT_SCAN_CANCELLED
            meter?.charge(1L)
            val id = permanentClauses[scan]
            val page = pageOf(id)
            val slot = slotOf(id)
            if ((page.flags[slot].toInt() and FLAG_RETIRED) != 0 || page.length[slot] < 2) {
                dropPermanentAt(scan)
                continue
            }
            val start = page.start[slot]
            val fastWitness = fastPermanentWitness(scan, start, host)
            if (fastWitness >= 0) {
                scan = settlePermanent(scan, fastWitness, host)
                continue
            }
            val length = page.length[slot]
            val end = start + length
            var witness = -1
            var resuming = scan == permanentCursor && permanentLitOffset > 2
            if (resuming && permanentUnassigned >= 0 && host.truth(permanentUnassigned) == false) {
                resetPermanentLitScan()
                resuming = false
            }
            var unassigned = when {
                resuming && permanentUnassigned >= 0 && host.truth(permanentUnassigned) == true -> {
                    witness = permanentUnassigned
                    -1
                }
                resuming && permanentUnassigned >= 0 && host.truth(permanentUnassigned) == null -> permanentUnassigned
                !resuming && host.truth(literalPool[physical(start)]) == null -> literalPool[physical(start)]
                !resuming && host.truth(literalPool[physical(start + 1)]) == null -> literalPool[physical(start + 1)]
                else -> -1
            }
            val startOffset = if (resuming && permanentLitOffset < length) permanentLitOffset else 2
            if (witness < 0) for (pos in start + startOffset until end) {
                if ((steps++ and SEARCH_SCAN_POLL_MASK) == 0 && cancelled()) {
                    if (scan == permanentCursor) {
                        permanentLitOffset = pos - start
                        permanentUnassigned = unassigned
                    }
                    return PERMANENT_SCAN_CANCELLED
                }
                meter?.charge(1L)
                val lit = literalPool[physical(pos)]
                when (host.truth(lit)) {
                    true -> {
                        witness = lit
                        break
                    }
                    null -> if (unassigned < 0) unassigned = lit
                    false -> Unit
                }
            }
            if (witness >= 0) {
                scan = settlePermanent(scan, witness, host)
                continue
            }
            if (unassigned >= 0) {
                if (scan == permanentCursor) resetPermanentLitScan()
                return unassigned
            }
            if (scan == permanentCursor) resetPermanentLitScan()
            scan++
        }
        return PERMANENT_SCAN_NONE
    }

    private fun fastPermanentWitness(scan: Int, start: Int, host: ClauseWatchHost): Int {
        val cached = permanentWitness[scan]
        if (cached >= 0 && host.truth(cached) == true) return cached
        val l0 = literalPool[physical(start)]
        if (host.truth(l0) == true) return l0
        val l1 = literalPool[physical(start + 1)]
        return if (host.truth(l1) == true) l1 else -1
    }

    // Records the literal that satisfies the clause at [scan], or drops a clause satisfied at the root. Returns the
    // position to scan next.
    private fun settlePermanent(scan: Int, witness: Int, host: ClauseWatchHost): Int {
        val level = host.levelOf(witness)
        if (level == 0) {
            dropPermanentAt(scan)
            return scan
        }
        permanentWitness[scan] = witness
        advancePermanentCursor(scan, level)
        return scan + 1
    }

    private fun dropPermanentAt(scan: Int) {
        val last = permanentClauses.size - 1
        if (scan != last) {
            permanentClauses[scan] = permanentClauses[last]
            permanentWitness[scan] = permanentWitness[last]
        }
        permanentClauses.truncateTo(last)
        permanentWitness.truncateTo(last)
        if (scan == permanentCursor) resetPermanentLitScan()
    }

    private fun advancePermanentCursor(scan: Int, witnessLevel: Int) {
        if (scan != permanentCursor) return
        val top = permanentRewindLevel.size - 1
        if (top < 0 || witnessLevel > permanentRewindLevel[top]) {
            permanentRewindLevel.add(witnessLevel)
            permanentRewindCursor.add(permanentCursor)
        }
        permanentCursor++
        resetPermanentLitScan()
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
    // Phase 3 slides live clause entries left-to-right in literalPool using each entry's 2-int header.
    fun advanceReclamation(budget: SharedReclamationBudget, sweepExternalQueues: (SharedReclamationBudget) -> Unit) {
        if (reclaimPhase == RECLAIM_IDLE) {
            if (!shouldReclaim()) return
            budget.pay(8L, scratchBytes)
            reclaimPhase = RECLAIM_SWEEP_WATCHES
            reclaimIdBoundary = nextClauseId
            reclaimRetireCutoff = nextRetireSerial
            reclaimDenseLimit = denseWatches.size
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
        if (reclaimPhase == RECLAIM_SLIDE_LITERALS) {
            slideLiteralsStep(budget)
        }
    }

    private fun sweepWatchesStep(
        budget: SharedReclamationBudget,
        sweepExternalQueues: (SharedReclamationBudget) -> Unit,
    ) {
        while (reclaimWatchIdx < reclaimDenseLimit) {
            val list = denseWatches[reclaimWatchIdx]
            if (list != null && list.size > 0) {
                sweepWatchList(reclaimWatchIdx, list, budget)
            } else {
                reclaimWatchListCursor = -1
                if ((reclaimWatchIdx and 63) == 0) {
                    budget.pay(1L, scratchBytes)
                }
            }
            reclaimWatchIdx++
        }
        while (true) {
            val node = reclaimSparse ?: break
            if (reclaimWatchListCursor < 0) budget.pay(1L, scratchBytes)
            sweepWatchList(node.key, node.entries, budget)
            reclaimSparse = node.next
            if (node.entries.size == 0) removeSparse(node.key)
        }
        reclaimUnitCursor = minOf(reclaimUnitCursor, unitClauses.size)
        while (reclaimUnitCursor > 0) {
            budget.pay(1L, scratchBytes)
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
    private fun sweepWatchList(literal: Int, list: LongArrayList, budget: SharedReclamationBudget) {
        var cursor = if (reclaimWatchListCursor < 0) list.size else minOf(reclaimWatchListCursor, list.size)
        reclaimWatchListCursor = cursor
        while (cursor > 0) {
            budget.pay(1L, scratchBytes)
            val next = cursor - 1
            if (list[next] == DEAD_WATCH || isRetired(watchClause(list[next]))) {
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

    private fun collectFreeIdsStep(budget: SharedReclamationBudget) {
        while (reclaimClauseCursor < reclaimIdBoundary) {
            val id = reclaimClauseCursor
            budget.pay(1L, scratchBytes)
            val page = pageOf(id)
            val slot = slotOf(id)
            val flags = page.flags[slot].toInt()
            if ((flags and FLAG_RETIRED) != 0 && (flags and FLAG_FREED) == 0 &&
                page.usedEpoch[slot] < reclaimRetireCutoff
            ) {
                page.flags[slot] = (flags or FLAG_FREED).toByte()
                freeClauseIds.add(id)
                retiredSlots--
            }
            reclaimClauseCursor++
        }
        reclaimPhase = RECLAIM_SLIDE_LITERALS
        reclaimReadLit = 0
        reclaimWriteLit = 0
    }

    private fun slideLiteralsStep(budget: SharedReclamationBudget) {
        while (reclaimReadLit < literalSize) {
            if (slidingId < 0) {
                budget.pay(1L, scratchBytes)
                val len = literalPool[reclaimReadLit]
                val id = literalPool[reclaimReadLit + 1]
                slidingEnd = reclaimReadLit + LITERAL_HEADER_INTS + len
                val page = pageOf(id)
                val slot = slotOf(id)
                if ((page.flags[slot].toInt() and FLAG_RETIRED) != 0 ||
                    page.start[slot] != reclaimReadLit + LITERAL_HEADER_INTS
                ) {
                    reclaimReadLit = slidingEnd
                    continue
                }
                if (reclaimWriteLit == reclaimReadLit) {
                    reclaimWriteLit = slidingEnd
                    reclaimReadLit = slidingEnd
                    continue
                }
                slidingId = id
                slidingCursor = reclaimReadLit
            }
            if (!isRetired(slidingId)) {
                while (slidingCursor < slidingEnd) {
                    budget.pay(1L, scratchBytes)
                    literalPool[reclaimWriteLit + (slidingCursor - reclaimReadLit)] = literalPool[slidingCursor]
                    slidingCursor++
                }
                pageOf(slidingId).start[slotOf(slidingId)] = reclaimWriteLit + LITERAL_HEADER_INTS
                reclaimWriteLit += slidingEnd - reclaimReadLit
            }
            reclaimReadLit = slidingEnd
            slidingId = -1
        }
        literalSize = reclaimWriteLit
        reclaimPhase = RECLAIM_IDLE
    }

    private fun computeLbd(id: Int, host: ClauseWatchHost): Int {
        val page = pageOf(id)
        val slot = slotOf(id)
        val start = page.start[slot]
        val end = start + page.length[slot]
        marks.clear()
        var distinct = 0
        for (pos in start until end) {
            val level = host.levelOf(literalPool[physical(pos)])
            marks.ensureCapacity(level + 1)
            if (marks.add(level)) distinct++
        }
        return distinct
    }

    private fun removeWatchSlot(literal: Int, watchPos: IntArray, slotIndex: Int) {
        val pos = watchPos[slotIndex]
        watchPos[slotIndex] = -1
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
        list[pos] = packWatch(blocker, clauseId, binary = false)
    }

    private fun onWatchMoved(listLiteral: Int, entry: Long, from: Int, to: Int) {
        if (entry == DEAD_WATCH) return
        val id = watchClause(entry)
        val page = pageOf(id)
        val slot = slotOf(id)
        val base = slot shl 1
        val p0 = page.watchPos[base]
        val p1 = page.watchPos[base + 1]
        if (p0 == from) {
            if (p1 != from || literalPool[physical(page.start[slot])] == listLiteral) {
                page.watchPos[base] = to
            } else {
                page.watchPos[base + 1] = to
            }
        } else if (p1 == from) {
            page.watchPos[base + 1] = to
        }
    }

    private fun findSignature(head: IntArray, hash: Int, literals: IntArray, meter: WorkMeter?): Int {
        var id = head[hash and (head.size - 1)] - 1
        while (id >= 0) {
            meter?.charge(1L)
            val page = pageOf(id)
            val slot = slotOf(id)
            if (page.hash[slot] == hash && sameLiterals(id, literals, meter)) return id
            id = page.sigNext[slot]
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
        val page = pageOf(id)
        val slot = slotOf(id)
        page.sigNext[slot] = next
        page.sigPrev[slot] = -1
        if (next >= 0) pageOf(next).sigPrev[slotOf(next)] = id
        sigHead[bucket] = id + 1
    }

    private fun unlinkSignature(id: Int) {
        signatureUnlinkVisits++
        val page = pageOf(id)
        val slot = slotOf(id)
        val prev = page.sigPrev[slot]
        val next = page.sigNext[slot]
        if (prev >= 0) {
            pageOf(prev).sigNext[slotOf(prev)] = next
        } else {
            val hash = page.hash[slot]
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
        if (next >= 0) pageOf(next).sigPrev[slotOf(next)] = prev
        page.sigPrev[slot] = -1
        page.sigNext[slot] = -1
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
                val page = pageOf(id)
                val slot = slotOf(id)
                val next = page.sigNext[slot]
                old[migratingSlot] = next + 1
                if (next >= 0) pageOf(next).sigPrev[slotOf(next)] = -1
                prependSignature(id, page.hash[slot])
            } else if (++migratingSlot == old.size) {
                migratingHead = null
                return
            }
        }
    }

    private fun bucketIndex(tier: Byte, lbd: Int): Int {
        val band = when (tier) {
            TIER_MID_USED -> BAND_MID_USED
            TIER_MID_IDLE -> BAND_MID_IDLE
            else -> BAND_LOCAL
        }
        return band * MAX_TRACKED_LBD + (lbd.coerceIn(1, MAX_TRACKED_LBD) - 1)
    }

    private fun linkBucket(id: Int, bucket: Int) {
        val tail = bucketTail[bucket]
        val page = pageOf(id)
        val slot = slotOf(id)
        page.bucketPrev[slot] = tail
        page.bucketNext[slot] = -1
        if (tail >= 0) pageOf(tail).bucketNext[slotOf(tail)] = id else bucketHead[bucket] = id
        bucketTail[bucket] = id
        page.bucketOfClause[slot] = bucket
    }

    private fun unlinkBucket(id: Int) {
        val page = pageOf(id)
        val slot = slotOf(id)
        val bucket = page.bucketOfClause[slot]
        if (bucket < 0) return
        val prev = page.bucketPrev[slot]
        val next = page.bucketNext[slot]
        if (capActive && capBucket == bucket && capCursor == id) {
            capCursor = prev
        }
        if (agingCursor == id) {
            agingCursor = prev
            demotionPending = false
        }
        if (prev >= 0) pageOf(prev).bucketNext[slotOf(prev)] = next else bucketHead[bucket] = next
        if (next >= 0) pageOf(next).bucketPrev[slotOf(next)] = prev else bucketTail[bucket] = prev
        page.bucketPrev[slot] = -1
        page.bucketNext[slot] = -1
        page.bucketOfClause[slot] = -1
    }

    private fun moveBucket(id: Int, nextTier: Byte, lbd: Int) {
        if (nextTier == TIER_MID_USED) agingDue = true
        val target = bucketIndex(nextTier, lbd)
        val page = pageOf(id)
        val slot = slotOf(id)
        page.tier[slot] = nextTier
        if (page.bucketOfClause[slot] == target) return
        unlinkBucket(id)
        linkBucket(id, target)
    }

    private fun sameLiterals(id: Int, right: IntArray, meter: WorkMeter?): Boolean {
        val page = pageOf(id)
        val slot = slotOf(id)
        val start = page.start[slot]
        val len = page.length[slot]
        if (len != right.size) return false
        if (len == 1) return literalPool[physical(start)] == right[0]
        if (len == 2) {
            val a = literalPool[physical(start)]
            val b = literalPool[physical(start + 1)]
            return (a == right[0] && b == right[1]) || (a == right[1] && b == right[0])
        }
        // O(k) stamp check for the common distinct-literal case with dense literal ids.
        var maxLit = -1
        for (i in 0 until len) {
            meter?.charge(1L)
            val l = literalPool[physical(start + i)]
            if (l < 0 || l >= LEARNED_MAX_DENSE_EQ_LITERAL) return sameLiteralsSparse(start, len, right, meter)
            if (l > maxLit) maxLit = l
        }
        storedMarks.ensureCapacity(maxLit + 1)
        storedMarks.clear()
        for (i in 0 until len) {
            if (!storedMarks.add(literalPool[physical(start + i)])) return sameLiteralsSparse(start, len, right, meter)
        }
        marks.ensureCapacity(maxLit + 1)
        marks.clear()
        for (l in right) {
            meter?.charge(1L)
            if (l < 0 || l > maxLit || l !in storedMarks || !marks.add(l)) return false
        }
        return true
    }

    private fun sameLiteralsSparse(start: Int, len: Int, right: IntArray, meter: WorkMeter?): Boolean {
        val counts = MutableIntIntMap()
        for (i in 0 until len) {
            meter?.charge(1L)
            counts.addTo(literalPool[physical(start + i)], 1)
        }
        for (literal in right) {
            meter?.charge(1L)
            val count = counts.getOrDefault(literal, 0)
            if (count == 0) return false
            counts.put(literal, count - 1)
        }
        return true
    }

    private fun ensureClauseCapacity(required: Int, meter: WorkMeter?) {
        val lastId = required - 1
        val pageIndex = lastId ushr LEARNED_CLAUSE_PAGE_SHIFT
        val slot = lastId and LEARNED_CLAUSE_PAGE_MASK
        if (pageIndex < pages.size) {
            val existing = pages[pageIndex]
            if (existing != null && slot < existing.capacity) return
        }
        if (pageIndex >= pages.size) {
            val oldSize = pages.size
            val nextSize = maxOf(pageIndex + 1, if (oldSize == 0) 1 else oldSize shl 1)
            meter?.charge((oldSize + nextSize).toLong())
            pages = pages.copyOf(nextSize)
        }
        val existing = pages[pageIndex]
        if (existing == null) {
            val capacity = if (pageIndex == 0) {
                var cap = LEARNED_INITIAL_CLAUSE_CAPACITY
                while (cap <= slot) cap = minOf(LEARNED_CLAUSE_PAGE_SIZE, cap shl 1)
                cap
            } else {
                LEARNED_CLAUSE_PAGE_SIZE
            }
            meter?.charge(capacity.toLong())
            pages[pageIndex] = ClausePage(capacity)
        } else if (slot >= existing.capacity) {
            val oldCap = existing.capacity
            var nextCap = oldCap
            while (nextCap <= slot) nextCap = minOf(LEARNED_CLAUSE_PAGE_SIZE, nextCap shl 1)
            meter?.charge((oldCap + nextCap).toLong())
            existing.growTo(nextCap)
        }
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

        private val EMPTY_PAGES = emptyArray<ClausePage?>()

        private const val LITERAL_HEADER_INTS = 2

        private const val TIER_CORE: Byte = 0
        private const val TIER_MID_USED: Byte = 1
        private const val TIER_MID_IDLE: Byte = 2
        private const val TIER_LOCAL: Byte = 3

        private const val BAND_MID_USED = 0
        private const val BAND_MID_IDLE = 1
        private const val BAND_LOCAL = 2
        private const val NUM_BUCKETS = 3 * MAX_TRACKED_LBD

        private const val FLAG_RETIRED = 1
        private const val FLAG_PERMANENT = 2
        private const val FLAG_ATTACHED = 4
        private const val FLAG_PENDING_ATTACH = 8
        private const val FLAG_PENDING_RECHECK = 16
        private const val FLAG_ASSERTED = 32
        private const val FLAG_CONSUMED = 64
        private const val FLAG_FREED = 128

        private const val RECLAIM_IDLE = 0
        private const val RECLAIM_SWEEP_WATCHES = 1
        private const val RECLAIM_COLLECT_IDS = 2
        private const val RECLAIM_SLIDE_LITERALS = 3

        private const val EXISTING_BIT = Int.MIN_VALUE
        private const val CLAUSE_ID_MASK = Int.MAX_VALUE
    }
}

internal class SharedReclamationBudget(
    private val allowance: Long,
    private val scratchAllowance: Long,
    private val cancelled: () -> Boolean,
    private val charge: () -> Unit,
) {
    private var work = 0L

    fun pay(amount: Long, scratchBytes: Long = 64L) {
        poll()
        if (scratchBytes > scratchAllowance || amount > allowance - work) throw Stopped()
        var remaining = amount
        while (remaining-- > 0L) {
            poll()
            charge()
            work++
        }
        poll()
    }

    private fun poll() {
        if (cancelled()) throw Stopped()
    }

    class Stopped : RuntimeException()
}
