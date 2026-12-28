package com.eignex.klause.solver.search

import com.eignex.klause.util.WorkMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap

// Flat primitive-array learned-clause store with 2-watched literals, blocker literals, binary-clause fast paths,
// O(1) LBD-tier reduction buckets, trail-synchronized permanent-clause tracking, and incremental 3-phase reclamation.
internal class FlatLearnedClauseStore(
    private val glueLbd: Int,
    private val charge: WorkMeter? = null,
    private val meterSource: (() -> WorkMeter?)? = null,
) {
    private val midLbd = maxOf(glueLbd, DEFAULT_MID_LBD)

    // Each clause entry in literalPool is stored as [length, clauseId, lit_0, ..., lit_{length-1}];
    // clauseStart[id] points to lit_0. The 2-int header allows resumable in-place left-to-right arena compaction.
    private var literalPool = IntArray(LEARNED_INITIAL_LITERAL_CAPACITY)
    private var literalSize = 0

    private var clauseStart = IntArray(LEARNED_INITIAL_CLAUSE_CAPACITY)
    private var clauseLength = IntArray(LEARNED_INITIAL_CLAUSE_CAPACITY)
    private var clauseLbd = IntArray(LEARNED_INITIAL_CLAUSE_CAPACITY)
    private var clauseTier = ByteArray(LEARNED_INITIAL_CLAUSE_CAPACITY)
    private var clauseFlags = ByteArray(LEARNED_INITIAL_CLAUSE_CAPACITY)
    private var clauseUsedEpoch = LongArray(LEARNED_INITIAL_CLAUSE_CAPACITY)
    private var clauseSerial = LongArray(LEARNED_INITIAL_CLAUSE_CAPACITY)
    private var clauseReasonCount = IntArray(LEARNED_INITIAL_CLAUSE_CAPACITY)
    private var clauseHash = IntArray(LEARNED_INITIAL_CLAUSE_CAPACITY)

    // Order-independent signature hash table for clause deduplication.
    private var sigHead = IntArray(LEARNED_INITIAL_SIG_CAPACITY) { -1 }
    private var sigNext = IntArray(LEARNED_INITIAL_CLAUSE_CAPACITY) { -1 }
    private var sigCount = 0

    // Intrusive doubly-linked LBD-tier buckets over reducible clause ids (oldest at head, newest at tail).
    // Bands: 0 = MID_USED, 1 = MID_IDLE, 2 = LOCAL. Higher band/LBD/age are evicted first.
    private val bucketHead = IntArray(NUM_BUCKETS) { -1 }
    private val bucketTail = IntArray(NUM_BUCKETS) { -1 }
    private var bucketPrev = IntArray(LEARNED_INITIAL_CLAUSE_CAPACITY) { -1 }
    private var bucketNext = IntArray(LEARNED_INITIAL_CLAUSE_CAPACITY) { -1 }
    private var bucketOfClause = IntArray(LEARNED_INITIAL_CLAUSE_CAPACITY) { -1 }

    // Watched-literal postings storing packed (blocker: Int, binaryFlag + clauseId: Int) entries.
    private var denseWatches: Array<LongArrayList?> = emptyArray()
    private var sparseWatches: MutableIntObjectMap<LongArrayList>? = null

    private val unitClauses = IntArrayList()
    private val freeClauseIds = IntArrayList()

    // Permanent non-unit clauses with a trail-synchronized cursor so unassignedPermanentLiteral is amortized O(1).
    private val permanentClauses = IntArrayList()
    private val permanentWitness = IntArrayList()
    private var permanentCursor = 0
    private val permanentCursorAtLevel = IntArrayList().apply { add(0) }

    // Reusable scratch for O(k) LBD recomputation and clause equality checks.
    private var lbdStamps = IntArray(0)
    private var lbdStamp = 0
    private var eqStamps = IntArray(0)
    private var eqStamp = 0

    // Incremental reduction cursor kept consistent across bucket unlinks.
    internal var capActive = false
    internal var capBucket = -1
    internal var capCursor = -1
    internal var capBoundary = -1L
    internal var capRemaining = 0
    internal var capUseEpoch = 0L
    internal var capDropped = false
    private var prevReductionEpoch = -1L

    // Incremental 3-phase reclamation state (resumable across bounded reclamation windows).
    private var reclaimPhase = RECLAIM_IDLE
    private var reclaimIdBoundary = 0
    private var reclaimRetireCutoff = 0L
    private var reclaimWatchIdx = 0
    private var reclaimSparseKeys: IntArray? = null
    private var reclaimSparseIdx = 0
    private var reclaimUnitsSwept = false
    private var reclaimClauseCursor = 0
    private var reclaimReadLit = 0
    private var reclaimWriteLit = 0

    private var nextClauseId = 0
    private var nextSerial = 0L
    private var nextRetireSerial = 0L
    var size = 0
        private set
    var retiredSlots = 0
        private set
    val unitCount: Int get() = unitClauses.size
    var useEpoch = 0L
        private set
    var watchVisits = 0L
        private set

    private fun activeMeter(): WorkMeter? = charge ?: meterSource?.invoke()

    val allocatedSlots: Int get() = nextClauseId
    val usedLiteralInts: Int get() = literalSize
    val hasPermanent: Boolean get() = permanentClauses.size > 0
    val reclaimActive: Boolean get() = reclaimPhase != RECLAIM_IDLE
    val scratchBytes: Long get() = 64L

    fun isRetired(id: Int): Boolean = (clauseFlags[id].toInt() and FLAG_RETIRED) != 0
    fun isFreed(id: Int): Boolean = (clauseFlags[id].toInt() and FLAG_FREED) != 0
    fun isPermanent(id: Int): Boolean = (clauseFlags[id].toInt() and FLAG_PERMANENT) != 0
    fun isAttached(id: Int): Boolean = (clauseFlags[id].toInt() and FLAG_ATTACHED) != 0
    fun isPendingAttach(id: Int): Boolean = (clauseFlags[id].toInt() and FLAG_PENDING_ATTACH) != 0
    fun isPendingRecheck(id: Int): Boolean = (clauseFlags[id].toInt() and FLAG_PENDING_RECHECK) != 0
    fun isAsserted(id: Int): Boolean = (clauseFlags[id].toInt() and FLAG_ASSERTED) != 0
    fun isConsumed(id: Int): Boolean = (clauseFlags[id].toInt() and FLAG_CONSUMED) != 0

    fun setPendingAttach(id: Int) {
        clauseFlags[id] = (clauseFlags[id].toInt() or FLAG_PENDING_ATTACH).toByte()
    }

    fun clearPendingAttach(id: Int) {
        clauseFlags[id] = (clauseFlags[id].toInt() and FLAG_PENDING_ATTACH.inv()).toByte()
    }

    fun setPendingRecheck(id: Int) {
        clauseFlags[id] = (clauseFlags[id].toInt() or FLAG_PENDING_RECHECK).toByte()
    }

    fun clearPendingRecheck(id: Int) {
        clauseFlags[id] = (clauseFlags[id].toInt() and FLAG_PENDING_RECHECK.inv()).toByte()
    }

    fun markAsserted(id: Int): Boolean {
        if (isAsserted(id)) return false
        clauseFlags[id] = (clauseFlags[id].toInt() or FLAG_ASSERTED).toByte()
        return true
    }

    fun markConsumed(id: Int): Boolean {
        if (isConsumed(id)) return false
        clauseFlags[id] = (clauseFlags[id].toInt() or FLAG_CONSUMED).toByte()
        return true
    }

    fun lbdOf(id: Int): Int = clauseLbd[id]
    fun lengthOf(id: Int): Int = clauseLength[id]
    fun reasonCount(id: Int): Int = clauseReasonCount[id]
    fun incrementReasonCount(id: Int) {
        clauseReasonCount[id]++
    }

    fun decrementReasonCount(id: Int) {
        clauseReasonCount[id]--
    }

    fun explanationOf(id: Int): SearchExplanation {
        chargeExplanation(id)
        return copyExplanation(id)
    }

    fun chargeExplanation(id: Int) {
        activeMeter()?.charge(clauseLength[id].toLong() + 4L)
    }

    fun copyExplanation(id: Int): SearchExplanation {
        val start = clauseStart[id]
        val len = clauseLength[id]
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
        val mask = sigHead.size - 1
        var existing = sigHead[hash and mask]
        while (existing >= 0) {
            meter?.charge(1L)
            if (!isRetired(existing) && clauseHash[existing] == hash && sameLiterals(existing, literals, meter)) {
                if (permanent && !isPermanent(existing)) promoteToPermanent(existing)
                return existing or EXISTING_BIT
            }
            existing = sigNext[existing]
        }

        val id = if (reclaimPhase == RECLAIM_IDLE && freeClauseIds.size > 0) {
            val popped = freeClauseIds[freeClauseIds.size - 1]
            freeClauseIds.truncateTo(freeClauseIds.size - 1)
            popped
        } else {
            nextClauseId++
        }
        ensureClauseCapacity(id + 1)
        ensureLiteralCapacity(literalSize + literals.size + LITERAL_HEADER_INTS)
        meter?.charge(literals.size.toLong() + 16L)
        literalPool[literalSize] = literals.size
        literalPool[literalSize + 1] = id
        val start = literalSize + LITERAL_HEADER_INTS
        literals.copyInto(literalPool, start)
        literalSize = start + literals.size

        clauseStart[id] = start
        clauseLength[id] = literals.size
        clauseLbd[id] = lbd
        clauseFlags[id] = if (permanent) FLAG_PERMANENT.toByte() else 0
        clauseUsedEpoch[id] = -1L
        clauseSerial[id] = nextSerial++
        clauseReasonCount[id] = 0
        clauseHash[id] = hash
        bucketPrev[id] = -1
        bucketNext[id] = -1
        bucketOfClause[id] = -1

        linkSignature(id, hash)
        if (permanent) {
            clauseTier[id] = TIER_CORE
            if (literals.size >= 2) {
                permanentClauses.add(id)
                permanentWitness.add(-1)
            }
        } else if (literals.size == 1 || lbd <= glueLbd) {
            clauseTier[id] = TIER_CORE
        } else {
            val tier = if (lbd <= midLbd) TIER_MID_IDLE else TIER_LOCAL
            clauseTier[id] = tier
            linkBucket(id, bucketIndex(tier, lbd))
        }
        size++
        return id
    }

    private fun promoteToPermanent(id: Int) {
        if (isPermanent(id)) return
        clauseFlags[id] = (clauseFlags[id].toInt() or FLAG_PERMANENT).toByte()
        unlinkBucket(id)
        clauseTier[id] = TIER_CORE
        if (clauseLength[id] >= 2) {
            permanentClauses.add(id)
            permanentWitness.add(-1)
        }
    }

    fun beginUseWindow(): Long = useEpoch++

    fun onEnterLevel() {
        permanentCursorAtLevel.add(permanentCursor)
    }

    fun onRetraction(decisionLevel: Int) {
        if (decisionLevel + 1 < permanentCursorAtLevel.size) {
            val saved = permanentCursorAtLevel[decisionLevel + 1]
            if (saved < permanentCursor) permanentCursor = saved
            permanentCursorAtLevel.truncateTo(decisionLevel + 1)
        }
    }

    fun isProtected(id: Int): Boolean = isRetired(id) || isPermanent(id) || clauseLength[id] == 1 ||
        clauseLbd[id] <= glueLbd || clauseReasonCount[id] > 0 || isPendingAttach(id)

    fun retire(id: Int, budget: SharedReclamationBudget) {
        check(!isRetired(id) && clauseReasonCount[id] == 0 && !isPendingAttach(id))
        budget.pay(LEARNED_RETIRE_WORK, scratchBytes)
        retireUnchecked(id)
    }

    fun retireScoped(id: Int) {
        check(!isPermanent(id)) { "permanent root-valid lemmas are not retired when a binding ends" }
        check(clauseReasonCount[id] == 0)
        retireUnchecked(id)
    }

    fun sweepRetiredUnits() {
        if (unitClauses.size == 0) return
        var write = 0
        for (i in 0 until unitClauses.size) {
            val id = unitClauses[i]
            if (!isRetired(id)) unitClauses[write++] = id
        }
        unitClauses.truncateTo(write)
    }

    private fun retireUnchecked(id: Int) {
        unlinkBucket(id)
        unlinkSignature(id)
        clauseFlags[id] = (clauseFlags[id].toInt() or FLAG_RETIRED).toByte()
        clauseStart[id] = -1
        clauseLength[id] = 0
        // Retired clauses no longer track usage epochs; reuse the slot to record retirement order for safe recycling.
        clauseUsedEpoch[id] = nextRetireSerial++
        size--
        retiredSlots++
    }

    // Resets all storage when no live clauses remain (for example after retiring a binding scope with empty base).
    fun clearAll() {
        check(size == 0)
        literalSize = 0
        nextClauseId = 0
        retiredSlots = 0
        sigCount = 0
        sigHead.fill(-1)
        bucketHead.fill(-1)
        bucketTail.fill(-1)
        unitClauses.clear()
        permanentClauses.clear()
        permanentWitness.clear()
        permanentCursor = 0
        for (i in 0 until permanentCursorAtLevel.size) permanentCursorAtLevel[i] = 0
        freeClauseIds.clear()
        for (i in denseWatches.indices) denseWatches[i]?.clear()
        sparseWatches?.clear()
        capActive = false
        reclaimPhase = RECLAIM_IDLE
        reclaimSparseKeys = null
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
        if (!capActive) {
            if (size <= cap) {
                ageMidUsed(budget)
                return
            }
            budget.pay(8L, scratchBytes)
            capActive = true
            capBucket = NUM_BUCKETS - 1
            capBoundary = nextSerial - 1L
            capRemaining = size - cap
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
                    return
                }
                capCursor = bucketTail[capBucket]
            }
            val id = capCursor
            budget.pay(1L, scratchBytes)
            val prev = bucketPrev[id]
            if (clauseSerial[id] <= capBoundary && !isProtected(id) && clauseUsedEpoch[id] < capUseEpoch) {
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
        val cutoff = prevReductionEpoch
        if (cutoff < 0L) return
        for (offset in MAX_TRACKED_LBD - 1 downTo 0) {
            var id = bucketTail[offset]
            while (id >= 0) {
                val prev = bucketPrev[id]
                if (clauseUsedEpoch[id] < cutoff) {
                    budget.pay(2L, scratchBytes)
                    val targetTier = if (clauseLbd[id] <= midLbd) TIER_MID_IDLE else TIER_LOCAL
                    moveBucket(id, targetTier, clauseLbd[id])
                }
                id = prev
            }
        }
    }

    fun attach(id: Int, host: ClauseWatchHost): ComponentResult {
        val meter = activeMeter()
        val start = clauseStart[id]
        val len = clauseLength[id]
        val end = start + len
        meter?.charge(4L)
        orderWatches(start, end, host, meter)
        val l0 = literalPool[start]
        if (len == 1) {
            clauseFlags[id] = (clauseFlags[id].toInt() or FLAG_ATTACHED).toByte()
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
        val l1 = literalPool[start + 1]
        val binary = len == 2
        addWatch(l0, blocker = l1, clauseId = id, binary = binary, meter = meter)
        addWatch(l1, blocker = l0, clauseId = id, binary = binary, meter = meter)
        clauseFlags[id] = (clauseFlags[id].toInt() or FLAG_ATTACHED).toByte()
        val truth0 = host.truth(l0)
        if (truth0 == true) return ComponentResult.Consistent
        if (truth0 == false) return conflict(id, host)
        if (host.truth(l1) != false) return ComponentResult.Consistent
        return imply(id, l0, host)
    }

    fun recheck(id: Int, host: ClauseWatchHost, preserveReason: ((Int) -> Unit)? = null): ComponentResult {
        if (isRetired(id)) return ComponentResult.Consistent
        if (!isAttached(id)) return attach(id, host)
        val meter = activeMeter()
        val start = clauseStart[id]
        val len = clauseLength[id]
        if (len == 1) {
            meter?.charge(1L)
            watchVisits++
            val lit = literalPool[start]
            return when (host.truth(lit)) {
                true -> ComponentResult.Consistent
                false -> conflict(id, host)
                null -> imply(id, lit, host)
            }
        }
        val old0 = literalPool[start]
        val old1 = literalPool[start + 1]
        if (host.truth(old0) != false && host.truth(old1) != false) {
            watchVisits++
            return ComponentResult.Consistent
        }
        // Re-learning can reorder the literals of a pinned reason before its first read.
        if (clauseReasonCount[id] > 0 && preserveReason != null) {
            val implied = if (host.truth(old0) == true) old0 else old1
            preserveReason(implied ushr 1)
        }
        // Restore the two-watched-literal invariant when backtracking or re-learning left a falsified watch.
        orderWatches(start, start + len, host, meter)
        val new0 = literalPool[start]
        val new1 = literalPool[start + 1]
        if (len > 2 && !((new0 == old0 && new1 == old1) || (new0 == old1 && new1 == old0))) {
            removeWatch(old0, id)
            removeWatch(old1, id)
            addWatch(new0, blocker = new1, clauseId = id, binary = false, meter = meter)
            addWatch(new1, blocker = new0, clauseId = id, binary = false, meter = meter)
        }
        watchVisits++
        val truth0 = host.truth(new0)
        if (truth0 == true) return ComponentResult.Consistent
        if (truth0 == false) return conflict(id, host)
        if (host.truth(new1) != false) return ComponentResult.Consistent
        return imply(id, new0, host)
    }

    fun propagateUnits(host: ClauseWatchHost): ComponentResult {
        var source = 0
        var target = 0
        var outcome: ComponentResult = ComponentResult.Consistent
        while (source < unitClauses.size) {
            val id = unitClauses[source++]
            if (isRetired(id)) continue
            val lit = literalPool[clauseStart[id]]
            if (host.truth(lit) == true && host.levelOf(lit) == 0) continue
            val result = recheck(id, host)
            if (result is ComponentResult.Consistent && host.truth(lit) == true && host.levelOf(lit) == 0) {
                continue
            }
            unitClauses[target++] = id
            if (result !is ComponentResult.Consistent) {
                outcome = result
                break
            }
        }
        while (source < unitClauses.size) {
            val id = unitClauses[source++]
            if (!isRetired(id)) unitClauses[target++] = id
        }
        unitClauses.truncateTo(target)
        return outcome
    }

    fun propagate(falsified: Int, host: ClauseWatchHost, trail: SearchTrail): ComponentResult {
        val meter = activeMeter()
        meter?.charge(1L)
        val watching = watchesOf(falsified) ?: return ComponentResult.Consistent
        var source = 0
        var target = 0
        var outcome: ComponentResult = ComponentResult.Consistent
        while (source < watching.size) {
            val entry = watching[source++]
            val id = watchClauseId(entry)
            if (isRetired(id)) continue
            meter?.charge(1L)
            watchVisits++
            val blocker = watchBlocker(entry)
            val blockerTruth = trail.literalTruth(blocker)
            if (blockerTruth == 1) {
                watching[target++] = entry
                continue
            }
            if (watchIsBinary(entry)) {
                watching[target++] = entry
                outcome = if (blockerTruth == 0) conflict(id, host) else imply(id, blocker, host)
                if (outcome !is ComponentResult.Consistent) break
                continue
            }
            val start = clauseStart[id]
            val end = start + clauseLength[id]
            if (literalPool[start] == falsified) {
                literalPool[start] = literalPool[start + 1]
                literalPool[start + 1] = falsified
            }
            val other = literalPool[start]
            val otherTruth = if (other == blocker) blockerTruth else trail.literalTruth(other)
            if (otherTruth == 1) {
                watching[target++] = packWatch(other, id, binary = false)
                continue
            }
            var replacement = -1
            for (pos in start + 2 until end) {
                meter?.charge(1L)
                if (!trail.isFalseLiteral(literalPool[pos])) {
                    replacement = pos
                    break
                }
            }
            if (replacement >= 0) {
                val moved = literalPool[replacement]
                literalPool[start + 1] = moved
                literalPool[replacement] = falsified
                addWatch(moved, blocker = other, clauseId = id, binary = false, meter = meter)
                continue
            }
            watching[target++] = packWatch(other, id, binary = false)
            outcome = if (otherTruth == 0) conflict(id, host) else imply(id, other, host)
            if (outcome !is ComponentResult.Consistent) break
        }
        while (source < watching.size) watching[target++] = watching[source++]
        watching.truncateTo(target)
        if (target == 0 && (falsified < 0 || falsified >= MAX_DENSE_CLAUSE_LITERAL)) {
            sparseWatches?.remove(falsified)
        }
        return outcome
    }

    fun noteUsedInConflict(id: Int, host: ClauseWatchHost) {
        if (isRetired(id)) return
        clauseUsedEpoch[id] = useEpoch
        if (isPermanent(id) || clauseLength[id] <= 1) return
        val newLbd = computeLbd(id, host)
        if (newLbd < clauseLbd[id]) {
            clauseLbd[id] = newLbd
            if (newLbd <= glueLbd) {
                unlinkBucket(id)
                clauseTier[id] = TIER_CORE
                return
            }
        }
        if (clauseLbd[id] > glueLbd && clauseTier[id] != TIER_MID_USED) {
            moveBucket(id, TIER_MID_USED, clauseLbd[id])
        }
    }

    private fun noteUsed(id: Int) {
        clauseUsedEpoch[id] = useEpoch
        if (!isPermanent(id) && clauseLength[id] > 1 && clauseLbd[id] > glueLbd && clauseTier[id] != TIER_MID_USED) {
            moveBucket(id, TIER_MID_USED, clauseLbd[id])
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
        if (isRetired(id)) return 0
        val start = clauseStart[id]
        val len = clauseLength[id]
        if (len < 2) return 0
        val l1 = literalPool[start + 1]
        if (host.truth(l1) != false) return 0
        val l0 = literalPool[start]
        if (host.truth(l0) == null) return 0
        val level0 = host.levelOf(l0)
        val level1 = host.levelOf(l1)
        return if (level0 > level1) level0 else 0
    }

    // Amortized O(1) scan of unsatisfied permanent lemmas using a trail-synchronized cursor and per-clause witness.
    fun unassignedPermanentLiteral(host: ClauseWatchHost): Int {
        val meter = activeMeter()
        var scan = permanentCursor
        val count = permanentClauses.size
        while (scan < count) {
            val id = permanentClauses[scan]
            if (isRetired(id) || clauseLength[id] < 2) {
                if (scan == permanentCursor) permanentCursor++
                scan++
                continue
            }
            val witness = permanentWitness[scan]
            if (witness >= 0 && host.truth(witness) == true) {
                if (scan == permanentCursor) permanentCursor++
                scan++
                continue
            }
            val start = clauseStart[id]
            val end = start + clauseLength[id]
            val l0 = literalPool[start]
            if (host.truth(l0) == true) {
                permanentWitness[scan] = l0
                if (scan == permanentCursor) permanentCursor++
                scan++
                continue
            }
            val l1 = literalPool[start + 1]
            if (host.truth(l1) == true) {
                permanentWitness[scan] = l1
                if (scan == permanentCursor) permanentCursor++
                scan++
                continue
            }
            var satisfied = false
            var unassigned = -1
            for (pos in start until end) {
                meter?.charge(1L)
                val lit = literalPool[pos]
                when (host.truth(lit)) {
                    true -> {
                        permanentWitness[scan] = lit
                        satisfied = true
                        break
                    }
                    null -> if (unassigned < 0) unassigned = lit
                    false -> Unit
                }
            }
            if (satisfied) {
                if (scan == permanentCursor) permanentCursor++
                scan++
                continue
            }
            if (unassigned >= 0) return unassigned
            scan++
        }
        return -1
    }

    fun shouldReclaim(): Boolean = reclaimActive ||
        (!capActive && retiredSlots > size && retiredSlots >= LEARNED_COMPACTION_MIN_RETIRED)

    // Incremental 3-phase reclamation that progresses across bounded budgets regardless of total slot count:
    // Phase 1 sweeps retired entries from watch lists, unit clauses, and caller queues.
    // Phase 2 recycles clause ids retired prior to Phase 1 onto freeClauseIds.
    // Phase 3 slides live clause entries left-to-right in literalPool using each entry's 2-int header.
    fun advanceReclamation(budget: SharedReclamationBudget, sweepExternalQueues: () -> Unit) {
        if (reclaimPhase == RECLAIM_IDLE) {
            if (!shouldReclaim()) return
            budget.pay(8L, scratchBytes)
            reclaimPhase = RECLAIM_SWEEP_WATCHES
            reclaimIdBoundary = nextClauseId
            reclaimRetireCutoff = nextRetireSerial
            reclaimWatchIdx = 0
            reclaimSparseKeys = sparseWatches?.let { map ->
                IntArrayList(map.size).also { keys -> map.forEach { k, _ -> keys.add(k) } }.toIntArray()
            }
            reclaimSparseIdx = 0
            reclaimUnitsSwept = false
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

    private fun sweepWatchesStep(budget: SharedReclamationBudget, sweepExternalQueues: () -> Unit) {
        while (reclaimWatchIdx < denseWatches.size) {
            val list = denseWatches[reclaimWatchIdx]
            if (list != null && list.size > 0) {
                sweepWatchList(list, budget)
            } else if ((reclaimWatchIdx and 63) == 0) {
                budget.pay(1L, scratchBytes)
            }
            reclaimWatchIdx++
        }
        val sparseKeys = reclaimSparseKeys
        if (sparseKeys != null) {
            val sparse = sparseWatches
            while (reclaimSparseIdx < sparseKeys.size) {
                val key = sparseKeys[reclaimSparseIdx]
                val list = sparse?.get(key)
                if (list != null) {
                    if (list.size > 0) sweepWatchList(list, budget)
                    if (list.size == 0) sparse.remove(key)
                }
                reclaimSparseIdx++
            }
            reclaimSparseKeys = null
        }
        if (!reclaimUnitsSwept) {
            budget.pay(1L, scratchBytes)
            var write = 0
            for (i in 0 until unitClauses.size) {
                val id = unitClauses[i]
                if (!isRetired(id)) unitClauses[write++] = id
            }
            unitClauses.truncateTo(write)
            sweepExternalQueues()
            reclaimUnitsSwept = true
        }
        reclaimPhase = RECLAIM_COLLECT_IDS
        reclaimClauseCursor = 0
    }

    private fun sweepWatchList(list: LongArrayList, budget: SharedReclamationBudget) {
        budget.pay(1L, scratchBytes)
        var source = 0
        var target = 0
        try {
            while (source < list.size) {
                val entry = list[source++]
                if (isRetired(watchClauseId(entry))) {
                    budget.pay(1L, scratchBytes)
                    continue
                }
                list[target++] = entry
            }
            list.truncateTo(target)
        } catch (stopped: SharedReclamationBudget.Stopped) {
            while (source < list.size) list[target++] = list[source++]
            list.truncateTo(target)
            throw stopped
        }
    }

    private fun collectFreeIdsStep(budget: SharedReclamationBudget) {
        while (reclaimClauseCursor < reclaimIdBoundary) {
            val id = reclaimClauseCursor
            budget.pay(1L, scratchBytes)
            if (isRetired(id) && !isFreed(id) && clauseUsedEpoch[id] < reclaimRetireCutoff) {
                clauseFlags[id] = (clauseFlags[id].toInt() or FLAG_FREED).toByte()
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
            val len = literalPool[reclaimReadLit]
            val id = literalPool[reclaimReadLit + 1]
            val litStart = reclaimReadLit + LITERAL_HEADER_INTS
            val entryInts = len + LITERAL_HEADER_INTS
            budget.pay(1L, scratchBytes)
            if (!isRetired(id) && clauseStart[id] == litStart) {
                if (reclaimWriteLit != reclaimReadLit) {
                    literalPool.copyInto(literalPool, reclaimWriteLit, reclaimReadLit, reclaimReadLit + entryInts)
                    clauseStart[id] = reclaimWriteLit + LITERAL_HEADER_INTS
                }
                reclaimWriteLit += entryInts
            }
            reclaimReadLit += entryInts
        }
        literalSize = reclaimWriteLit
        reclaimPhase = RECLAIM_IDLE
    }

    private fun computeLbd(id: Int, host: ClauseWatchHost): Int {
        val start = clauseStart[id]
        val end = start + clauseLength[id]
        var stamp = ++lbdStamp
        if (stamp == 0) {
            lbdStamps.fill(0)
            stamp = ++lbdStamp
        }
        var distinct = 0
        for (pos in start until end) {
            val level = host.levelOf(literalPool[pos])
            if (level >= lbdStamps.size) {
                lbdStamps = lbdStamps.copyOf(maxOf(level + 1, lbdStamps.size * 2 + 16))
            }
            if (lbdStamps[level] != stamp) {
                lbdStamps[level] = stamp
                distinct++
            }
        }
        return distinct
    }

    private fun watchesOf(literal: Int): LongArrayList? {
        if (literal in denseWatches.indices) return denseWatches[literal]
        return if (literal >= MAX_DENSE_CLAUSE_LITERAL || literal < 0) sparseWatches?.get(literal) else null
    }

    private fun addWatch(literal: Int, blocker: Int, clauseId: Int, binary: Boolean, meter: WorkMeter?) {
        meter?.charge(2L)
        val list = if (literal in 0 until MAX_DENSE_CLAUSE_LITERAL) {
            if (literal >= denseWatches.size) {
                val nextSize = maxOf(literal + 1, denseWatches.size * 2, LEARNED_INITIAL_WATCH_TABLE_SIZE)
                    .coerceAtMost(MAX_DENSE_CLAUSE_LITERAL)
                denseWatches = denseWatches.copyOf(nextSize)
            }
            denseWatches[literal] ?: LongArrayList(INITIAL_WATCH_CAPACITY).also { denseWatches[literal] = it }
        } else {
            val sparse = sparseWatches ?: MutableIntObjectMap<LongArrayList>().also { sparseWatches = it }
            sparse.getOrPut(literal) { LongArrayList(INITIAL_WATCH_CAPACITY) }
        }
        list.add(packWatch(blocker, clauseId, binary))
    }

    private fun removeWatch(literal: Int, clauseId: Int) {
        val list = watchesOf(literal) ?: return
        var write = 0
        for (i in 0 until list.size) {
            val entry = list[i]
            if (watchClauseId(entry) != clauseId) list[write++] = entry
        }
        list.truncateTo(write)
        if (write == 0 && (literal < 0 || literal >= MAX_DENSE_CLAUSE_LITERAL)) {
            sparseWatches?.remove(literal)
        }
    }

    private fun linkSignature(id: Int, hash: Int) {
        if (sigCount * 4 >= sigHead.size * 3) rehashSignatures()
        val slot = hash and (sigHead.size - 1)
        sigNext[id] = sigHead[slot]
        sigHead[slot] = id
        sigCount++
    }

    private fun unlinkSignature(id: Int) {
        val slot = clauseHash[id] and (sigHead.size - 1)
        var prev = -1
        var cur = sigHead[slot]
        while (cur >= 0) {
            if (cur == id) {
                if (prev < 0) sigHead[slot] = sigNext[cur] else sigNext[prev] = sigNext[cur]
                sigNext[cur] = -1
                sigCount--
                return
            }
            prev = cur
            cur = sigNext[cur]
        }
    }

    private fun rehashSignatures() {
        val nextCap = sigHead.size * 2
        val nextHead = IntArray(nextCap) { -1 }
        val mask = nextCap - 1
        for (oldSlot in sigHead.indices) {
            var cur = sigHead[oldSlot]
            while (cur >= 0) {
                val next = sigNext[cur]
                val slot = clauseHash[cur] and mask
                sigNext[cur] = nextHead[slot]
                nextHead[slot] = cur
                cur = next
            }
        }
        sigHead = nextHead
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
        bucketPrev[id] = tail
        bucketNext[id] = -1
        if (tail >= 0) bucketNext[tail] = id else bucketHead[bucket] = id
        bucketTail[bucket] = id
        bucketOfClause[id] = bucket
    }

    private fun unlinkBucket(id: Int) {
        val bucket = bucketOfClause[id]
        if (bucket < 0) return
        val prev = bucketPrev[id]
        val next = bucketNext[id]
        if (capActive && capBucket == bucket && capCursor == id) {
            capCursor = prev
        }
        if (prev >= 0) bucketNext[prev] = next else bucketHead[bucket] = next
        if (next >= 0) bucketPrev[next] = prev else bucketTail[bucket] = prev
        bucketPrev[id] = -1
        bucketNext[id] = -1
        bucketOfClause[id] = -1
    }

    private fun moveBucket(id: Int, nextTier: Byte, lbd: Int) {
        val target = bucketIndex(nextTier, lbd)
        clauseTier[id] = nextTier
        if (bucketOfClause[id] == target) return
        unlinkBucket(id)
        linkBucket(id, target)
    }

    private fun orderWatches(start: Int, end: Int, host: ClauseWatchHost, meter: WorkMeter?) {
        val slots = minOf(2, end - start)
        for (slot in 0 until slots) {
            var best = start + slot
            var bestRank = watchRank(literalPool[best], host)
            for (candidate in start + slot + 1 until end) {
                meter?.charge(1L)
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
        true -> Int.MAX_VALUE
        null -> Int.MAX_VALUE - 1
        false -> host.levelOf(literal)
    }

    private fun sameLiterals(id: Int, right: IntArray, meter: WorkMeter?): Boolean {
        val start = clauseStart[id]
        val len = clauseLength[id]
        if (len != right.size) return false
        if (len == 1) return literalPool[start] == right[0]
        if (len == 2) {
            val a = literalPool[start]
            val b = literalPool[start + 1]
            return (a == right[0] && b == right[1]) || (a == right[1] && b == right[0])
        }
        // O(k) stamp check for the common distinct-literal case with dense literal ids.
        var maxLit = -1
        for (i in 0 until len) {
            val l = literalPool[start + i]
            if (l < 0 || l >= LEARNED_MAX_DENSE_EQ_LITERAL) return sameLiteralsSlow(start, len, right, meter)
            if (l > maxLit) maxLit = l
        }
        for (l in right) {
            if (l < 0 || l >= LEARNED_MAX_DENSE_EQ_LITERAL) return sameLiteralsSlow(start, len, right, meter)
            if (l > maxLit) maxLit = l
        }
        if (maxLit >= eqStamps.size) {
            eqStamps = IntArray(maxOf(maxLit + 1, eqStamps.size * 2 + 32).coerceAtMost(LEARNED_MAX_DENSE_EQ_LITERAL))
            eqStamp = 0
        }
        var stamp = ++eqStamp
        if (stamp == 0) {
            eqStamps.fill(0)
            stamp = ++eqStamp
        }
        var uniqueLeft = 0
        for (i in 0 until len) {
            val l = literalPool[start + i]
            if (eqStamps[l] == stamp) return sameLiteralsSlow(start, len, right, meter)
            eqStamps[l] = stamp
            uniqueLeft++
        }
        var matched = 0
        val secondStamp = ++eqStamp
        if (secondStamp == 0) return sameLiteralsSlow(start, len, right, meter)
        for (l in right) {
            meter?.charge(1L)
            if (eqStamps[l] != stamp) return false
            eqStamps[l] = secondStamp
            matched++
        }
        return matched == uniqueLeft
    }

    private fun sameLiteralsSlow(start: Int, len: Int, right: IntArray, meter: WorkMeter?): Boolean {
        for (i in 0 until len) {
            val literal = literalPool[start + i]
            var leftCount = 0
            var rightCount = 0
            for (j in 0 until len) {
                meter?.charge(1L)
                if (literalPool[start + j] == literal) leftCount++
            }
            for (value in right) {
                meter?.charge(1L)
                if (value == literal) rightCount++
            }
            if (leftCount != rightCount) return false
        }
        return true
    }

    private fun ensureClauseCapacity(required: Int) {
        if (required <= clauseStart.size) return
        val next = maxOf(required, clauseStart.size * 2)
        val old = clauseStart.size
        clauseStart = clauseStart.copyOf(next)
        clauseLength = clauseLength.copyOf(next)
        clauseLbd = clauseLbd.copyOf(next)
        clauseTier = clauseTier.copyOf(next)
        clauseFlags = clauseFlags.copyOf(next)
        clauseUsedEpoch = clauseUsedEpoch.copyOf(next)
        clauseSerial = clauseSerial.copyOf(next)
        clauseReasonCount = clauseReasonCount.copyOf(next)
        clauseHash = clauseHash.copyOf(next)
        sigNext = sigNext.copyOf(next).also { it.fill(-1, old, next) }
        bucketPrev = bucketPrev.copyOf(next).also { it.fill(-1, old, next) }
        bucketNext = bucketNext.copyOf(next).also { it.fill(-1, old, next) }
        bucketOfClause = bucketOfClause.copyOf(next).also { it.fill(-1, old, next) }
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

    private fun mix(value: Int): Int {
        var mixed = value xor (value ushr 16)
        mixed *= -2048144789
        mixed = mixed xor (mixed ushr 13)
        mixed *= -1028477387
        return mixed xor (mixed ushr 16)
    }

    private companion object {
        const val LITERAL_HEADER_INTS = 2

        const val TIER_CORE: Byte = 0
        const val TIER_MID_USED: Byte = 1
        const val TIER_MID_IDLE: Byte = 2
        const val TIER_LOCAL: Byte = 3

        const val BAND_MID_USED = 0
        const val BAND_MID_IDLE = 1
        const val BAND_LOCAL = 2
        const val NUM_BUCKETS = 3 * MAX_TRACKED_LBD

        const val FLAG_RETIRED = 1
        const val FLAG_PERMANENT = 2
        const val FLAG_ATTACHED = 4
        const val FLAG_PENDING_ATTACH = 8
        const val FLAG_PENDING_RECHECK = 16
        const val FLAG_ASSERTED = 32
        const val FLAG_CONSUMED = 64
        const val FLAG_FREED = 128

        const val RECLAIM_IDLE = 0
        const val RECLAIM_SWEEP_WATCHES = 1
        const val RECLAIM_COLLECT_IDS = 2
        const val RECLAIM_SLIDE_LITERALS = 3

        const val EXISTING_BIT = Int.MIN_VALUE
        const val BINARY_WATCH_BIT = Int.MIN_VALUE
        const val CLAUSE_ID_MASK = Int.MAX_VALUE

        fun packWatch(blocker: Int, clauseId: Int, binary: Boolean): Long {
            val low = if (binary) clauseId or BINARY_WATCH_BIT else clauseId
            return (blocker.toLong() shl 32) or (low.toLong() and 0xFFFF_FFFFL)
        }

        fun watchBlocker(entry: Long): Int = (entry ushr 32).toInt()
        fun watchClauseId(entry: Long): Int = entry.toInt() and CLAUSE_ID_MASK
        fun watchIsBinary(entry: Long): Boolean = entry.toInt() < 0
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
