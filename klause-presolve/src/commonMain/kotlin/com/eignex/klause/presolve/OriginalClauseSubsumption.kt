package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Resumable width-bucketed queue and scan cursor retained across interrupted clause-subsumption rounds
// on one PresolveMatrix. Processing shorter clauses first ensures unit and binary clauses simplify
// wider clauses before budget stops, rather than depending on raw slot order.
internal class ClauseSubsumptionState {
    var initialScanNextSlot: Int = 0
    var initialScanDone: Boolean = false
    val queues = Array(CLAUSE_SUBSUMPTION_WIDTH_BUCKETS) { IntArrayDeque() }
    var queuedBucket: ByteArray = ByteArray(0)
    val needsReverse = DynamicBits()

    var activeSlot: Int = -1
    var activeClauseRef: Clause? = null
    var activeCheckReverse: Boolean = false
    var activeLitIdx: Int = 0
    var activePeerIdx: Int = 0

    // Resumable per-active-slot prep state.
    val clauseSet = IntHashSet()
    var clauseSetIdx: Int = 0
    var clauseSetDone: Boolean = false
    var rarestScanIdx: Int = 0
    var rarestBestIdx: Int = 0
    var rarestBestDeg: Int = Int.MAX_VALUE
    var rarestDone: Boolean = false

    val seen = IntHashSet()

    // Cached peer posting snapshot for (activeSlot, activeClauseRef, activePeerLitIdx) so resumed grants
    // avoid rebuilding the occurrence buffer outside the work meter.
    val peerBuf = IntArrayList()
    var activePeerLitIdx: Int = -1
    var peerCollectIdx: Int = 0
    var peerCollectListSize: Int = 0
    var peerCollectDone: Boolean = false
    val peerCollectCursor = MatrixChangeCursor()

    // Intra-clause comparison cursor for (activeSlot, activeClauseRef) against (activePeerSlot, activePeerClauseRef).
    var activePeerSlot: Int = -1
    var activePeerClauseRef: Clause? = null
    var matchPeerLitIdx: Int = 0
    var matchExact: Int = 0
    var matchFlippedInPeer: Int = NO_FLIP
    var matchMissed: Int = 0
    var matchMayForward: Boolean = false
    var matchMayReverse: Boolean = false

    var pendingTouched: IntArray? = null
    var pendingTouchedIdx: Int = 0
    var interrupted: Boolean = false

    // Cached 64-bit Bloom signatures keyed by immutable Clause identity so resumed invocations
    // avoid recomputing signatures while automatically invalidating any edited or tombstoned slot.
    var sigs: LongArray = LongArray(0)
    var sigClauses: Array<Clause?> = emptyArray()

    fun ensureSigCapacity(slot: Int) {
        if (slot < sigs.size) return
        val next = maxOf(16, slot + 1, sigs.size * 2)
        sigs = sigs.copyOf(next)
        sigClauses = sigClauses.copyOf(next)
    }

    private fun ensureQueuedCapacity(slot: Int) {
        if (slot < queuedBucket.size) return
        val oldSize = queuedBucket.size
        val next = maxOf(16, slot + 1, oldSize * 2)
        queuedBucket = queuedBucket.copyOf(next)
        queuedBucket.fill(NO_BUCKET, oldSize, next)
    }

    val hasPending: Boolean
        get() = !initialScanDone ||
            (pendingTouched != null && pendingTouchedIdx < pendingTouched!!.size) ||
            nextBucket() >= 0

    fun nextBucket(): Int {
        for (b in 0 until CLAUSE_SUBSUMPTION_WIDTH_BUCKETS) {
            if (queues[b].isNotEmpty()) return b
        }
        return -1
    }

    fun isCurrentEntry(slot: Int, bucket: Int): Boolean =
        slot < queuedBucket.size && queuedBucket[slot].toInt() == bucket

    fun clearQueued(slot: Int) {
        if (slot < queuedBucket.size) queuedBucket[slot] = NO_BUCKET
    }

    fun enqueue(slot: Int, width: Int, reverse: Boolean = false) {
        ensureQueuedCapacity(slot)
        while (needsReverse.size <= slot) needsReverse.add(false)
        if (reverse) needsReverse.set(slot, true)
        val bucket = (width - 1).coerceIn(0, CLAUSE_SUBSUMPTION_WIDTH_BUCKETS - 1)
        val cur = queuedBucket[slot].toInt()
        if (cur != NO_BUCKET.toInt() && cur <= bucket) return
        queuedBucket[slot] = bucket.toByte()
        queues[bucket].addLast(slot)
    }

    fun beginActive(slot: Int, clause: Clause, checkReverse: Boolean) {
        clearActive()
        activeSlot = slot
        activeClauseRef = clause
        activeCheckReverse = checkReverse
        clauseSetDone = clause.literals.size <= 3
        rarestDone = checkReverse || clause.literals.size <= 1
    }

    fun clearPeers() {
        peerBuf.clear()
        activePeerLitIdx = -1
        peerCollectIdx = 0
        peerCollectListSize = 0
        peerCollectDone = false
        peerCollectCursor.reset()
    }

    fun startMatch(peerSlot: Int, peerClause: Clause, mayForward: Boolean, mayReverse: Boolean) {
        activePeerSlot = peerSlot
        activePeerClauseRef = peerClause
        matchPeerLitIdx = 0
        matchExact = 0
        matchFlippedInPeer = NO_FLIP
        matchMissed = 0
        matchMayForward = mayForward
        matchMayReverse = mayReverse
    }

    fun saveMatchProgress(peerLitIdx: Int, exact: Int, flippedInPeer: Int, missed: Int) {
        matchPeerLitIdx = peerLitIdx
        matchExact = exact
        matchFlippedInPeer = flippedInPeer
        matchMissed = missed
    }

    fun clearMatch() {
        activePeerSlot = -1
        activePeerClauseRef = null
        matchPeerLitIdx = 0
        matchExact = 0
        matchFlippedInPeer = NO_FLIP
        matchMissed = 0
        matchMayForward = false
        matchMayReverse = false
    }

    fun clearActive() {
        activeSlot = -1
        activeClauseRef = null
        activeCheckReverse = false
        activeLitIdx = 0
        activePeerIdx = 0
        clauseSet.clear()
        clauseSetIdx = 0
        clauseSetDone = false
        rarestScanIdx = 0
        rarestBestIdx = 0
        rarestBestDeg = Int.MAX_VALUE
        rarestDone = false
        seen.clear()
        clearPeers()
        clearMatch()
    }

    fun skip(bucket: Int, slot: Int) {
        if (isCurrentEntry(slot, bucket)) {
            queuedBucket[slot] = NO_BUCKET
            if (slot < needsReverse.size) needsReverse.set(slot, false)
        }
        advance(bucket)
    }

    fun advance(bucket: Int) {
        clearActive()
        if (queues[bucket].isNotEmpty()) queues[bucket].removeFirst()
    }

    companion object {
        internal const val NO_FLIP = -1
        private const val NO_BUCKET: Byte = -1
    }
}

internal object OriginalClauseSubsumption {
    private const val NO_FLIP = ClauseSubsumptionState.NO_FLIP
    private const val SCAN_DONE = 0
    private const val SCAN_PAUSED = 1
    private const val SCAN_SLOT_REPLACED = 2
    private const val SCAN_REFUTED = 3

    // Subsumption and self-subsuming resolution directly over PresolveMatrix's Clause slots and
    // shared MatrixOccurrenceIndex, tombstoning subsumed clauses and shortening self-subsumed clauses
    // in place (folding 1-lit clauses via matrix.pinBool and empty clauses via matrix.markInfeasible).
    // Funded purely from PresolveBudget via `control`; interrupted calls keep their resumable queue,
    // peer buffer and literal cursor so subsequent rounds continue without replaying prior work.
    fun simplifyOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
        state: ClauseSubsumptionState = ClauseSubsumptionState(),
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (matrix.numBoolVars == 0) {
            state.initialScanDone = true
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }
        if (!state.interrupted && matrix.idleSince(cursor, empty = false, bools = true)) {
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED

        val work = Work(control)
        if (state.sigs.size < matrix.slotCount) {
            state.ensureSigCapacity(maxOf(16, matrix.slotCount) - 1)
        }
        if (!seedQueue(matrix, cursor, control, work, state)) {
            state.interrupted = true
            return MatrixPassResult.INTERRUPTED
        }

        var changed = false
        val matchOutcome = MatchOutcome()
        while (!work.isStopped) {
            val bucket = state.nextBucket()
            if (bucket < 0) break
            val slot = state.queues[bucket][0]
            if (!state.isCurrentEntry(slot, bucket)) {
                if (!work.visit()) break
                state.advance(bucket)
                continue
            }
            val clauseObj = eligibleClauseOrNull(matrix, slot)
            val slotSig = if (clauseObj != null) ensureSignature(state, slot, clauseObj) else 0L
            val checkReverse = slot < state.needsReverse.size && state.needsReverse[slot]
            val resumingThisSlot = state.activeSlot == slot &&
                state.activeClauseRef === clauseObj &&
                state.activeCheckReverse == checkReverse
            if (!resumingThisSlot) {
                if (!work.visit()) break
                if (clauseObj == null || slotSig == 0L) {
                    state.skip(bucket, slot)
                    continue
                }
                state.beginActive(slot, clauseObj, checkReverse)
                if (!checkReverse && clauseObj.literals.size == 1 &&
                    matrix.occurrences.boolDegree(Lit.variable(clauseObj.literals[0])) <= 1
                ) {
                    state.skip(bucket, slot)
                    continue
                }
            }
            val clause = checkNotNull(clauseObj).literals
            val prep = prepareActiveSlot(matrix, state, bucket, slot, clause, work)
            if (prep == SCAN_PAUSED) break
            if (prep == SCAN_SLOT_REPLACED) continue

            val scan = scanActiveSlot(matrix, state, slot, clause, slotSig, checkReverse, work, matchOutcome) {
                changed = true
            }
            when (scan) {
                SCAN_REFUTED -> {
                    state.clearActive()
                    matrix.syncCursor(cursor)
                    return MatrixPassResult.REFUTED
                }
                SCAN_PAUSED -> break
                SCAN_SLOT_REPLACED -> {
                    if (slot < state.needsReverse.size) state.needsReverse.set(slot, false)
                    state.advance(bucket)
                }
                else -> {
                    state.skip(bucket, slot)
                }
            }
        }

        val interrupted = !work.active() || state.hasPending
        state.interrupted = interrupted
        if (!interrupted) {
            matrix.syncCursor(cursor)
        }
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    private fun seedQueue(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl,
        work: Work,
        state: ClauseSubsumptionState,
    ): Boolean {
        if (!state.initialScanDone && (!cursor.hasVisitedSlots || state.interrupted)) {
            if (state.initialScanNextSlot == 0 && !control.fitsPresolveEntry(1L)) return false
            val totalSlots = matrix.slotCount
            while (state.initialScanNextSlot < totalSlots) {
                if (!work.visit()) return false
                val slot = state.initialScanNextSlot++
                val clause = eligibleClauseOrNull(matrix, slot)
                if (clause != null) {
                    ensureSignature(state, slot, clause)
                    state.enqueue(slot, clause.literals.size)
                }
            }
            state.initialScanDone = true
            matrix.syncCursor(cursor)
            return true
        }
        state.initialScanDone = true
        if (!enqueueTouched(matrix, state, work)) return false
        if (matrix.changeLog.hasPendingSlots(cursor) || matrix.changeLog.hasPendingBoolCols(cursor)) {
            val savedCursor = cursor.copy()
            val touched = matrix.drainChangedSlots(cursor, control)
            if (touched == null || control()) {
                cursor.restoreFrom(savedCursor)
                return false
            }
            state.pendingTouched = touched
            state.pendingTouchedIdx = 0
            if (!enqueueTouched(matrix, state, work)) return false
            matrix.syncCursor(cursor)
        }
        return true
    }

    private fun enqueueTouched(matrix: PresolveMatrix, state: ClauseSubsumptionState, work: Work): Boolean {
        val touched = state.pendingTouched ?: return true
        while (state.pendingTouchedIdx < touched.size) {
            if (!work.visit()) return false
            val slot = touched[state.pendingTouchedIdx++]
            val clause = eligibleClauseOrNull(matrix, slot)
            if (clause != null) {
                ensureSignature(state, slot, clause)
                state.enqueue(slot, clause.literals.size, reverse = true)
            }
        }
        state.pendingTouched = null
        state.pendingTouchedIdx = 0
        return true
    }

    // Finishes rarest-literal selection (forward-only) and literal-set population (width > 3) for the active slot.
    // Returns SCAN_SLOT_REPLACED when the clause is skipped because its rarest variable is isolated.
    private fun prepareActiveSlot(
        matrix: PresolveMatrix,
        state: ClauseSubsumptionState,
        bucket: Int,
        slot: Int,
        clause: IntArray,
        work: Work,
    ): Int {
        if (!state.rarestDone) {
            val occ = matrix.occurrences
            while (state.rarestScanIdx < clause.size) {
                if (!work.visit()) return SCAN_PAUSED
                val i = state.rarestScanIdx++
                val deg = occ.boolDegree(Lit.variable(clause[i]))
                if (deg < state.rarestBestDeg) {
                    state.rarestBestDeg = deg
                    state.rarestBestIdx = i
                    if (deg <= 1) {
                        state.rarestScanIdx = clause.size
                        break
                    }
                }
            }
            state.rarestDone = true
            state.activeLitIdx = state.rarestBestIdx
            // Always re-check live degree before skipping in case external edits happened mid-scan.
            if (occ.boolDegree(Lit.variable(clause[state.rarestBestIdx])) <= 1) {
                state.skip(bucket, slot)
                return SCAN_SLOT_REPLACED
            }
        }
        if (!state.clauseSetDone) {
            while (state.clauseSetIdx < clause.size) {
                if (!work.visit()) return SCAN_PAUSED
                state.clauseSet.add(clause[state.clauseSetIdx++])
            }
            state.clauseSetDone = true
        }
        return SCAN_DONE
    }

    @Suppress("LongParameterList", "ReturnCount", "CyclomaticComplexMethod")
    private inline fun scanActiveSlot(
        matrix: PresolveMatrix,
        state: ClauseSubsumptionState,
        slot: Int,
        clause: IntArray,
        slotSig: Long,
        checkReverse: Boolean,
        work: Work,
        matchOutcome: MatchOutcome,
        onChanged: () -> Unit,
    ): Int {
        val useInlineShort = clause.size <= 3
        val endLitIdx = if (checkReverse) clause.size else state.rarestBestIdx + 1
        while (state.activeLitIdx < endLitIdx) {
            val li = state.activeLitIdx
            val v = Lit.variable(clause[li])
            if (!ensurePeersCollected(matrix, state, li, v, work)) return SCAN_PAUSED
            while (state.activePeerIdx < state.peerBuf.size) {
                val pi = state.activePeerIdx
                val other = state.peerBuf[pi]
                val resumingThisPeer = state.activePeerSlot == other
                if (!resumingThisPeer) {
                    if (!work.visit()) return SCAN_PAUSED
                    if (other == slot || (checkReverse && !state.seen.add(other))) {
                        state.activePeerIdx = pi + 1
                        continue
                    }
                }
                val peerSig = ensureSignature(matrix, state, other)
                val forwardSigOk = peerSig != 0L && (slotSig and peerSig.inv()) == 0L
                val reverseSigOk = peerSig != 0L && checkReverse && (peerSig and slotSig.inv()) == 0L
                val peerObj = if (forwardSigOk || reverseSigOk) matrix.factorOrNull(other) as? Clause else null
                val peer = peerObj?.literals
                val mayForward = peer != null && forwardSigOk && clause.size <= peer.size
                val mayReverse = peer != null && reverseSigOk && peer.size <= clause.size
                if (peerObj == null || peer == null || (!mayForward && !mayReverse)) {
                    state.clearMatch()
                    state.activePeerIdx = pi + 1
                    continue
                }
                if (state.activePeerSlot != other ||
                    state.activePeerClauseRef !== peerObj ||
                    state.matchMayForward != mayForward ||
                    state.matchMayReverse != mayReverse
                ) {
                    state.startMatch(other, peerObj, mayForward, mayReverse)
                }
                val outcome = if (useInlineShort) {
                    matchShort(clause, peer, mayForward, mayReverse, state, work, matchOutcome)
                } else {
                    matchBoth(clause.size, peer, mayForward, mayReverse, state, work, matchOutcome) {
                        it in state.clauseSet
                    }
                }
                if (work.isStopped) return SCAN_PAUSED
                state.clearMatch()
                when (outcome.kind) {
                    MATCH_FORWARD -> {
                        if (!applyMatrixReplacement(matrix, other, peer, outcome.flippedLit, state, isHead = false)) {
                            return SCAN_REFUTED
                        }
                        onChanged()
                    }
                    MATCH_REVERSE -> {
                        if (!applyMatrixReplacement(matrix, slot, clause, outcome.flippedLit, state, isHead = true)) {
                            return SCAN_REFUTED
                        }
                        onChanged()
                        return SCAN_SLOT_REPLACED
                    }
                }
                state.activePeerIdx = pi + 1
            }
            state.activeLitIdx = li + 1
            state.activePeerIdx = 0
            state.clearPeers()
        }
        return SCAN_DONE
    }

    private fun ensurePeersCollected(
        matrix: PresolveMatrix,
        state: ClauseSubsumptionState,
        li: Int,
        v: Int,
        work: Work,
    ): Boolean {
        if (state.activePeerLitIdx != li) {
            state.clearPeers()
            state.clearMatch()
            state.activePeerLitIdx = li
            state.activePeerIdx = 0
        }
        if (state.peerCollectDone) return true
        val raw = matrix.occurrences.rawBoolSlotList(v)
        val canResume = state.peerCollectIdx > 0 &&
            matrix.changeLog.unchangedSince(state.peerCollectCursor) &&
            raw != null &&
            raw.size == state.peerCollectListSize
        val list = if (canResume) {
            raw
        } else {
            state.peerBuf.clear()
            state.peerCollectIdx = 0
            val prepared = matrix.occurrences.prepareBoolSlotList(v, matrix)
            state.peerCollectListSize = prepared?.size ?: 0
            matrix.syncCursor(state.peerCollectCursor)
            prepared
        }
        if (list != null) {
            while (state.peerCollectIdx < list.size) {
                if (!work.visit()) return false
                val s = list[state.peerCollectIdx++]
                if (matrix.isLive(s)) state.peerBuf.add(s)
            }
        }
        state.peerCollectDone = true
        return true
    }

    private fun eligibleClauseOrNull(matrix: PresolveMatrix, slot: Int): Clause? {
        if (!matrix.isLive(slot)) return null
        val clause = matrix.factorOrNull(slot) as? Clause ?: return null
        val lits = clause.literals
        if (lits.isEmpty() || clause.tautological || !clause.allLiteralsBool(matrix.numBoolVars)) return null
        return clause
    }

    private fun ensureSignature(matrix: PresolveMatrix, state: ClauseSubsumptionState, slot: Int): Long {
        val clause = eligibleClauseOrNull(matrix, slot) ?: return 0L
        return ensureSignature(state, slot, clause)
    }

    private fun ensureSignature(state: ClauseSubsumptionState, slot: Int, clause: Clause): Long {
        state.ensureSigCapacity(slot)
        if (state.sigClauses[slot] === clause) return state.sigs[slot]
        val sig = signature(clause.literals)
        state.sigs[slot] = sig
        state.sigClauses[slot] = clause
        return sig
    }

    private fun applyMatrixReplacement(
        matrix: PresolveMatrix,
        slot: Int,
        target: IntArray,
        flipped: Int,
        state: ClauseSubsumptionState,
        isHead: Boolean,
    ): Boolean {
        if (flipped == NO_FLIP) {
            matrix.tombstone(slot, ExecutionControl.Never)
            if (slot < state.sigClauses.size) state.sigClauses[slot] = null
            state.clearQueued(slot)
            return true
        }
        val shortened = IntArray(target.size - 1)
        var next = 0
        for (lit in target) if (lit != flipped) shortened[next++] = lit
        if (shortened.isEmpty()) {
            matrix.markInfeasible()
            return false
        }
        if (shortened.size == 1) {
            val unitLit = shortened[0]
            matrix.pinBool(Lit.variable(unitLit), Lit.isPositive(unitLit), ExecutionControl.Never)
            if (matrix.infeasible) return false
        }
        val nextClause = Clause(shortened)
        matrix.replaceFactor(slot, nextClause, ExecutionControl.Never)
        state.ensureSigCapacity(slot)
        state.sigs[slot] = signature(shortened)
        state.sigClauses[slot] = nextClause
        // The active head slot is about to be popped by `advance`, so re-enqueue it at the tail of its new bucket.
        if (isHead) state.clearQueued(slot)
        state.enqueue(slot, shortened.size)
        return true
    }

    private const val MATCH_NONE = 0
    private const val MATCH_FORWARD = 1
    private const val MATCH_REVERSE = 2

    private class MatchOutcome(var kind: Int = MATCH_NONE, var flippedLit: Int = NO_FLIP) {
        fun set(kind: Int, flippedLit: Int = NO_FLIP): MatchOutcome {
            this.kind = kind
            this.flippedLit = flippedLit
            return this
        }
    }

    // A clause of at most three literals, probed without filling a set.
    @Suppress("LongParameterList")
    private fun matchShort(
        clause: IntArray,
        peer: IntArray,
        mayForward: Boolean,
        mayReverse: Boolean,
        state: ClauseSubsumptionState,
        work: Work,
        out: MatchOutcome,
    ): MatchOutcome {
        val c0 = clause[0]
        val c1 = if (clause.size > 1) clause[1] else c0
        val c2 = if (clause.size > 2) clause[2] else c0
        return matchBoth(clause.size, peer, mayForward, mayReverse, state, work, out) {
            it == c0 || it == c1 || it == c2
        }
    }

    // Tests both forward (clause -> peer) and reverse (peer -> clause) subsumption / self-subsuming
    // resolution in one O(|peer|) pass using `inClause`, resuming from `state` across short grants.
    // Relies on both clauses having distinct non-complementary literals (guaranteed by `Clause` for
    // non-tautological clauses).
    @Suppress("LongParameterList", "ReturnCount")
    private inline fun matchBoth(
        clauseSize: Int,
        peer: IntArray,
        mayForward: Boolean,
        mayReverse: Boolean,
        state: ClauseSubsumptionState,
        work: Work,
        out: MatchOutcome,
        inClause: (Int) -> Boolean,
    ): MatchOutcome {
        var exact = state.matchExact
        var flippedInPeer = state.matchFlippedInPeer
        var missed = state.matchMissed
        val peerSize = peer.size
        var i = state.matchPeerLitIdx
        while (i < peerSize) {
            if (!work.visit()) {
                state.saveMatchProgress(i, exact, flippedInPeer, missed)
                return out.set(MATCH_NONE)
            }
            val lit = peer[i]
            if (inClause(lit)) {
                exact++
            } else if (inClause(Lit.negate(lit))) {
                if (flippedInPeer != NO_FLIP) return out.set(MATCH_NONE)
                flippedInPeer = lit
            } else {
                missed++
            }
            // Every peer literal the clause lacks leaves one fewer to cover it.
            val forwardAlive = mayForward && peerSize - missed >= clauseSize
            val reverseAlive = mayReverse && missed == 0
            if (!forwardAlive && !reverseAlive) return out.set(MATCH_NONE)
            i++
        }
        val oneFlipped = flippedInPeer != NO_FLIP
        return when {
            mayForward && exact == clauseSize -> out.set(MATCH_FORWARD)
            mayForward && oneFlipped && exact == clauseSize - 1 -> out.set(MATCH_FORWARD, flippedInPeer)
            mayReverse && missed == 0 && exact == peerSize -> out.set(MATCH_REVERSE)
            mayReverse && missed == 0 && oneFlipped -> out.set(MATCH_REVERSE, Lit.negate(flippedInPeer))
            else -> out.set(MATCH_NONE)
        }
    }

    private class Work(private val cancellation: ExecutionControl) {
        private val meter = cancellation.accounting
        private val admission = cancellation.admission
        private val budget = cancellation.presolveBudget()
        private var visits = 0L
        private var stopped = false

        fun visit(): Boolean {
            if (stopped) return false
            if (meter != null) {
                val available = admission?.quotaAvailable ?: budget?.remaining()
                if (available != null && DEFAULT_PASS_WORK_WEIGHT > available) {
                    stop()
                    return false
                }
                if ((visits and 63L) == 0L && cancellation()) {
                    stop()
                    return false
                }
                visits++
                meter.charge(DEFAULT_PASS_WORK_WEIGHT)
                return true
            }
            if ((visits and 63L) == 0L && cancellation()) {
                stop()
                return false
            }
            visits++
            return true
        }

        val isStopped: Boolean get() = stopped

        fun active(): Boolean = !stopped && !cancellation()

        private fun stop() {
            stopped = true
            budget?.activeInvocation?.interrupted = true
        }
    }

    private fun signature(literals: IntArray): Long {
        var signature = 0L
        for (literal in literals) signature = signature or (1L shl (Lit.variable(literal) * 0x9E3779B1.toInt() ushr 26))
        return signature
    }
}
