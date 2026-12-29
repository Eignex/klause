package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

// Resumable queue and scan cursor retained across interrupted clause-subsumption rounds on one PresolveMatrix.
internal class ClauseSubsumptionState {
    var initialScanNextSlot: Int = 0
    var initialScanDone: Boolean = false
    val queue = IntArrayList()
    val inQueue = DynamicBits()
    val needsReverse = DynamicBits()
    var nextQueueIdx: Int = 0
    var activeSlot: Int = -1
    var activeClauseRef: Clause? = null
    var activeLitIdx: Int = 0
    var activePeerIdx: Int = 0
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

    val hasPending: Boolean
        get() = !initialScanDone ||
            (pendingTouched != null && pendingTouchedIdx < pendingTouched!!.size) ||
            nextQueueIdx < queue.size

    fun enqueue(slot: Int, reverse: Boolean = false) {
        while (inQueue.size <= slot) inQueue.add(false)
        while (needsReverse.size <= slot) needsReverse.add(false)
        if (reverse) needsReverse.set(slot, true)
        if (inQueue[slot]) return
        inQueue.set(slot, true)
        queue.add(slot)
    }

    fun clearActive() {
        activeSlot = -1
        activeClauseRef = null
        activeLitIdx = 0
        activePeerIdx = 0
    }

    fun pauseAt(slot: Int, clause: Clause, litIdx: Int, peerIdx: Int) {
        activeSlot = slot
        activeClauseRef = clause
        activeLitIdx = litIdx
        activePeerIdx = peerIdx
    }

    fun skip(slot: Int) {
        if (slot < inQueue.size) inQueue.set(slot, false)
        advance()
    }

    fun advance() {
        clearActive()
        nextQueueIdx++
    }

    fun compactQueue() {
        if (nextQueueIdx <= 0) return
        val remaining = queue.size - nextQueueIdx
        for (i in 0 until remaining) {
            queue[i] = queue[i + nextQueueIdx]
        }
        queue.truncateTo(remaining)
        nextQueueIdx = 0
    }
}

internal object OriginalClauseSubsumption {
    private const val NO_FLIP = -1

    // Subsumption and self-subsuming resolution directly over PresolveMatrix's Clause slots and
    // shared MatrixOccurrenceIndex, tombstoning subsumed clauses and shortening self-subsumed clauses
    // in place (folding 1-lit clauses via matrix.pinBool and empty clauses via matrix.markInfeasible).
    // Funded purely from PresolveBudget via `control`; interrupted calls keep their resumable queue so
    // subsequent rounds continue past already-visited clauses instead of restarting from index 0.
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
        val nb = matrix.numBoolVars
        if (state.sigs.size < matrix.slotCount) {
            state.ensureSigCapacity(maxOf(16, matrix.slotCount) - 1)
        }

        fun eligibleClauseOrNull(slot: Int): Clause? {
            if (!matrix.isLive(slot)) return null
            val clause = matrix.factorOrNull(slot) as? Clause ?: return null
            val lits = clause.literals
            if (lits.isEmpty() || clause.tautological || !clause.allLiteralsBool(nb)) return null
            return clause
        }

        fun ensureSignature(slot: Int): Long {
            val clause = eligibleClauseOrNull(slot) ?: return 0L
            state.ensureSigCapacity(slot)
            if (state.sigClauses[slot] === clause) return state.sigs[slot]
            val sig = signature(clause.literals)
            state.sigs[slot] = sig
            state.sigClauses[slot] = clause
            return sig
        }

        fun enqueueTouched(): Boolean {
            val touched = state.pendingTouched ?: return true
            while (state.pendingTouchedIdx < touched.size) {
                if (!work.visit()) {
                    state.interrupted = true
                    return false
                }
                val slot = touched[state.pendingTouchedIdx++]
                if (ensureSignature(slot) != 0L) state.enqueue(slot, reverse = true)
            }
            state.pendingTouched = null
            state.pendingTouchedIdx = 0
            return true
        }

        if (!state.initialScanDone && (!cursor.hasVisitedSlots || state.interrupted)) {
            if (state.initialScanNextSlot == 0 && !control.fitsPresolveEntry(1L)) {
                state.interrupted = true
                return MatrixPassResult.INTERRUPTED
            }
            val totalSlots = matrix.slotCount
            while (state.initialScanNextSlot < totalSlots) {
                if (!work.visit()) {
                    state.interrupted = true
                    return MatrixPassResult.INTERRUPTED
                }
                val slot = state.initialScanNextSlot++
                if (ensureSignature(slot) != 0L) state.enqueue(slot)
            }
            state.initialScanDone = true
            matrix.syncCursor(cursor)
        } else {
            state.initialScanDone = true
            if (!enqueueTouched()) return MatrixPassResult.INTERRUPTED
            if (matrix.changeLog.hasPendingSlots(cursor) || matrix.changeLog.hasPendingBoolCols(cursor)) {
                val savedCursor = cursor.copy()
                val touched = matrix.drainChangedSlots(cursor, control)
                if (touched == null || control()) {
                    cursor.restoreFrom(savedCursor)
                    state.interrupted = true
                    return MatrixPassResult.INTERRUPTED
                }
                state.pendingTouched = touched
                state.pendingTouchedIdx = 0
                if (!enqueueTouched()) return MatrixPassResult.INTERRUPTED
                matrix.syncCursor(cursor)
            }
        }

        var changed = false
        val clauseSet = IntHashSet()
        val seen = IntHashSet()
        val peerBuf = IntArrayList()
        val matchOutcome = MatchOutcome()
        while (state.nextQueueIdx < state.queue.size && !work.isStopped) {
            if (!work.visit()) break
            val slot = state.queue[state.nextQueueIdx]
            val clauseObj = eligibleClauseOrNull(slot)
            val slotSig = ensureSignature(slot)
            if (clauseObj == null || slotSig == 0L) {
                state.skip(slot)
                continue
            }
            val clause = clauseObj.literals
            val resumingThisSlot = state.activeSlot == slot && state.activeClauseRef === clauseObj
            val checkReverse = slot < state.needsReverse.size && state.needsReverse[slot]
            val startLitIdx: Int
            val endLitIdx: Int
            if (checkReverse) {
                startLitIdx = if (resumingThisSlot) state.activeLitIdx else 0
                endLitIdx = clause.size
            } else {
                // Every initial and shortened clause runs forward from its single rarest variable; a
                // clause that could subsume or self-subsume this one runs forward from its own rarest
                // variable, so scanning high-degree literals is unnecessary.
                val rarestIdx = if (resumingThisSlot) {
                    state.activeLitIdx
                } else {
                    rarestLiteralIndex(clause, matrix)
                }
                if (!resumingThisSlot && matrix.occurrences.boolDegree(Lit.variable(clause[rarestIdx])) <= 1) {
                    state.skip(slot)
                    continue
                }
                startLitIdx = rarestIdx
                endLitIdx = rarestIdx + 1
            }
            val startPeerIdx = if (resumingThisSlot) state.activePeerIdx else 0

            val useInlineShort = clause.size <= 3
            if (!useInlineShort) {
                clauseSet.clear()
                for (lit in clause) clauseSet.add(lit)
            }
            if (checkReverse) seen.clear()
            var slotShortenedOrDropped = false
            var pausedMidSlot = false
            scan@ for (li in startLitIdx until endLitIdx) {
                val literal = clause[li]
                val v = Lit.variable(literal)
                matrix.occurrences.collectLiveBoolSlotsInto(v, matrix, ExecutionControl.Never, peerBuf)
                val peerStart = if (li == startLitIdx) startPeerIdx else 0
                for (pi in peerStart until peerBuf.size) {
                    if (!work.visit()) {
                        state.pauseAt(slot, clauseObj, li, pi)
                        pausedMidSlot = true
                        break@scan
                    }
                    val other = peerBuf[pi]
                    if (other == slot || (checkReverse && !seen.add(other))) continue
                    val peerSig = ensureSignature(other)
                    if (peerSig == 0L) continue
                    val forwardSigOk = (slotSig and peerSig.inv()) == 0L
                    val reverseSigOk = checkReverse && (peerSig and slotSig.inv()) == 0L
                    if (!forwardSigOk && !reverseSigOk) continue
                    val peerObj = matrix.factorOrNull(other) as? Clause ?: continue
                    val peer = peerObj.literals

                    val mayForward = forwardSigOk && clause.size <= peer.size
                    val mayReverse = reverseSigOk && peer.size <= clause.size
                    if (!mayForward && !mayReverse) continue

                    val outcome = if (useInlineShort) {
                        matchShort(clause, peer, mayForward, mayReverse, work, matchOutcome)
                    } else {
                        matchBoth(clause.size, peer, mayForward, mayReverse, work, matchOutcome) { it in clauseSet }
                    }
                    if (work.isStopped) {
                        state.pauseAt(slot, clauseObj, li, pi)
                        pausedMidSlot = true
                        break@scan
                    }
                    when (outcome.kind) {
                        MATCH_FORWARD -> {
                            val ok = applyMatrixReplacement(matrix, other, peer, outcome.flippedLit, state)
                            if (!ok) {
                                state.clearActive()
                                matrix.syncCursor(cursor)
                                return MatrixPassResult.REFUTED
                            }
                            changed = true
                        }
                        MATCH_REVERSE -> {
                            val ok = applyMatrixReplacement(matrix, slot, clause, outcome.flippedLit, state)
                            if (!ok) {
                                state.clearActive()
                                matrix.syncCursor(cursor)
                                return MatrixPassResult.REFUTED
                            }
                            changed = true
                            slotShortenedOrDropped = true
                            break@scan
                        }
                    }
                }
            }
            if (pausedMidSlot) break
            if (!slotShortenedOrDropped && slot < state.inQueue.size) {
                state.inQueue.set(slot, false)
            }
            if (slot < state.needsReverse.size) {
                state.needsReverse.set(slot, false)
            }
            state.advance()
        }

        state.compactQueue()
        val interrupted = !work.active() || state.hasPending
        state.interrupted = interrupted
        if (!interrupted) {
            matrix.syncCursor(cursor)
        }
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    private fun applyMatrixReplacement(
        matrix: PresolveMatrix,
        slot: Int,
        target: IntArray,
        flipped: Int,
        state: ClauseSubsumptionState,
    ): Boolean {
        if (flipped == NO_FLIP) {
            matrix.tombstone(slot, ExecutionControl.Never)
            if (slot < state.sigClauses.size) state.sigClauses[slot] = null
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
        if (slot < state.inQueue.size) state.inQueue.set(slot, false)
        state.enqueue(slot)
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
    private fun matchShort(
        clause: IntArray,
        peer: IntArray,
        mayForward: Boolean,
        mayReverse: Boolean,
        work: Work,
        out: MatchOutcome,
    ): MatchOutcome {
        val c0 = clause[0]
        val c1 = if (clause.size > 1) clause[1] else c0
        val c2 = if (clause.size > 2) clause[2] else c0
        return matchBoth(clause.size, peer, mayForward, mayReverse, work, out) { it == c0 || it == c1 || it == c2 }
    }

    // Tests both forward (clause -> peer) and reverse (peer -> clause) subsumption / self-subsuming
    // resolution in one O(|peer|) pass using `inClause`. Relies on both clauses having distinct
    // non-complementary literals (guaranteed by `Clause` for non-tautological clauses).
    @Suppress("LongParameterList", "ReturnCount")
    private inline fun matchBoth(
        clauseSize: Int,
        peer: IntArray,
        mayForward: Boolean,
        mayReverse: Boolean,
        work: Work,
        out: MatchOutcome,
        inClause: (Int) -> Boolean,
    ): MatchOutcome {
        var exact = 0
        var flippedInPeer = NO_FLIP
        var missed = 0
        val peerSize = peer.size
        for (i in 0 until peerSize) {
            if (!work.visit()) return out.set(MATCH_NONE)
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

    private fun rarestLiteralIndex(clause: IntArray, matrix: PresolveMatrix): Int {
        val occ = matrix.occurrences
        var bestIdx = 0
        var bestDeg = occ.boolDegree(Lit.variable(clause[0]))
        for (i in 1 until clause.size) {
            val deg = occ.boolDegree(Lit.variable(clause[i]))
            if (deg < bestDeg) {
                bestDeg = deg
                bestIdx = i
                if (bestDeg <= 1) break
            }
        }
        return bestIdx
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
