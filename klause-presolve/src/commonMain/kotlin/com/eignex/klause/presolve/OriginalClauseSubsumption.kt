package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ScanMeter
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal object OriginalClauseSubsumption {
    private const val NO_FLIP = -1
    private const val NO_BUCKET: Byte = -1
    private const val MATCH_NONE = 0
    private const val MATCH_FORWARD = 1
    private const val MATCH_REVERSE = 2

    // Subsumption and self-subsuming resolution directly over PresolveMatrix's Clause slots and
    // shared MatrixOccurrenceIndex, tombstoning subsumed clauses and shortening self-subsumed clauses
    // in place (folding 1-lit clauses via matrix.pinBool and empty clauses via matrix.markInfeasible).
    // Buckets queued clauses by width so units and binaries simplify wider clauses first.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun simplifyOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        matrix.resultWithoutPass(cursor, control, empty = matrix.numBoolVars == 0, bools = true)?.let { return it }

        val queues = Array(CLAUSE_SUBSUMPTION_WIDTH_BUCKETS) { IntArrayDeque() }
        val queuedBucket = ByteArray(matrix.slotCount) { NO_BUCKET }
        val needsReverse = DynamicBits()
        val sigs = LongArray(matrix.slotCount)
        val sigClauses = arrayOfNulls<Clause>(matrix.slotCount)

        fun enqueue(slot: Int, width: Int, reverse: Boolean = false) {
            while (needsReverse.size <= slot) needsReverse.add(false)
            if (reverse) needsReverse.set(slot, true)
            val bucket = (width - 1).coerceIn(0, CLAUSE_SUBSUMPTION_WIDTH_BUCKETS - 1)
            val cur = queuedBucket[slot].toInt()
            if (cur != NO_BUCKET.toInt() && cur <= bucket) return
            queuedBucket[slot] = bucket.toByte()
            queues[bucket].addLast(slot)
        }

        fun nextBucket(): Int {
            for (b in 0 until CLAUSE_SUBSUMPTION_WIDTH_BUCKETS) {
                if (queues[b].isNotEmpty()) return b
            }
            return -1
        }

        fun ensureSignature(slot: Int, clause: Clause? = eligibleClauseOrNull(matrix, slot)): Long {
            if (clause == null) return 0L
            if (sigClauses[slot] === clause) return sigs[slot]
            val sig = signature(clause.literals)
            sigs[slot] = sig
            sigClauses[slot] = clause
            return sig
        }

        var changed = false
        val clauseSet = IntHashSet()
        val seen = IntHashSet()
        val peerBuf = IntArrayList()
        val matchOutcome = MatchOutcome()

        val completed = ScanMeter(control).use { scan ->
            if (!cursor.hasVisitedSlots) {
                for (slot in 0 until matrix.slotCount) {
                    if (!scan.visit(DEFAULT_PASS_WORK_WEIGHT)) return@use false
                    val clause = eligibleClauseOrNull(matrix, slot) ?: continue
                    if (ensureSignature(slot, clause) != 0L) enqueue(slot, clause.literals.size)
                }
            } else {
                val drainCursor = cursor.copy()
                val touched = matrix.drainChangedSlots(drainCursor, control) ?: return@use false
                if (!scan.check()) return@use false
                for (slot in touched) {
                    if (!scan.visit(DEFAULT_PASS_WORK_WEIGHT)) return@use false
                    val clause = eligibleClauseOrNull(matrix, slot) ?: continue
                    if (ensureSignature(slot, clause) != 0L) enqueue(slot, clause.literals.size, reverse = true)
                }
            }

            while (!scan.stopped) {
                val bucket = nextBucket()
                if (bucket < 0) break
                val slot = queues[bucket].removeFirst()
                if (queuedBucket[slot].toInt() != bucket) continue
                val checkReverse = slot < needsReverse.size && needsReverse[slot]
                queuedBucket[slot] = NO_BUCKET
                if (slot < needsReverse.size) needsReverse.set(slot, false)
                if (!scan.visit(DEFAULT_PASS_WORK_WEIGHT)) return@use false

                val clauseObj = eligibleClauseOrNull(matrix, slot) ?: continue
                val slotSig = ensureSignature(slot, clauseObj)
                if (slotSig == 0L) continue
                val clause = clauseObj.literals

                val occ = matrix.occurrences
                val startLitIdx: Int
                val endLitIdx: Int
                if (!checkReverse) {
                    if (clause.size == 1 && occ.boolDegree(Lit.variable(clause[0])) <= 1) continue
                    var bestIdx = 0
                    var bestDeg = Int.MAX_VALUE
                    for (i in clause.indices) {
                        if (!scan.visit(DEFAULT_PASS_WORK_WEIGHT)) return@use false
                        val deg = occ.boolDegree(Lit.variable(clause[i]))
                        if (deg < bestDeg) {
                            bestDeg = deg
                            bestIdx = i
                            if (deg <= 1) break
                        }
                    }
                    if (bestDeg <= 1) continue
                    startLitIdx = bestIdx
                    endLitIdx = bestIdx + 1
                } else {
                    startLitIdx = 0
                    endLitIdx = clause.size
                    seen.clear()
                }

                val useInlineShort = clause.size <= 3
                if (!useInlineShort) {
                    clauseSet.clear()
                    for (lit in clause) {
                        if (!scan.visit(DEFAULT_PASS_WORK_WEIGHT)) return@use false
                        clauseSet.add(lit)
                    }
                }

                var slotReplaced = false
                for (li in startLitIdx until endLitIdx) {
                    val v = Lit.variable(clause[li])
                    peerBuf.clear()
                    val list = occ.prepareBoolSlotList(v, matrix)
                    if (list != null) {
                        for (i in 0 until list.size) {
                            if (!scan.visit(DEFAULT_PASS_WORK_WEIGHT)) return@use false
                            val s = list[i]
                            if (matrix.isLive(s)) peerBuf.add(s)
                        }
                    }
                    for (pi in 0 until peerBuf.size) {
                        if (!scan.visit(DEFAULT_PASS_WORK_WEIGHT)) return@use false
                        val other = peerBuf[pi]
                        if (other == slot || (checkReverse && !seen.add(other))) continue
                        val peerSig = ensureSignature(other)
                        val forwardSigOk = peerSig != 0L && (slotSig and peerSig.inv()) == 0L
                        val reverseSigOk = peerSig != 0L && checkReverse && (peerSig and slotSig.inv()) == 0L
                        val peerObj = if (forwardSigOk || reverseSigOk) matrix.factorOrNull(other) as? Clause else null
                        val peer = peerObj?.literals ?: continue
                        val mayForward = forwardSigOk && clause.size <= peer.size
                        val mayReverse = reverseSigOk && peer.size <= clause.size
                        if (!mayForward && !mayReverse) continue

                        val outcome = if (useInlineShort) {
                            matchShort(clause, peer, mayForward, mayReverse, scan, matchOutcome)
                        } else {
                            matchBoth(clause.size, peer, mayForward, mayReverse, scan, matchOutcome) { it in clauseSet }
                        }
                        if (scan.stopped) return@use false
                        when (outcome.kind) {
                            MATCH_FORWARD -> {
                                if (!applyReplacement(
                                        matrix, other, peer, outcome.flippedLit,
                                        sigs, sigClauses, queuedBucket, ::enqueue,
                                    )
                                ) {
                                    matrix.syncCursor(cursor)
                                    return MatrixPassResult.REFUTED
                                }
                                changed = true
                            }
                            MATCH_REVERSE -> {
                                if (!applyReplacement(
                                        matrix, slot, clause, outcome.flippedLit,
                                        sigs, sigClauses, queuedBucket, ::enqueue,
                                    )
                                ) {
                                    matrix.syncCursor(cursor)
                                    return MatrixPassResult.REFUTED
                                }
                                changed = true
                                slotReplaced = true
                                break
                            }
                        }
                    }
                    if (slotReplaced) break
                }
            }
            scan.check()
        }

        val interrupted = !completed || control()
        if (!interrupted) matrix.syncCursor(cursor)
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    private fun eligibleClauseOrNull(matrix: PresolveMatrix, slot: Int): Clause? {
        if (!matrix.isLive(slot)) return null
        val clause = matrix.factorOrNull(slot) as? Clause ?: return null
        val lits = clause.literals
        if (lits.isEmpty() || clause.tautological || !clause.allLiteralsBool(matrix.numBoolVars)) return null
        return clause
    }

    @Suppress("LongParameterList")
    private inline fun applyReplacement(
        matrix: PresolveMatrix,
        slot: Int,
        target: IntArray,
        flipped: Int,
        sigs: LongArray,
        sigClauses: Array<Clause?>,
        queuedBucket: ByteArray,
        enqueue: (Int, Int, Boolean) -> Unit,
    ): Boolean {
        if (flipped == NO_FLIP) {
            matrix.tombstone(slot, ExecutionControl.Never)
            sigClauses[slot] = null
            queuedBucket[slot] = NO_BUCKET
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
        sigs[slot] = signature(shortened)
        sigClauses[slot] = nextClause
        enqueue(slot, shortened.size, false)
        return true
    }

    private class MatchOutcome(var kind: Int = MATCH_NONE, var flippedLit: Int = NO_FLIP) {
        fun set(kind: Int, flippedLit: Int = NO_FLIP): MatchOutcome {
            this.kind = kind
            this.flippedLit = flippedLit
            return this
        }
    }

    @Suppress("LongParameterList")
    private fun matchShort(
        clause: IntArray,
        peer: IntArray,
        mayForward: Boolean,
        mayReverse: Boolean,
        scan: ScanMeter,
        out: MatchOutcome,
    ): MatchOutcome {
        val c0 = clause[0]
        val c1 = if (clause.size > 1) clause[1] else c0
        val c2 = if (clause.size > 2) clause[2] else c0
        return matchBoth(clause.size, peer, mayForward, mayReverse, scan, out) {
            it == c0 || it == c1 || it == c2
        }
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
        scan: ScanMeter,
        out: MatchOutcome,
        inClause: (Int) -> Boolean,
    ): MatchOutcome {
        var exact = 0
        var flippedInPeer = NO_FLIP
        var missed = 0
        val peerSize = peer.size
        for (i in 0 until peerSize) {
            if (!scan.visit(DEFAULT_PASS_WORK_WEIGHT)) return out.set(MATCH_NONE)
            val lit = peer[i]
            if (inClause(lit)) {
                exact++
            } else if (inClause(Lit.negate(lit))) {
                if (flippedInPeer != NO_FLIP) return out.set(MATCH_NONE)
                flippedInPeer = lit
            } else {
                missed++
            }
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

    private fun signature(literals: IntArray): Long {
        var signature = 0L
        for (literal in literals) signature = signature or (1L shl (Lit.variable(literal) * 0x9E3779B1.toInt() ushr 26))
        return signature
    }
}
