package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList

internal class ClauseSubsumptionResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

internal object OriginalClauseSubsumption {
    private const val MAX_WIDTH = 8
    private const val MAX_FACTORS = 200_000
    private const val MAX_BOOL_VARS = 200_000
    private const val MAX_WORK = 1_000_000L
    private const val NO_FLIP = -1

    internal class Limits(val candidates: Long = 100_000L, val literals: Long = 1_000_000L)

    fun eligible(numBoolVars: Int, factorCount: Int): Boolean = numBoolVars in 1..MAX_BOOL_VARS &&
        factorCount <= MAX_FACTORS

    // Subsumption and self-subsuming resolution directly over PresolveMatrix's Clause slots and
    // shared MatrixOccurrenceIndex, tombstoning subsumed clauses and shortening self-subsumed clauses
    // in place (folding 1-lit clauses via matrix.pinBool and empty clauses via matrix.markInfeasible).
    fun simplifyOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
        limits: Limits = Limits(),
    ): ClauseSubsumptionResult {
        if (matrix.infeasible) {
            return ClauseSubsumptionResult(changed = false, infeasible = true, interrupted = false)
        }
        if (!eligible(matrix.numBoolVars, matrix.liveSlotCount)) {
            matrix.syncCursor(cursor)
            return ClauseSubsumptionResult(changed = false, infeasible = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingBoolCols(cursor)
        ) {
            return ClauseSubsumptionResult(changed = false, infeasible = false, interrupted = false)
        }
        if (control()) {
            return ClauseSubsumptionResult(changed = false, infeasible = false, interrupted = true)
        }

        val savedCursor = cursor.copy()
        val work = Work(control, limits)
        val nb = matrix.numBoolVars
        val slotCap = maxOf(16, matrix.slotCount)
        var sigs = LongArray(slotCap) // 64-bit Bloom signature for eligible short clauses
        var checked = ByteArray(slotCap) // 0 = unchecked, 1 = eligible, 2 = ineligible

        fun ensureSlotCapacity(slot: Int) {
            if (slot >= sigs.size) {
                val next = maxOf(slot + 1, sigs.size * 2)
                sigs = sigs.copyOf(next)
                checked = checked.copyOf(next)
            }
        }

        fun shortClauseOrNull(slot: Int): IntArray? {
            if (!matrix.isLive(slot)) return null
            val clause = matrix.factorOrNull(slot) as? Clause ?: return null
            val lits = clause.literals
            if (lits.isEmpty() || lits.size > MAX_WIDTH || clause.tautological) return null
            for (lit in lits) {
                if (Lit.variable(lit) >= nb) return null
            }
            return lits
        }

        fun ensureSignature(slot: Int): Long {
            ensureSlotCapacity(slot)
            val state = checked[slot]
            if (state == 1.toByte()) return sigs[slot]
            if (state == 2.toByte()) return 0L
            val lits = shortClauseOrNull(slot)
            if (lits == null) {
                checked[slot] = 2
                return 0L
            }
            val s = signature(lits)
            sigs[slot] = s
            checked[slot] = 1
            return s
        }

        val queue = IntArrayList()
        if (!cursor.hasVisitedSlots) {
            for (slot in 0 until matrix.slotCount) {
                if (!work.visit()) {
                    cursor.restoreFrom(savedCursor)
                    return ClauseSubsumptionResult(changed = false, infeasible = false, interrupted = true)
                }
                if (ensureSignature(slot) != 0L) queue.add(slot)
            }
        } else {
            val dirtySlots = matrix.drainChangedSlots(cursor, control)
            for (slot in dirtySlots) {
                if (!work.visit()) {
                    cursor.restoreFrom(savedCursor)
                    return ClauseSubsumptionResult(changed = false, infeasible = false, interrupted = true)
                }
                if (ensureSignature(slot) != 0L) queue.add(slot)
            }
        }

        var changed = false
        var qIdx = 0
        while (qIdx < queue.size && work.active()) {
            if (!work.visit()) break
            val slot = queue[qIdx++]
            val clause = shortClauseOrNull(slot) ?: continue
            val slotSig = ensureSignature(slot)
            if (slotSig == 0L) continue
            val seen = IntHashSet()
            scan@ for (literal in clause) {
                val v = Lit.variable(literal)
                val peers = matrix.liveBoolSlots(v, control)
                for (i in peers.indices) {
                    if (!work.candidate()) {
                        cursor.restoreFrom(savedCursor)
                        return ClauseSubsumptionResult(changed = changed, infeasible = false, interrupted = true)
                    }
                    val other = peers[i]
                    if (other == slot || !seen.add(other)) continue
                    val peerSig = ensureSignature(other)
                    if (peerSig == 0L) continue
                    val peer = shortClauseOrNull(other) ?: continue

                    val forward = match(clause, peer, slotSig, peerSig, work)
                    if (forward != null && work.active()) {
                        if (peer.size == 1 && forward != NO_FLIP) {
                            matrix.markInfeasible()
                            matrix.syncCursor(cursor)
                            return ClauseSubsumptionResult(changed = true, infeasible = true, interrupted = false)
                        }
                        if (!applyMatrixReplacement(matrix, other, peer, forward, queue, sigs, checked, control)) {
                            matrix.syncCursor(cursor)
                            return ClauseSubsumptionResult(changed = true, infeasible = true, interrupted = false)
                        }
                        changed = true
                        continue
                    }

                    val reverse = match(peer, clause, peerSig, slotSig, work)
                    if (reverse != null && work.active()) {
                        if (clause.size == 1 && reverse != NO_FLIP) {
                            matrix.markInfeasible()
                            matrix.syncCursor(cursor)
                            return ClauseSubsumptionResult(changed = true, infeasible = true, interrupted = false)
                        }
                        if (!applyMatrixReplacement(matrix, slot, clause, reverse, queue, sigs, checked, control)) {
                            matrix.syncCursor(cursor)
                            return ClauseSubsumptionResult(changed = true, infeasible = true, interrupted = false)
                        }
                        changed = true
                        break@scan
                    }
                }
            }
        }

        val interrupted = !work.active()
        if (interrupted) {
            cursor.restoreFrom(savedCursor)
        } else {
            matrix.syncCursor(cursor)
        }
        return ClauseSubsumptionResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    private fun applyMatrixReplacement(
        matrix: PresolveMatrix,
        slot: Int,
        target: IntArray,
        flipped: Int,
        queue: IntArrayList,
        sigs: LongArray,
        checked: ByteArray,
        control: ExecutionControl,
    ): Boolean {
        if (flipped == NO_FLIP) {
            matrix.tombstone(slot, control)
            if (slot < checked.size) checked[slot] = 2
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
            matrix.pinBool(Lit.variable(unitLit), Lit.isPositive(unitLit), control)
            if (matrix.infeasible) return false
        }
        val nextClause = Clause(shortened)
        matrix.replaceFactor(slot, nextClause, control)
        if (slot < sigs.size) {
            sigs[slot] = signature(shortened)
            checked[slot] = 1
        }
        queue.add(slot)
        return true
    }

    private class Work(private val cancellation: ExecutionControl, private val limits: Limits) {
        private val meter = cancellation.accounting
        private var visits = 0L
        private var candidates = 0L
        private var literals = 0L
        private var stopped = false

        fun visit(): Boolean {
            if (stopped) return false
            if (visits >= MAX_WORK || ((meter != null || visits and 63L == 0L) && cancellation())) {
                stop()
                return false
            }
            visits++
            meter?.charge(1L)
            return true
        }

        fun candidate(): Boolean {
            if (candidates >= limits.candidates) {
                stop()
                return false
            }
            if (!visit()) return false
            candidates++
            return true
        }

        fun literal(): Boolean {
            if (literals >= limits.literals) {
                stop()
                return false
            }
            if (!visit()) return false
            literals++
            return true
        }

        fun active(): Boolean = !stopped && !cancellation()

        private fun stop() {
            stopped = true
            cancellation.presolveBudget()?.activeInvocation?.interrupted = true
        }
    }

    fun simplify(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        limits: Limits = Limits(),
    ): SourceDelta {
        if (cancellation() || !eligible(problem.numBoolVars, problem.factors.size)) {
            return SourceDelta()
        }
        val work = Work(cancellation, limits)
        val db = SatClauseDb.buildShortClauses(problem, MAX_WIDTH, work::visit) ?: return SourceDelta()
        val queue = IntArrayList()
        val signatures = LongArrayList()
        for (slot in 0 until db.slotCount) {
            if (!work.visit()) return SourceDelta()
            queue.add(slot)
            signatures.add(signature(db.clause(slot)!!))
        }
        var cursor = 0
        while (cursor < queue.size && work.active()) {
            if (!work.visit()) break
            val slot = queue[cursor++]
            val clause = db.clause(slot) ?: continue
            val seen = IntHashSet()
            scan@ for (literal in clause) {
                for (polarity in 0..1) {
                    val occurrences = db.occ(literal xor polarity)
                    // Appended replacements have their own queue entry.
                    val size = occurrences.size
                    for (i in 0 until size) {
                        if (!work.candidate()) return db.toSourceDelta(SourceRebuilds.NONE)
                        val other = occurrences[i]
                        if (other == slot || !seen.add(other)) continue
                        val peer = db.clause(other) ?: continue
                        val forward = match(clause, peer, signatures[slot], signatures[other], work)
                        if (forward != null && work.active()) {
                            if (peer.size == 1 && forward != NO_FLIP) return SourceDelta(infeasible = true)
                            replace(other, peer, forward, db, queue, signatures)
                            continue
                        }
                        val reverse = match(peer, clause, signatures[other], signatures[slot], work)
                        if (reverse != null && work.active()) {
                            if (clause.size == 1 && reverse != NO_FLIP) return SourceDelta(infeasible = true)
                            replace(slot, clause, reverse, db, queue, signatures)
                            break@scan
                        }
                    }
                }
            }
        }
        return db.toSourceDelta(SourceRebuilds.NONE)
    }

    private fun match(premise: IntArray, target: IntArray, premiseSig: Long, targetSig: Long, work: Work): Int? {
        if (premise.size > target.size || premiseSig and targetSig.inv() != 0L) return null
        var flipped = NO_FLIP
        for (literal in premise) {
            var found = false
            for (candidate in target) {
                if (!work.literal()) return null
                if (candidate == literal) {
                    found = true
                    break
                }
                if (candidate == Lit.negate(literal) && flipped == NO_FLIP) {
                    found = true
                    flipped = candidate
                    break
                }
            }
            if (!found) return null
        }
        return flipped
    }

    private fun replace(
        slot: Int,
        target: IntArray,
        flipped: Int,
        db: SatClauseDb,
        queue: IntArrayList,
        signatures: LongArrayList,
    ) {
        // Every edit is equivalent against the live database. Publishing its replacement before
        // retiring the target keeps earlier premises implied, even when they are rewritten later.
        if (flipped != NO_FLIP) {
            val shortened = IntArray(target.size - 1)
            var next = 0
            for (literal in target) if (literal != flipped) shortened[next++] = literal
            queue.add(db.add(shortened))
            signatures.add(signature(shortened))
        }
        db.remove(slot)
    }

    private fun signature(literals: IntArray): Long {
        var signature = 0L
        for (literal in literals) signature = signature or (1L shl (Lit.variable(literal) * 0x9E3779B1.toInt() ushr 26))
        return signature
    }
}
