package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal class BceResult(
    val changed: Boolean,
    val interrupted: Boolean,
)

// Blocked-clause elimination over the pure-SAT part of the model. A clause `C` is blocked on its literal `ℓ`
// when every resolvent of `C` on `var(ℓ)` is a tautology. A blocked clause is satisfiability-redundant;
// if a reduced solution falsifies `C`, setting `ℓ` true repairs it without breaking any clause containing
// `¬ℓ`. The blocking variable must be [SatClauseDb.eligible] (objective-free, only in clean all-Boolean
// clauses), so the repair affects nothing else. Satisfiability-preserving, not solution-set preserving.
// M. Järvisalo, A. Biere, M. Heule, "Blocked clause elimination", TACAS 2010,
// https://doi.org/10.1007/978-3-642-12002-2_10.
internal object BlockedClauseElimination {

    private const val ATTEMPT_VISIT_CAP = 65_536

    // Bounds the blocked check so a high-degree literal cannot make it quadratic.
    private const val OCCURRENCE_CAP = 4_096

    // Blocked-clause elimination directly on PresolveMatrix + MatrixOccurrenceIndex + MatrixChangeCursor.
    // Tombstones blocked Clause slots over pure-SAT Boolean variables and pushes RebuildStep.RepairClause
    // in reverse elimination order.
    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
    ): BceResult {
        if (matrix.infeasible) return BceResult(changed = false, interrupted = false)
        val nb = matrix.numBoolVars
        if (nb == 0) {
            matrix.syncCursor(cursor)
            return BceResult(changed = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingBoolCols(cursor)
        ) {
            return BceResult(changed = false, interrupted = false)
        }
        if (control()) return BceResult(changed = false, interrupted = true)

        val savedCursor = cursor.copy()
        val occ = matrix.occurrences
        val eligible = BooleanArray(nb) { v -> v !in objectiveBoolVars && occ.boolDegree(v) > 0 }
        val clauseSlots = IntArrayList()
        var changed = false

        val slotCount = matrix.slotCount
        for (slot in 0 until slotCount) {
            control.charge(BCE_WORK_WEIGHT)
            if ((slot and 0xFF) == 0 && control()) {
                cursor.restoreFrom(savedCursor)
                return BceResult(changed = changed, interrupted = true)
            }
            if (!matrix.isLive(slot)) continue
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                if (row.activator != LinearRow.ALWAYS && row.activator < nb) eligible[row.activator] = false
                if (row.hasBools) {
                    for (k in 0 until row.size) {
                        val ref = row.refs[k]
                        if (Term.isBool(ref)) {
                            val v = Lit.variable(Term.lit(ref))
                            if (v < nb) eligible[v] = false
                        }
                    }
                }
                continue
            }
            val f = matrix.factorOrNull(slot) ?: continue
            val clause = f as? Clause
            var clean = clause != null
            if (clause != null) {
                for (lit in clause.literals) {
                    if (Lit.variable(lit) >= nb) {
                        clean = false
                        break
                    }
                }
            }
            if (!clean) {
                for (v in f.boolVars) if (v in 0 until nb) eligible[v] = false
                continue
            }
            checkNotNull(clause)
            if (clause.tautological) {
                matrix.tombstone(slot, control)
                changed = true
                continue
            }
            clauseSlots.add(slot)
        }
        if (control()) {
            cursor.restoreFrom(savedCursor)
            return BceResult(changed = changed, interrupted = true)
        }

        // Guard against variables pinned in matrix.columns without a covering unit Clause slot.
        for (v in 0 until nb) {
            if (!eligible[v]) continue
            val pin = matrix.columns.boolValueOrNull(v) ?: continue
            val expectedLit = Lit.make(v, pin)
            var hasUnit = false
            occ.forEachBoolSlot(v, matrix, control) { s ->
                val c = matrix.factorOrNull(s) as? Clause
                if (c != null && c.literals.size == 1 && c.literals[0] == expectedLit) {
                    hasUnit = true
                    false
                } else {
                    true
                }
            }
            if (!hasUnit) eligible[v] = false
        }

        val removed = ArrayList<Blocked>()
        var interrupted = false
        for (k in 0 until clauseSlots.size) {
            if (control()) {
                interrupted = true
                break
            }
            val slot = clauseSlots[k]
            val clause = matrix.factorOrNull(slot) as? Clause ?: continue
            val blocking =
                blockingLiteralOnMatrix(matrix, slot, clause.literals, eligible, AttemptWork(control), control)
                    ?: continue
            matrix.tombstone(slot, control)
            removed.add(Blocked(clause.literals, blocking))
            changed = true
        }
        if (removed.isNotEmpty()) {
            matrix.pushRebuild(removed.asRebuilds())
        }
        if (interrupted || control()) {
            cursor.restoreFrom(savedCursor)
            return BceResult(changed = changed, interrupted = true)
        }
        matrix.syncCursor(cursor)
        return BceResult(changed = changed, interrupted = false)
    }

    private fun blockingLiteralOnMatrix(
        matrix: PresolveMatrix,
        selfSlot: Int,
        c: IntArray,
        eligible: BooleanArray,
        work: AttemptWork,
        control: ExecutionControl,
    ): Int? {
        if (!work.visit()) return null
        for (l in c) {
            if (!work.visit()) return null
            if (!eligible[Lit.variable(l)]) continue
            if (blockedOnMatrix(matrix, selfSlot, c, l, work, control)) return l
            if (work.stopped) return null
        }
        return null
    }

    private fun blockedOnMatrix(
        matrix: PresolveMatrix,
        selfSlot: Int,
        c: IntArray,
        l: Int,
        work: AttemptWork,
        control: ExecutionControl,
    ): Boolean {
        val v = Lit.variable(l)
        val negL = Lit.negate(l)
        val slots = matrix.liveBoolSlots(v, control)
        val opposite = ArrayList<IntArray>()
        for (slot in slots) {
            if (slot == selfSlot) continue
            val d = matrix.factorOrNull(slot) as? Clause ?: return false
            val lits = d.literals
            var hasNeg = false
            for (dl in lits) {
                if (dl == negL) {
                    hasNeg = true
                    break
                }
            }
            if (hasNeg) {
                opposite.add(lits)
                if (opposite.size > OCCURRENCE_CAP) return false
            }
        }
        if (opposite.isEmpty()) return true
        val cLits = IntHashSet()
        for (k in c) {
            if (!work.visit()) return false
            if (Lit.variable(k) != v) cLits.add(k)
        }
        for (i in opposite.indices) {
            if (!work.visit()) return false
            if (!clashesElsewhere(cLits, opposite[i], v, work)) return false
        }
        return true
    }

    fun eliminate(
        problem: Problem,
        objectiveBoolVars: Set<Int> = emptySet(),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): PassDelta = run(problem, objectiveBoolVars, cancellation) { db, rebuild ->
        db.toDelta(rebuild)
    } ?: PassDelta()

    // The blocked check reads only the clause database, so it holds before a finite projection exists.
    fun eliminateSource(
        problem: Problem,
        objectiveBoolVars: Set<Int> = emptySet(),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): SourceDelta = run(problem, objectiveBoolVars, cancellation) { db, rebuild ->
        db.toSourceDelta(rebuild)
    } ?: SourceDelta()

    private fun <T> run(
        problem: Problem,
        objectiveBoolVars: Set<Int>,
        cancellation: ExecutionControl,
        delta: (SatClauseDb, SourceRebuilds) -> T,
    ): T? {
        if (problem.numBoolVars == 0) return null
        val db = SatClauseDb.build(problem, objectiveBoolVars, cancellation) ?: return null

        val removed = ArrayList<Blocked>()
        // BCE is confluent (removing a blocked clause keeps the rest blocked), so one retiring sweep is sound.
        for (s in 0 until db.slotCount) {
            if (cancellation()) break
            val c = db.clause(s) ?: continue
            val blocking = blockingLiteral(db, c, AttemptWork(cancellation)) ?: continue
            db.remove(s)
            removed.add(Blocked(c, blocking))
        }

        return delta(db, removed.asRebuilds())
    }

    private fun blockingLiteral(db: SatClauseDb, c: IntArray, work: AttemptWork): Int? {
        if (!work.visit()) return null
        for (l in c) {
            if (!work.visit()) return null
            if (!db.eligible[Lit.variable(l)]) continue
            if (blockedOn(db, c, l, work)) return l
            if (work.stopped) return null
        }
        return null
    }

    private fun blockedOn(db: SatClauseDb, c: IntArray, l: Int, work: AttemptWork): Boolean {
        val opposite = db.occ(Lit.negate(l))
        if (opposite.size > OCCURRENCE_CAP) return false
        if (opposite.size == 0) return true
        val v = Lit.variable(l)
        val cLits = IntHashSet()
        for (k in c) {
            if (!work.visit()) return false
            if (Lit.variable(k) != v) cLits.add(k)
        }
        for (i in 0 until opposite.size) {
            if (!work.visit()) return false
            val d = db.clause(opposite[i]) ?: continue
            if (!clashesElsewhere(cLits, d, v, work)) return false
        }
        return true
    }

    private fun clashesElsewhere(cLits: IntHashSet, d: IntArray, v: Int, work: AttemptWork): Boolean {
        for (dl in d) {
            if (!work.visit()) return false
            if (Lit.variable(dl) == v) continue
            if (Lit.negate(dl) in cLits) return true
        }
        return false
    }

    private class AttemptWork(private val cancellation: ExecutionControl) {
        private var visits = 0
        var stopped = false
            private set

        fun visit(): Boolean {
            if (stopped) return false
            if (visits >= ATTEMPT_VISIT_CAP) {
                stopped = true
                cancellation.presolveBudget()?.activeInvocation?.interrupted = true
                return false
            }
            visits++
            cancellation.charge(BCE_WORK_WEIGHT)
            stopped = cancellation()
            return !stopped
        }
    }

    private class Blocked(val clause: IntArray, val blockingLit: Int)

    // Latest first: each repair forces the blocking literal of a clause the assignment leaves unsatisfied.
    private fun List<Blocked>.asRebuilds(): SourceRebuilds =
        SourceRebuilds(asReversed().map { RebuildStep.RepairClause(it.clause, it.blockingLit) })
}

// Work units per clause, candidate, occurrence or literal visited, relative to one simplex operation.
private const val BCE_WORK_WEIGHT = 10L
