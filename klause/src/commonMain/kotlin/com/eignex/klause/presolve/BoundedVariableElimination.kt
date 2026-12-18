package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

internal class BveResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

// Bounded variable elimination over the pure-SAT part of the model. A Boolean `v` is eliminated by
// replacing every clause on `v` with the non-tautological resolvents of its two polarities, only when
// neither the clause count nor the literal volume grows; a monotone `v`'s clauses simply drop. Only
// objective-free variables occurring solely in clean all-Boolean clauses qualify. The eliminated `v` is
// left unconstrained, so this is not solution-set preserving; [asRebuilds] recovers its value.
// N. Eén, A. Biere, "Effective preprocessing in SAT through variable and clause elimination", SAT 2005,
// https://doi.org/10.1007/11499107_5.
internal object BoundedVariableElimination {

    // Per-variable bound so a high-degree variable cannot blow up pairwise resolution.
    private const val RESOLVENT_PRODUCT_CAP = 4_096

    private const val RESOLVENT_WIDTH_CAP = 64
    private const val PIVOT_WORK_CAP = 65_536
    private const val CANCEL_POLL_MASK = 0xFF

    // Bounded variable elimination directly on PresolveMatrix + MatrixOccurrenceIndex + MatrixChangeCursor.
    // Verifies each candidate Boolean variable appears only in live clean Clause slots (and is not pinned
    // without a covering unit clause), tombstones resolved clauses, adds resolvents (folding 1-lit via
    // matrix.pinBool and 0-lit via matrix.markInfeasible), and pushes RebuildStep.SatisfyClauses in
    // reverse elimination order.
    fun eliminateOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
    ): BveResult {
        if (matrix.infeasible) return BveResult(changed = false, infeasible = true, interrupted = false)
        val nb = matrix.numBoolVars
        if (nb == 0) {
            matrix.syncCursor(cursor)
            return BveResult(changed = false, infeasible = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingBoolCols(cursor)
        ) {
            return BveResult(changed = false, infeasible = false, interrupted = false)
        }
        if (control()) return BveResult(changed = false, infeasible = false, interrupted = true)

        val savedCursor = cursor.copy()
        val occ = matrix.occurrences
        val eligible = BooleanArray(nb) { v -> v !in objectiveBoolVars && occ.boolDegree(v) > 0 }
        var changed = false

        // Mark any Boolean variable referenced by a live MatrixRow, non-Clause Factor, or non-clean Clause
        // ineligible, and tombstone tautological clean Clauses.
        val slotCount = matrix.slotCount
        for (slot in 0 until slotCount) {
            control.charge(BVE_WORK_WEIGHT)
            if ((slot and CANCEL_POLL_MASK) == 0 && control()) {
                cursor.restoreFrom(savedCursor)
                return BveResult(changed = changed, infeasible = false, interrupted = true)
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
            }
        }
        if (control()) {
            cursor.restoreFrom(savedCursor)
            return BveResult(changed = changed, infeasible = false, interrupted = true)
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

        val order = candidateOrderOnMatrix(matrix, eligible, control)
        if (order == null) {
            cursor.restoreFrom(savedCursor)
            return BveResult(changed = changed, infeasible = false, interrupted = true)
        }

        val eliminations = ArrayList<VarElim>()
        var interrupted = false
        for (v in order) {
            if (control()) {
                interrupted = true
                break
            }
            val outcome = eliminateVarOnMatrix(v, matrix, eliminations, control)
            if (outcome == -1) {
                matrix.markInfeasible()
                if (eliminations.isNotEmpty()) matrix.pushRebuild(eliminations.asRebuilds())
                matrix.syncCursor(cursor)
                return BveResult(changed = true, infeasible = true, interrupted = false)
            }
            if (outcome == 1) changed = true
        }
        if (eliminations.isNotEmpty()) {
            matrix.pushRebuild(eliminations.asRebuilds())
        }
        if (interrupted || control()) {
            cursor.restoreFrom(savedCursor)
            return BveResult(changed = changed, infeasible = matrix.infeasible, interrupted = true)
        }
        matrix.syncCursor(cursor)
        return BveResult(changed = changed, infeasible = matrix.infeasible, interrupted = false)
    }

    private fun candidateOrderOnMatrix(
        matrix: PresolveMatrix,
        eligible: BooleanArray,
        control: ExecutionControl,
    ): IntArray? {
        val nb = matrix.numBoolVars
        val occ = matrix.occurrences
        val candidates = IntArrayList()
        val degrees = LongArray(nb)
        for (v in 0 until nb) {
            control.charge(BVE_WORK_WEIGHT)
            if (control()) return null
            if (!eligible[v]) continue
            val deg = occ.boolDegree(v)
            if (deg == 0) continue
            candidates.add(v)
            degrees[v] = deg.toLong()
        }
        if (control()) return null
        var order = candidates.toIntArray()
        var scratch = IntArray(order.size)
        var width = 1
        while (width < order.size) {
            var lo = 0
            while (lo < order.size) {
                val mid = minOf(lo.toLong() + width, order.size.toLong()).toInt()
                val hi = minOf(mid.toLong() + width, order.size.toLong()).toInt()
                var left = lo
                var right = mid
                for (out in lo until hi) {
                    control.charge(BVE_WORK_WEIGHT)
                    if (control()) return null
                    scratch[out] = if (left < mid && (right >= hi || degrees[order[left]] <= degrees[order[right]])) {
                        order[left++]
                    } else {
                        order[right++]
                    }
                }
                lo = hi
            }
            val previous = order
            order = scratch
            scratch = previous
            if (width > order.size / 2) break
            width *= 2
        }
        return if (control()) null else order
    }

    // Returns -1 if an empty resolvent proved infeasibility, 1 if v was eliminated, 0 otherwise.
    private fun eliminateVarOnMatrix(
        v: Int,
        matrix: PresolveMatrix,
        eliminations: ArrayList<VarElim>,
        control: ExecutionControl,
    ): Int {
        val work = PivotWork(control)
        if (!work.visit()) return 0
        val posLit = Lit.make(v, true)
        val negLit = Lit.make(v, false)
        val posSlots = IntArrayList()
        val negSlots = IntArrayList()
        val posLits = ArrayList<IntArray>()
        val negLits = ArrayList<IntArray>()
        val slots = matrix.liveBoolSlots(v, control)
        for (slot in slots) {
            if (!work.visit()) return 0
            val clause = matrix.factorOrNull(slot) as? Clause ?: return 0
            val lits = clause.literals
            var hasPos = false
            var hasNeg = false
            for (l in lits) {
                if (l == posLit) hasPos = true else if (l == negLit) hasNeg = true
            }
            if (hasPos && hasNeg) continue
            if (hasPos) {
                posSlots.add(slot)
                posLits.add(lits)
            } else if (hasNeg) {
                negSlots.add(slot)
                negLits.add(lits)
            }
        }
        if (posLits.isEmpty() && negLits.isEmpty()) return 0

        val clauses = ArrayList<IntArray>(posLits.size + negLits.size)
        clauses.addAll(posLits)
        clauses.addAll(negLits)

        val resolvents: List<IntArray>
        if (posLits.isEmpty() || negLits.isEmpty()) {
            resolvents = emptyList()
        } else {
            if (posLits.size.toLong() * negLits.size > RESOLVENT_PRODUCT_CAP) return 0
            val removedVolume = clauses.sumOf { it.size.toLong() }
            var addedVolume = 0L
            val out = ArrayList<IntArray>()
            val seen = HashSet<List<Int>>()
            for (a in posLits.indices) {
                for (b in negLits.indices) {
                    if (!work.visit()) return 0
                    val r = resolve(posLits[a], negLits[b], v, work)
                    if (work.stopped) return 0
                    if (r == null) continue
                    if (r.isEmpty()) return -1
                    if (r.size > RESOLVENT_WIDTH_CAP) return 0
                    if (seen.add(r.sorted())) {
                        addedVolume += r.size
                        if (addedVolume > removedVolume) return 0
                        out.add(r)
                    }
                    if (out.size > clauses.size) return 0
                }
            }
            resolvents = out
        }

        if (control()) return 0
        for (k in 0 until posSlots.size) matrix.tombstone(posSlots[k], control)
        for (k in 0 until negSlots.size) matrix.tombstone(negSlots[k], control)
        for (r in resolvents) {
            if (r.size == 1) {
                val lit = r[0]
                matrix.pinBool(Lit.variable(lit), Lit.isPositive(lit), control)
                if (matrix.infeasible) return -1
            }
            matrix.addFactor(Clause(r), implied = false, control = control)
        }
        matrix.markBoolEliminated(v)
        eliminations.add(VarElim(v, clauses))
        return 1
    }

    fun eliminate(
        problem: Problem,
        objectiveBoolVars: Set<Int> = emptySet(),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): PassDelta {
        val delta = eliminateSource(problem, objectiveBoolVars, cancellation)
        if (delta.infeasible) return PassDelta(infeasible = true)
        if (delta.isEmpty) return PassDelta()
        return PassDelta(
            droppedIndices = delta.droppedIndices,
            addedFactors = delta.addedFactors,
            reconstruct = delta.rebuild.asSampleLift(),
        ).also { it.rebuild = delta.rebuild }
    }

    // Resolution reads only the clause slots on PresolveMatrix, so it holds before a finite projection exists.
    fun eliminateSource(
        problem: Problem,
        objectiveBoolVars: Set<Int> = emptySet(),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): SourceDelta {
        if (problem.numBoolVars == 0 || cancellation()) return SourceDelta()
        val matrix = PresolveMatrixCodec.load(
            problem,
            control = cancellation,
            foldSingleVar = false,
            seedUnitClauses = false,
        ) ?: return SourceDelta()
        val result = eliminateOnMatrix(matrix, matrix.newCursor(), objectiveBoolVars, cancellation)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return PresolveMatrixCodec.extractSourceDelta(problem, matrix)
    }

    // Null for a tautology.
    private fun resolve(c1: IntArray, c2: IntArray, v: Int, work: PivotWork): IntArray? {
        val lits = IntHashSet()
        for (l in c1) {
            if (!work.visit()) return null
            if (Lit.variable(l) != v) lits.add(l)
        }
        for (l in c2) {
            if (!work.visit()) return null
            if (Lit.variable(l) == v) continue
            if (Lit.negate(l) in lits) return null
            lits.add(l)
        }
        return lits.toIntArray()
    }

    private class PivotWork(private val cancellation: ExecutionControl) {
        private var visits = 0
        var stopped = false
            private set

        fun visit(): Boolean {
            if (visits >= PIVOT_WORK_CAP) {
                stopped = true
                return false
            }
            visits++
            cancellation.charge(BVE_WORK_WEIGHT)
            if ((visits and CANCEL_POLL_MASK) == 0 && cancellation()) stopped = true
            return !stopped
        }
    }

    private class VarElim(val v: Int, val clauses: List<IntArray>)

    // Latest first, so a variable whose clauses mention a later-eliminated one reads its recovered value.
    // Each recovered variable satisfies its clauses; resolution guarantees no two clauses force opposite
    // polarities.
    private fun List<VarElim>.asRebuilds(): SourceRebuilds =
        SourceRebuilds(asReversed().map { RebuildStep.SatisfyClauses(it.v, it.clauses) })
}

// Work units per candidate, occurrence, literal or clause pair visited, relative to one simplex operation.
private const val BVE_WORK_WEIGHT = 10L
