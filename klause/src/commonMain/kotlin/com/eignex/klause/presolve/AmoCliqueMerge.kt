package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.internals.maximalPersistentAmoCliques
import com.eignex.klause.factor.bool.internals.maximalPersistentAmoCliquesFromBase
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

internal class AmoCliqueMergeResult(
    val changed: Boolean,
    val interrupted: Boolean,
)

// Materialises each maximal at-most-one clique of the conflict graph (binary clauses and
// `Cardinality(max = 1)` exclusions) as one `Cardinality(clique, 0, 1)` and drops the pure at-most-ones it
// strictly subsumes, collapsing `O(k²)` binary clauses into one `O(k)` constraint.
// Solution-set preserving: every pair in a maximal clique already had an exclusion edge, so the new
// at-most-one adds no exclusion and eliminates no variable. A `Cardinality` with a positive lower bound is
// never dropped, since the at-most-one does not imply it. A new at-most-one is emitted only when at least
// two constraints drop, so the factor count never grows.
internal object AmoCliqueMerge {

    // Size 2 is already a single binary clause.
    private const val MIN_CLIQUE_SIZE = 3

    // Per factor visited and per literal compared against a candidate clique, in simplex-operation units.
    private const val MATCH_WORK_WEIGHT = 5L
    private const val INDEX_WORK_PER_LITERAL = 48L
    private const val FOOTPRINT_WORK_PER_LITERAL = 32L
    private const val COLLECT_WORK_PER_SLOT = 96L

    // Merges maximal at-most-one cliques directly over PresolveMatrix's binary Clauses and Boolean AMO
    // MatrixRows, tombstoning absorbed slots and adding merged Cardinality rows in place.
    fun mergeOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        source: Boolean = false,
        control: ExecutionControl = ExecutionControl.Never,
    ): AmoCliqueMergeResult {
        if (matrix.infeasible || matrix.numBoolVars == 0) {
            matrix.syncCursor(cursor)
            return AmoCliqueMergeResult(changed = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots && !matrix.changeLog.hasPendingSlots(cursor)) {
            return AmoCliqueMergeResult(changed = false, interrupted = false)
        }
        if (control()) return AmoCliqueMergeResult(changed = false, interrupted = true)

        val fundWork = control.workFunding()
        val fundMatch: (Long) -> Boolean = if (source) fundWork else { work ->
            control.charge(work)
            true
        }

        val baseCliques = ArrayList<Set<Int>>()
        val amoSlots = IntArrayList()
        val aloSlots = IntArrayList()
        val slotCount = matrix.slotCount
        val collectOk = if (source) {
            ScanMeter(control).use { scan ->
                for (slot in 0 until slotCount) {
                    if (!matrix.isLive(slot)) continue
                    if (!scan.visit(COLLECT_WORK_PER_SLOT)) return@use false
                    val c = matrix.factorOrNull(slot) as? Clause
                    if (c != null) {
                        if (c.literals.size == 2) {
                            if (!scan.visit(2L * FOOTPRINT_WORK_PER_LITERAL)) return@use false
                            baseCliques.add(hashSetOf(Lit.negate(c.literals[0]), Lit.negate(c.literals[1])))
                            amoSlots.add(slot)
                        } else if (c.literals.size >= MIN_CLIQUE_SIZE) {
                            aloSlots.add(slot)
                        }
                        continue
                    }
                    val base = matrixRowAmoBase(matrix, slot) ?: continue
                    if (!scan.visit(base.size.toLong() * FOOTPRINT_WORK_PER_LITERAL)) return@use false
                    baseCliques.add(base)
                    amoSlots.add(slot)
                }
                scan.check()
            }
        } else {
            var ok = true
            for (slot in 0 until slotCount) {
                if ((slot and 0x3F) == 0 && control()) {
                    ok = false
                    break
                }
                if (!matrix.isLive(slot)) continue
                val c = matrix.factorOrNull(slot) as? Clause
                if (c != null) {
                    if (c.literals.size == 2) {
                        baseCliques.add(hashSetOf(Lit.negate(c.literals[0]), Lit.negate(c.literals[1])))
                        amoSlots.add(slot)
                    } else if (c.literals.size >= MIN_CLIQUE_SIZE) {
                        aloSlots.add(slot)
                    }
                    continue
                }
                val base = matrixRowAmoBase(matrix, slot) ?: continue
                baseCliques.add(base)
                amoSlots.add(slot)
            }
            ok
        }
        if (!collectOk || control()) {
            control.presolveBudget()?.activeInvocation?.interrupted = true
            return AmoCliqueMergeResult(changed = false, interrupted = true)
        }

        val cliques = maximalPersistentAmoCliquesFromBase(
            cliques = baseCliques,
            cancellation = control,
            fundWork = fundWork.takeIf { source },
            slotCountForCharge = matrix.liveSlotCount,
        ).filter { it.size >= MIN_CLIQUE_SIZE }
        if (control()) return AmoCliqueMergeResult(changed = false, interrupted = true)
        if (cliques.isEmpty()) {
            matrix.syncCursor(cursor)
            return AmoCliqueMergeResult(changed = false, interrupted = false)
        }

        val litToCliques = MutableIntObjectMap<IntArrayList>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && control()) return AmoCliqueMergeResult(changed = false, interrupted = true)
            val clique = cliques[ci]
            if (!fundWork(clique.size * INDEX_WORK_PER_LITERAL)) {
                return AmoCliqueMergeResult(changed = false, interrupted = true)
            }
            for (l in clique) litToCliques.getOrPut(l) { IntArrayList() }.add(ci)
        }

        val atLeastOne = HashMap<Set<Int>, Int>()
        for (k in 0 until aloSlots.size) {
            if ((k and 0x3F) == 0 && control()) return AmoCliqueMergeResult(changed = false, interrupted = true)
            val slot = aloSlots[k]
            val c = matrix.factorOrNull(slot) as? Clause ?: continue
            if (!fundWork(c.literals.size * INDEX_WORK_PER_LITERAL)) {
                return AmoCliqueMergeResult(changed = false, interrupted = true)
            }
            atLeastOne.getOrPut(c.literals.toHashSet()) { slot }
        }

        val materialisingAmo = IntArray(cliques.size) { -1 }
        val subsumed = Array(cliques.size) { IntArrayList() }
        for (k in 0 until amoSlots.size) {
            if ((k and 0x3F) == 0 && control()) return AmoCliqueMergeResult(changed = false, interrupted = true)
            val slot = amoSlots[k]
            if (!fundMatch(MATCH_WORK_WEIGHT)) return AmoCliqueMergeResult(changed = false, interrupted = true)
            val fp = matrixSlotFootprint(matrix, slot) { literals ->
                if (source && !fundWork(literals * FOOTPRINT_WORK_PER_LITERAL)) {
                    return AmoCliqueMergeResult(changed = false, interrupted = true)
                }
            } ?: continue
            val cand = litToCliques[fp.first()] ?: continue
            val matchWork = MATCH_WORK_WEIGHT * cand.size * fp.size
            if (!fundMatch(matchWork)) return AmoCliqueMergeResult(changed = false, interrupted = true)
            for (m in 0 until cand.size) {
                val ci = cand[m]
                val c = cliques[ci]
                if (!c.containsAll(fp)) continue
                if (fp.size == c.size) materialisingAmo[ci] = slot else subsumed[ci].add(slot)
            }
        }

        val dropped = IntHashSet()
        val added = ArrayList<Cardinality>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && control()) return AmoCliqueMergeResult(changed = false, interrupted = true)
            val c = cliques[ci]
            val amo = materialisingAmo[ci]
            val subs = subsumed[ci]
            val alo = atLeastOne[c] ?: -1
            if (amo < 0 && subs.size < 2) continue
            val exactlyOne = alo >= 0
            if (exactlyOne) {
                dropped.add(alo)
                if (amo >= 0) dropped.add(amo)
            }
            for (k in 0 until subs.size) dropped.add(subs[k])
            if (exactlyOne || amo < 0) {
                val lits = c.toIntArray().also { it.sort() }
                added.add(Cardinality(lits, min = if (exactlyOne) 1 else 0, max = 1))
            }
        }
        if (control()) return AmoCliqueMergeResult(changed = false, interrupted = true)
        if (dropped.isEmpty() && added.isEmpty()) {
            matrix.syncCursor(cursor)
            return AmoCliqueMergeResult(changed = false, interrupted = false)
        }
        dropped.forEach { slot -> matrix.tombstone(slot, control) }
        for (card in added) {
            matrix.addRow(
                row = PresolveMatrixCodec.rowFromCardinality(card),
                implied = false,
                origin = card,
                foldSingleVar = false,
                markAsModified = true,
                control = control,
            )
        }
        matrix.syncCursor(cursor)
        return AmoCliqueMergeResult(changed = true, interrupted = false)
    }

    private fun matrixRowAmoBase(matrix: PresolveMatrix, slot: Int): Set<Int>? {
        val origin = matrix.originOrNull(slot)
        if (origin != null) {
            return if (origin is Cardinality && origin.max == 1) origin.distinctLiterals.toHashSet() else null
        }
        val row = matrix.rowOrNull(slot) as? MatrixRow.LongRow ?: return null
        if (!row.isUnconditional || !row.isBoolOnly || row.excluded || !row.hasUpper || row.size < 2) return null
        var negCount = 0L
        for (k in 0 until row.size) {
            val c = row.coeffs[k]
            if (c == -1L) negCount++ else if (c != 1L) return null
        }
        if (row.upper + negCount != 1L) return null
        val set = HashSet<Int>(row.size)
        for (k in 0 until row.size) {
            val v = Lit.variable(Term.lit(row.refs[k]))
            set.add(Lit.make(v, row.coeffs[k] > 0L))
        }
        return set
    }

    private inline fun matrixSlotFootprint(matrix: PresolveMatrix, slot: Int, fund: (Int) -> Unit): Set<Int>? {
        val f = matrix.factorOrNull(slot)
        if (f is Clause && f.literals.size == 2) {
            fund(2)
            return hashSetOf(Lit.negate(f.literals[0]), Lit.negate(f.literals[1]))
        }
        val origin = matrix.originOrNull(slot)
        if (origin != null) {
            return if (origin is Cardinality && origin.min == 0 && origin.max == 1 && !origin.hasRepeatedLiterals) {
                fund(origin.literals.size)
                origin.literals.toHashSet()
            } else {
                null
            }
        }
        val row = matrix.rowOrNull(slot) as? MatrixRow.LongRow ?: return null
        if (!row.isUnconditional || !row.isBoolOnly || row.excluded || !row.hasUpper || row.size < 2) return null
        var negCount = 0L
        for (k in 0 until row.size) {
            val c = row.coeffs[k]
            if (c == -1L) negCount++ else if (c != 1L) return null
        }
        if (row.upper + negCount != 1L) return null
        if (row.hasLower && row.lower + negCount > 0L) return null
        fund(row.size)
        val set = HashSet<Int>(row.size)
        for (k in 0 until row.size) {
            val v = Lit.variable(Term.lit(row.refs[k]))
            set.add(Lit.make(v, row.coeffs[k] > 0L))
        }
        return set
    }

    fun mergeAmoCliques(
        problem: Problem,
        cancellation: ExecutionControl = ExecutionControl.Never,
        source: Boolean = false,
    ): PassDelta {
        val factors = problem.factors
        val fundWork = cancellation.workFunding()
        val fundMatch: (Long) -> Boolean = if (source) fundWork else { work ->
            cancellation.charge(work)
            true
        }
        val cliques = maximalPersistentAmoCliques(factors.asList(), cancellation, fundWork.takeIf { source })
            .filter { it.size >= MIN_CLIQUE_SIZE }
        if (cancellation() || cliques.isEmpty()) return PassDelta()

        // Index cliques by member literal so each factor is matched only against the cliques that could
        // contain its footprint, rather than all of them.
        val litToCliques = MutableIntObjectMap<IntArrayList>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && cancellation()) return PassDelta()
            val clique = cliques[ci]
            if (!fundWork(clique.size * INDEX_WORK_PER_LITERAL)) return PassDelta()
            for (l in clique) litToCliques.getOrPut(l) { IntArrayList() }.add(ci)
        }

        // A clause whose literal set equals a clique is that clique's at-least-one; combined with the
        // clique's at-most-one it forms an exactly-one. Indexed by literal set for O(1) lookup per clique.
        val atLeastOne = HashMap<Set<Int>, Int>()
        // Per clique: the factor index that already materialises it as a pure at-most-one (identical
        // literal set), or -1; and the strictly-smaller pure at-most-ones it subsumes (candidates to drop).
        val materialisingAmo = IntArray(cliques.size) { -1 }
        val subsumed = Array(cliques.size) { IntArrayList() }
        for (i in factors.indices) {
            if ((i and 0x3F) == 0 && cancellation()) return PassDelta()
            val f = factors[i]
            if (f is Clause && f.literals.size >= MIN_CLIQUE_SIZE) {
                if (!fundWork(f.literals.size * INDEX_WORK_PER_LITERAL)) return PassDelta()
                atLeastOne.getOrPut(f.literals.toHashSet()) { i }
            }
            if (!fundMatch(MATCH_WORK_WEIGHT)) return PassDelta()
            val fp = footprint(f) { literals ->
                if (source && !fundWork(literals * FOOTPRINT_WORK_PER_LITERAL)) return PassDelta()
            } ?: continue
            val cand = litToCliques[fp.first()] ?: continue
            val matchWork = MATCH_WORK_WEIGHT * cand.size * fp.size
            if (!fundMatch(matchWork)) return PassDelta()
            for (k in 0 until cand.size) {
                val ci = cand[k]
                val c = cliques[ci]
                if (!c.containsAll(fp)) continue
                if (fp.size == c.size) materialisingAmo[ci] = i else subsumed[ci].add(i)
            }
        }

        val dropped = IntHashSet()
        val added = ArrayList<Factor>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && cancellation()) return PassDelta()
            val c = cliques[ci]
            val amo = materialisingAmo[ci]
            val subs = subsumed[ci]
            val alo = atLeastOne[c] ?: -1
            // A new at-most-one requires at least two subsumed factors to keep a net reduction.
            if (amo < 0 && subs.size < 2) continue
            val exactlyOne = alo >= 0
            if (exactlyOne) {
                dropped.add(alo)
                if (amo >= 0) dropped.add(amo)
            }
            for (k in 0 until subs.size) dropped.add(subs[k])
            if (exactlyOne || amo < 0) {
                val lits = c.toIntArray().also { it.sort() }
                added.add(Cardinality(lits, min = if (exactlyOne) 1 else 0, max = 1))
            }
        }

        if (cancellation() || (dropped.isEmpty() && added.isEmpty())) return PassDelta()
        return PassDelta(droppedIndices = dropped.toIntArray(), addedFactors = added)
    }

    private fun ExecutionControl.workFunding(): (Long) -> Boolean {
        val meter = accounting ?: return { true }
        val grant = admission
        val budget = presolveBudget()
        return { work ->
            val available = grant?.quotaAvailable ?: budget?.remaining()
            if (available != null && work >= available) {
                budget?.activeInvocation?.interrupted = true
                false
            } else {
                meter.charge(work)
                true
            }
        }
    }

    // The pairwise footprint must fully represent the factor before a containing clique can replace it.
    // Positive lower bounds and repeated literals can impose stronger constraints than pairwise exclusion.
    private inline fun footprint(f: Factor, fund: (Int) -> Unit): Set<Int>? = when {
        f is Clause && f.literals.size == 2 -> {
            fund(2)
            hashSetOf(Lit.negate(f.literals[0]), Lit.negate(f.literals[1]))
        }

        f is Cardinality && f.min == 0 && f.max == 1 && !f.hasRepeatedLiterals -> {
            fund(f.literals.size)
            f.literals.toHashSet()
        }

        else -> null
    }
}
