package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet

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

    // Merges maximal at-most-one cliques directly over PresolveMatrix's binary Clauses and Boolean AMO
    // MatrixRows, tombstoning absorbed slots and adding merged Cardinality rows in place.
    fun mergeOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        source: Boolean = false,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        if (matrix.idleSince(cursor, empty = matrix.infeasible || matrix.numBoolVars == 0)) {
            return MatrixPassResult.UNCHANGED
        }
        if (control()) return MatrixPassResult.INTERRUPTED

        val amo = PersistentAmoCliques(matrix, control)
        val baseCliques = ArrayList<Set<Int>>()
        val amoSlots = IntArrayList()
        val aloSlots = IntArrayList()
        val slotCount = matrix.slotCount

        // Reads one live slot, and returns false when [fund] declines its literals.
        fun collect(slot: Int, fund: (Long) -> Boolean): Boolean {
            val clause = matrix.factorOrNull(slot) as? Clause
            if (clause != null && clause.literals.size >= MIN_CLIQUE_SIZE) {
                aloSlots.add(slot)
                return true
            }
            val base = amo.literalsOf(slot, rowsOfAnySource = false) ?: return true
            if (!fund(base.size * AMO_FOOTPRINT_WORK_PER_LITERAL)) return false
            baseCliques.add(base)
            amoSlots.add(slot)
            return true
        }
        val collectOk = if (amo.metered) {
            ScanMeter(control).use { scan ->
                val fund: (Long) -> Boolean = { work -> amo.fund(work) && scan.check() }
                for (slot in 0 until slotCount) {
                    if (!matrix.isLive(slot)) continue
                    if (!fund(AMO_COLLECT_WORK_PER_SLOT) || !collect(slot, fund)) return@use false
                }
                scan.check()
            }
        } else {
            (0 until slotCount).all { slot ->
                val stopped = (slot and 0x3F) == 0 && control()
                !stopped && (!matrix.isLive(slot) || collect(slot) { true })
            }
        }
        if (!collectOk || control()) {
            control.presolveBudget()?.activeInvocation?.interrupted = true
            return MatrixPassResult.INTERRUPTED
        }

        val cliques = amo.maximalCliques(baseCliques)?.filter { it.size >= MIN_CLIQUE_SIZE }
            ?: return MatrixPassResult.INTERRUPTED
        if (cliques.isEmpty()) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }

        val litToCliques = amo.indexByLiteral(cliques) ?: return MatrixPassResult.INTERRUPTED

        val atLeastOne = HashMap<Set<Int>, Int>()
        for (k in 0 until aloSlots.size) {
            if ((k and 0x3F) == 0 && control()) return MatrixPassResult.INTERRUPTED
            val slot = aloSlots[k]
            val c = matrix.factorOrNull(slot) as? Clause ?: continue
            if (!amo.fund(c.literals.size * AMO_INDEX_WORK_PER_LITERAL)) return MatrixPassResult.INTERRUPTED
            atLeastOne.getOrPut(c.literals.toHashSet()) { slot }
        }

        val materialisingAmo = IntArray(cliques.size) { -1 }
        val subsumed = Array(cliques.size) { IntArrayList() }
        for (k in 0 until amoSlots.size) {
            if ((k and 0x3F) == 0 && control()) return MatrixPassResult.INTERRUPTED
            val slot = amoSlots[k]
            if (!amo.fund(AMO_MATCH_WORK_WEIGHT)) return MatrixPassResult.INTERRUPTED
            if (!isOnlyAtMostOne(matrix, slot)) continue
            val fp = amo.literalsOf(slot, rowsOfAnySource = false) ?: continue
            if (!amo.fund(fp.size * AMO_FOOTPRINT_WORK_PER_LITERAL)) return MatrixPassResult.INTERRUPTED
            val cand = litToCliques[fp.first()] ?: continue
            val matchWork = AMO_MATCH_WORK_WEIGHT * cand.size * fp.size
            if (!amo.fund(matchWork)) return MatrixPassResult.INTERRUPTED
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
            if ((ci and 0x3F) == 0 && control()) return MatrixPassResult.INTERRUPTED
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
        if (control()) return MatrixPassResult.INTERRUPTED
        if (dropped.isEmpty() && added.isEmpty()) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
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
        return MatrixPassResult(changed = true)
    }

    // Whether `slot`, an at-most-one constraint, says nothing more, so that a clique covering it can replace it.
    private fun isOnlyAtMostOne(matrix: PresolveMatrix, slot: Int): Boolean {
        val origin = matrix.originOrNull(slot)
        if (origin is Cardinality) return origin.min == 0 && !origin.hasRepeatedLiterals
        val row = matrix.rowOrNull(slot) as? MatrixRow.LongRow ?: return true
        return !row.hasLower || row.lower <= row.upper - 1L
    }
}
