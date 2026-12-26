package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.internals.maximalPersistentAmoCliquesFromBase
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntObjectMap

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

        val fundWork = control.amoWorkFunding()
        val fundOrCharge: (Long) -> Boolean = fundWork ?: { true }

        val amoMatchWeight = AMO_MATCH_WORK_WEIGHT
        val amoIndexPerLit = AMO_INDEX_WORK_PER_LITERAL
        val amoFootprintPerLit = AMO_FOOTPRINT_WORK_PER_LITERAL
        val amoCollectPerSlot = AMO_COLLECT_WORK_PER_SLOT

        val baseCliques = ArrayList<Set<Int>>()
        val amoSlots = IntArrayList()
        val aloSlots = IntArrayList()
        val slotCount = matrix.slotCount

        // Reads one live slot, and returns false when [fund] declines its literals.
        fun collect(slot: Int, fund: (Long) -> Boolean): Boolean {
            val clause = matrix.factorOrNull(slot) as? Clause
            if (clause != null) {
                val lits = clause.literals
                if (lits.size == 2) {
                    if (!fund(2L * amoFootprintPerLit)) return false
                    baseCliques.add(hashSetOf(Lit.negate(lits[0]), Lit.negate(lits[1])))
                    amoSlots.add(slot)
                } else if (lits.size >= MIN_CLIQUE_SIZE) {
                    aloSlots.add(slot)
                }
                return true
            }
            val base = matrixRowAmoBase(matrix, slot) ?: return true
            if (!fund(base.size.toLong() * amoFootprintPerLit)) return false
            baseCliques.add(base)
            amoSlots.add(slot)
            return true
        }
        val collectOk = if (fundWork != null) {
            ScanMeter(control).use { scan ->
                val fund: (Long) -> Boolean = { work -> fundWork(work) && scan.check() }
                for (slot in 0 until slotCount) {
                    if (!matrix.isLive(slot)) continue
                    if (!fund(amoCollectPerSlot) || !collect(slot, fund)) return@use false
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

        var mergeStopped = false
        val trackedFund: ((Long) -> Boolean)? = fundWork?.let { base ->
            { work ->
                val ok = base(work)
                if (!ok) mergeStopped = true
                ok
            }
        }
        val cliques = maximalPersistentAmoCliquesFromBase(
            cliques = baseCliques,
            cancellation = control,
            fundWork = trackedFund,
            slotCountForCharge = matrix.liveSlotCount,
        ).filter { it.size >= MIN_CLIQUE_SIZE }
        if (mergeStopped || control()) return MatrixPassResult.INTERRUPTED
        if (cliques.isEmpty()) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }

        val litToCliques = MutableIntObjectMap<IntArrayList>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && control()) return MatrixPassResult.INTERRUPTED
            val clique = cliques[ci]
            if (!fundOrCharge(clique.size * amoIndexPerLit)) return MatrixPassResult.INTERRUPTED
            for (l in clique) litToCliques.getOrPut(l) { IntArrayList() }.add(ci)
        }

        val atLeastOne = HashMap<Set<Int>, Int>()
        for (k in 0 until aloSlots.size) {
            if ((k and 0x3F) == 0 && control()) return MatrixPassResult.INTERRUPTED
            val slot = aloSlots[k]
            val c = matrix.factorOrNull(slot) as? Clause ?: continue
            if (!fundOrCharge(c.literals.size * amoIndexPerLit)) return MatrixPassResult.INTERRUPTED
            atLeastOne.getOrPut(c.literals.toHashSet()) { slot }
        }

        val materialisingAmo = IntArray(cliques.size) { -1 }
        val subsumed = Array(cliques.size) { IntArrayList() }
        for (k in 0 until amoSlots.size) {
            if ((k and 0x3F) == 0 && control()) return MatrixPassResult.INTERRUPTED
            val slot = amoSlots[k]
            if (!fundOrCharge(amoMatchWeight)) return MatrixPassResult.INTERRUPTED
            val fp = matrixSlotFootprint(matrix, slot) { literals ->
                if (!fundOrCharge(literals * amoFootprintPerLit)) return MatrixPassResult.INTERRUPTED
            } ?: continue
            val cand = litToCliques[fp.first()] ?: continue
            val matchWork = amoMatchWeight * cand.size * fp.size
            if (!fundOrCharge(matchWork)) return MatrixPassResult.INTERRUPTED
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

    private fun matrixRowAmoBase(matrix: PresolveMatrix, slot: Int): Set<Int>? {
        val origin = matrix.originOrNull(slot)
        if (origin != null) {
            return if (origin is Cardinality && origin.max == 1) origin.distinctLiterals.toHashSet() else null
        }
        val row = matrix.rowOrNull(slot) as? MatrixRow.LongRow ?: return null
        return atMostOneLiterals(row)
    }

    // The literals of a Boolean row that allows at most one of them, or null for any other row.
    private fun atMostOneLiterals(row: MatrixRow.LongRow): Set<Int>? {
        if (!row.isUnconditional || !row.isBoolOnly || row.excluded || !row.hasUpper || row.size < 2) return null
        var negCount = 0L
        for (k in 0 until row.size) {
            val c = row.coeffs[k]
            if (c == -1L) negCount++ else if (c != 1L) return null
        }
        if (row.upper + negCount != 1L) return null
        val set = HashSet<Int>(row.size)
        for (k in 0 until row.size) set.add(Lit.make(Lit.variable(Term.lit(row.refs[k])), row.coeffs[k] > 0L))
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
        if (row.hasLower && row.lower > row.upper - 1L) return null
        return atMostOneLiterals(row)?.also { fund(row.size) }
    }

    internal fun ExecutionControl.amoWorkFunding(): ((Long) -> Boolean)? {
        val meter = accounting ?: return null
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
}
