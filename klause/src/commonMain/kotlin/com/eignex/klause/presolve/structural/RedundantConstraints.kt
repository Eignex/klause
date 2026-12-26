package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.internals.maximalPersistentAmoCliquesFromBase
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.AMO_COLLECT_WORK_PER_SLOT
import com.eignex.klause.presolve.AMO_FOOTPRINT_WORK_PER_LITERAL
import com.eignex.klause.presolve.AMO_INDEX_WORK_PER_LITERAL
import com.eignex.klause.presolve.AMO_MATCH_WORK_WEIGHT
import com.eignex.klause.presolve.AmoCliqueMerge.amoWorkFunding
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.presolveBudget
import com.eignex.klause.presolve.presolveStopped
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact

internal object RedundantConstraints {

    // Phases 3-5 directly on PresolveMatrix: variable-subset domination, clique-implied knapsacks, and
    // vacuous globals, tombstoning redundant slots in place without materializing intermediate factor lists.
    internal fun applyPhases3To5OnMatrix(
        matrix: PresolveMatrix,
        subsets: SubsetDomination,
        subsetCursor: MatrixChangeCursor,
        cliqueCursor: MatrixChangeCursor,
        globalCursor: MatrixChangeCursor,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        var changed = subsets.removeDominatedOnMatrix(matrix, subsetCursor, cancellation)
        var interrupted = cancellation.presolveStopped()
        if (!interrupted) {
            val clique = dropCliqueImpliedKnapsacksOnMatrix(matrix, cliqueCursor, cancellation)
            if (clique.changed) changed = true
            if (clique.interrupted) interrupted = true
        }
        if (!interrupted && dropVacuousGlobalsOnMatrix(matrix, globalCursor, cancellation)) {
            changed = true
        }
        if (cancellation.presolveStopped()) interrupted = true
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    internal fun applyPhases3To5OnMatrix(
        matrix: PresolveMatrix,
        subsets: SubsetDomination,
        subsetCursor: MatrixChangeCursor,
        globalCursor: MatrixChangeCursor,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult = applyPhases3To5OnMatrix(
        matrix, subsets, subsetCursor, matrix.newCursor(), globalCursor, cancellation,
    )

    // An AllDifferent over pairwise-disjoint [min, max] intervals can never prune, for every variant:
    // absence and excepted values only relax it. Hole-induced disjointness is not claimed.
    private fun dropVacuousGlobalsOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        cancellation: ExecutionControl,
    ): Boolean {
        if (matrix.idleSince(cursor, empty = matrix.numIntVars == 0 || matrix.liveNonLinearCount == 0, ints = true)) {
            return false
        }
        var changed = false
        val columns = matrix.columns
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isNonLinear(slot)) continue
            val factor = matrix.factorOrNull(slot) ?: continue
            if (isVacuousGlobal(factor, columns)) {
                matrix.tombstone(slot, cancellation)
                changed = true
            }
        }
        matrix.syncCursor(cursor)
        return changed
    }

    private fun isVacuousGlobal(factor: Factor, columns: MatrixColumns): Boolean {
        if (factor !is AllDifferent || factor.isAffine || factor.vars.size < 2) return false
        for (v in factor.vars) {
            if (!columns.isIntClosed(v)) return false
        }
        var prevMax = Long.MIN_VALUE
        for (v in factor.vars.sortedBy { columns.intLower(it) }) {
            if (columns.intLower(v) <= prevMax) return false
            if (columns.intUpper(v) > prevMax) prevMax = columns.intUpper(v)
        }
        return true
    }

    private class KnapsackCandidate(
        val slot: Int,
        val weightByLit: MutableIntLongMap,
        val bound: Long,
    )

    // Drops a positive-weight Boolean knapsack sum(w_j * l_j) <= b whose maximal activity, with each
    // at-most-one clique contributing only its largest weight, is already <= b. Only
    // maximalPersistentAmoCliques (backed by Cardinality / Clause, never a knapsack) are used so a
    // clique implied by a knapsack cannot justify dropping the constraint it rests on.
    private fun dropCliqueImpliedKnapsacksOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        cancellation: ExecutionControl,
    ): MatrixPassResult {
        if (matrix.idleSince(cursor, empty = matrix.numBoolVars == 0 || matrix.liveRowCount == 0, bools = true)) {
            return MatrixPassResult.UNCHANGED
        }
        val relevance = hasRelevantCliqueChange(matrix, cursor, cancellation)
        if (relevance == null) return MatrixPassResult.INTERRUPTED
        if (!relevance) return MatrixPassResult.UNCHANGED
        if (cancellation()) return MatrixPassResult.INTERRUPTED

        val candidates = collectKnapsackCandidates(matrix, cancellation) ?: return MatrixPassResult.INTERRUPTED
        if (candidates.isEmpty()) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }

        val fundWork = cancellation.amoWorkFunding()
        val fundOrTrue: (Long) -> Boolean = fundWork ?: { true }
        val baseCliques = collectPersistentBaseCliques(matrix, cancellation, fundOrTrue)
            ?: return MatrixPassResult.INTERRUPTED
        if (baseCliques.isEmpty()) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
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
            cancellation = cancellation,
            fundWork = trackedFund,
            slotCountForCharge = matrix.liveSlotCount,
        )
        if (mergeStopped || cancellation()) return MatrixPassResult.INTERRUPTED
        if (cliques.isEmpty()) {
            matrix.syncCursor(cursor)
            return MatrixPassResult.UNCHANGED
        }

        val litToCliques = indexCliquesByLiteral(cliques, cancellation, fundOrTrue)
            ?: return MatrixPassResult.INTERRUPTED
        val (changed, completed) = tombstoneCliqueImplied(matrix, candidates, cliques, litToCliques, cancellation)
        val interrupted = !completed || cancellation()
        if (!interrupted) matrix.syncCursor(cursor)
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    private fun hasRelevantCliqueChange(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        cancellation: ExecutionControl,
    ): Boolean? {
        if (!cursor.hasVisitedSlots || matrix.changeLog.hasPendingBoolCols(cursor)) return true
        val saved = cursor.copy()
        val touched = matrix.drainChangedSlots(cursor, cancellation)
        if (cancellation()) {
            cursor.restoreFrom(saved)
            return null
        }
        val relevant = touched.any { slot -> isCliqueRelevantSlot(matrix, slot) }
        if (!relevant) {
            matrix.syncCursor(cursor)
            return false
        }
        cursor.restoreFrom(saved)
        return true
    }

    private fun isCliqueRelevantSlot(matrix: PresolveMatrix, slot: Int): Boolean {
        if (!matrix.isLive(slot)) return false
        val f = matrix.factorOrNull(slot)
        if (f is Clause && f.literals.size == 2) return true
        val row = matrix.rowOrNull(slot)
        return row is MatrixRow.LongRow && row.isBoolOnly && row.isUnconditional && !row.excluded
    }

    private fun collectKnapsackCandidates(
        matrix: PresolveMatrix,
        cancellation: ExecutionControl,
    ): List<KnapsackCandidate>? {
        val candidates = ArrayList<KnapsackCandidate>()
        val ok = ScanMeter(cancellation).use { scan ->
            for (slot in 0 until matrix.slotCount) {
                if (!scan.visit(1L)) return@use false
                if (!matrix.isRow(slot)) continue
                val row = matrix.rowOrNull(slot) ?: continue
                if (row !is MatrixRow.LongRow || !row.isUnconditional || !row.isBoolOnly ||
                    row.excluded || !row.hasUpper || row.hasLower || row.upperStrict ||
                    row.upperDivisor != BIG_ONE || row.size == 0
                ) {
                    continue
                }
                val origin = matrix.originOrNull(slot)
                // A row used as a clique premise must survive even when its source was a knapsack.
                if (origin is Cardinality || isUnitAmoRow(row)) continue
                extractPositiveKnapsack(slot, row, origin)?.let(candidates::add)
            }
            scan.check()
        }
        if (!ok || cancellation()) {
            cancellation.presolveBudget()?.activeInvocation?.interrupted = true
            return null
        }
        return candidates
    }

    // Collect only persistent AMO clique sources (binary Clauses, Cardinality(max=1), and unit AMO rows).
    private fun collectPersistentBaseCliques(
        matrix: PresolveMatrix,
        cancellation: ExecutionControl,
        fund: (Long) -> Boolean,
    ): List<Set<Int>>? {
        val baseCliques = ArrayList<Set<Int>>()
        val ok = ScanMeter(cancellation).use { scan ->
            for (slot in 0 until matrix.slotCount) {
                if (!matrix.isLive(slot)) continue
                if (!fund(AMO_COLLECT_WORK_PER_SLOT) || !scan.check()) return@use false
                if (!collectSlotClique(matrix, slot, fund, baseCliques)) return@use false
            }
            scan.check()
        }
        if (!ok || cancellation()) {
            cancellation.presolveBudget()?.activeInvocation?.interrupted = true
            return null
        }
        return baseCliques
    }

    private fun collectSlotClique(
        matrix: PresolveMatrix,
        slot: Int,
        fund: (Long) -> Boolean,
        out: MutableList<Set<Int>>,
    ): Boolean {
        val factor = matrix.factorOrNull(slot)
        if (factor is Clause) {
            if (factor.literals.size == 2) {
                if (!fund(2L * AMO_FOOTPRINT_WORK_PER_LITERAL)) return false
                out.add(hashSetOf(Lit.negate(factor.literals[0]), Lit.negate(factor.literals[1])))
            }
            return true
        }
        val origin = matrix.originOrNull(slot)
        if (origin is Cardinality) {
            if (origin.max == 1) {
                val distinct = origin.distinctLiterals
                if (!fund(distinct.size.toLong() * AMO_FOOTPRINT_WORK_PER_LITERAL)) return false
                out.add(distinct.toHashSet())
            }
            return true
        }
        val row = matrix.rowOrNull(slot)
        if (row is MatrixRow.LongRow && row.isUnconditional && row.isBoolOnly &&
            !row.excluded && row.hasUpper && isUnitAmoRow(row)
        ) {
            if (!fund(row.size.toLong() * AMO_FOOTPRINT_WORK_PER_LITERAL)) return false
            val lits = HashSet<Int>(row.size)
            for (k in 0 until row.size) {
                lits.add(Lit.make(Lit.variable(Term.lit(row.refs[k])), row.coeffs[k] > 0L))
            }
            out.add(lits)
        }
        return true
    }

    private fun indexCliquesByLiteral(
        cliques: List<Set<Int>>,
        cancellation: ExecutionControl,
        fund: (Long) -> Boolean,
    ): MutableIntObjectMap<IntArrayList>? {
        val litToCliques = MutableIntObjectMap<IntArrayList>()
        for (ci in cliques.indices) {
            if ((ci and 0x3F) == 0 && cancellation()) return null
            val clique = cliques[ci]
            if (!fund(clique.size.toLong() * AMO_INDEX_WORK_PER_LITERAL)) return null
            for (lit in clique) litToCliques.getOrPut(lit) { IntArrayList() }.add(ci)
        }
        return litToCliques
    }

    private fun tombstoneCliqueImplied(
        matrix: PresolveMatrix,
        candidates: List<KnapsackCandidate>,
        cliques: List<Set<Int>>,
        litToCliques: MutableIntObjectMap<IntArrayList>,
        cancellation: ExecutionControl,
    ): Pair<Boolean, Boolean> {
        var changed = false
        val touched = IntArrayList()
        val seenCliques = IntHashSet()
        val assigned = IntHashSet()
        val completed = ScanMeter(cancellation).use { scan ->
            for (cand in candidates) {
                if (!scan.visit(AMO_MATCH_WORK_WEIGHT)) return@use false
                val ordered = touchedCliquesFor(cand, litToCliques, touched, seenCliques) ?: continue
                val implied = cliqueImpliesKnapsack(cand, cliques, ordered, assigned, scan)
                if (scan.stopped) return@use false
                if (implied) {
                    matrix.tombstone(cand.slot, cancellation)
                    changed = true
                }
            }
            scan.check()
        }
        return changed to completed
    }

    private fun touchedCliquesFor(
        cand: KnapsackCandidate,
        litToCliques: MutableIntObjectMap<IntArrayList>,
        touched: IntArrayList,
        seenCliques: IntHashSet,
    ): IntArray? {
        touched.clear()
        seenCliques.clear()
        cand.weightByLit.forEach { lit, _ ->
            val list = litToCliques[lit] ?: return@forEach
            for (k in 0 until list.size) {
                val ci = list[k]
                if (seenCliques.add(ci)) touched.add(ci)
            }
        }
        return if (touched.isEmpty()) null else touched.toIntArray().also { it.sort() }
    }

    private fun isUnitAmoRow(row: MatrixRow.LongRow): Boolean {
        if (row.size < 2) return false
        var negCount = 0L
        for (k in 0 until row.size) {
            val c = row.coeffs[k]
            if (c == 1L) continue
            if (c == -1L) {
                negCount++
            } else {
                return false
            }
        }
        return row.upper + negCount == 1L
    }

    private fun extractPositiveKnapsack(slot: Int, row: MatrixRow.LongRow, origin: Factor?): KnapsackCandidate? {
        if (origin != null) {
            val formRow = (origin.linearForm as? LinearForm.Conjunction)?.rows?.singleOrNull() ?: return null
            if (formRow.relation != LinearOp.LE || !formRow.isLongUnconditional) return null
            val weights = MutableIntLongMap(formRow.size)
            for (i in 0 until formRow.size) {
                if (!Term.isBool(formRow.ref(i))) return null
                val w = formRow.coeff(i)
                if (w <= 0L) return null
                val lit = Term.lit(formRow.ref(i))
                val sum = try {
                    addExact(weights.getOrDefault(lit, 0L), w)
                } catch (_: CheckedLongOverflowException) {
                    return null
                }
                weights.put(lit, sum)
            }
            return KnapsackCandidate(slot, weights, formRow.bound)
        }
        val weights = MutableIntLongMap(row.size)
        var bound = row.upper
        for (k in 0 until row.size) {
            val c = row.coeffs[k]
            val v = Lit.variable(Term.lit(row.refs[k]))
            if (c > 0L) {
                weights.put(Lit.make(v, true), c)
            } else if (c < 0L) {
                if (c == Long.MIN_VALUE) return null
                val w = -c
                bound = try {
                    addExact(bound, w)
                } catch (_: CheckedLongOverflowException) {
                    return null
                }
                weights.put(Lit.make(v, false), w)
            } else {
                return null
            }
        }
        return KnapsackCandidate(slot, weights, bound)
    }

    private fun cliqueImpliesKnapsack(
        knapsack: KnapsackCandidate,
        cliques: List<Set<Int>>,
        touchedCliques: IntArray,
        assigned: IntHashSet,
        scan: ScanMeter,
    ): Boolean = try {
        cliqueActivityWithinBound(knapsack, cliques, touchedCliques, assigned, scan)
    } catch (_: CheckedLongOverflowException) {
        false
    }

    private fun cliqueActivityWithinBound(
        knapsack: KnapsackCandidate,
        cliques: List<Set<Int>>,
        touchedCliques: IntArray,
        assigned: IntHashSet,
        scan: ScanMeter,
    ): Boolean {
        val weightByLit = knapsack.weightByLit
        assigned.clear()
        var activity = 0L
        for (ci in touchedCliques) {
            val clique = cliques[ci]
            var maxW = 0L
            var any = false
            if (clique.size <= weightByLit.size) {
                for (lit in clique) {
                    if (!scan.visit(AMO_MATCH_WORK_WEIGHT)) return false
                    if (lit in assigned) continue
                    val w = weightByLit.getOrDefault(lit, 0L)
                    if (w == 0L) continue
                    any = true
                    assigned.add(lit)
                    if (w > maxW) maxW = w
                }
            } else {
                var stopped = false
                weightByLit.forEach { lit, w ->
                    if (stopped) return@forEach
                    if (!scan.visit(AMO_MATCH_WORK_WEIGHT)) {
                        stopped = true
                        return@forEach
                    }
                    if (lit in assigned || lit !in clique) return@forEach
                    any = true
                    assigned.add(lit)
                    if (w > maxW) maxW = w
                }
                if (stopped) return false
            }
            if (any) activity = addExact(activity, maxW)
        }
        weightByLit.forEach { lit, weight -> if (lit !in assigned) activity = addExact(activity, weight) }
        return activity <= knapsack.bound
    }
}
