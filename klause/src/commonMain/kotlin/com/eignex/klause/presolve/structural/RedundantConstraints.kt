package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.bool.internals.maximalPersistentAmoCliques
import com.eignex.klause.factor.global.AllDifferent
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixParallelRows
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.asSourceDelta
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact

internal object RedundantConstraints {

    // Standalone finite entry point: runs canonical parallel-row hashing and duplicate removal plus
    // phases 3-5 directly in place on a PresolveMatrix without intermediate Factor-list round-trips.
    @Suppress("UnusedParameter")
    fun removeRedundantConstraints(
        problem: Problem,
        ranges: ColumnRanges,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): PassDelta {
        if (cancellation()) return PassDelta()
        if (problem.factors.all { it is Clause }) {
            val drops = MatrixParallelRows.deduplicateClausesOnly(problem.factors, cancellation)
                ?: return PassDelta()
            SubsetDomination().removeDominated(problem, ranges, emptyList(), cancellation)
            return if (drops.isEmpty()) PassDelta() else PassDelta(droppedIndices = drops)
        }

        val matrix = if (problem is BakedProblem) {
            PresolveMatrixCodec.loadFinite(problem, control = cancellation, foldSingleVar = false)
        } else {
            PresolveMatrixCodec.load(problem, control = cancellation, foldSingleVar = false)
        } ?: return PassDelta()
        val parallel = MatrixParallelRows()
        val p12 = parallel.reconcile(matrix, cancellation)
        if (p12.infeasible) return PassDelta(infeasible = true)
        if (p12.interrupted) return PassDelta()

        val subsets = SubsetDomination()
        applyPhases3To5OnMatrix(matrix, subsets, matrix.newCursor(), matrix.newCursor(), cancellation)

        val origCount = problem.factors.size
        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        for (slot in 0 until origCount) {
            if (!matrix.isLive(slot)) {
                dropped.add(slot)
                continue
            }
            val factor = matrix.factorOrNull(slot)
            if (factor != null) {
                if (factor !== problem.factors[slot]) {
                    dropped.add(slot)
                    added.add(factor)
                }
                continue
            }
            val origin = matrix.originOrNull(slot)
            if (origin === problem.factors[slot]) continue
            val row = checkNotNull(matrix.rowOrNull(slot))
            dropped.add(slot)
            added.addAll(PresolveMatrixCodec.materializeRow(row))
        }
        for (slot in origCount until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            matrix.factorOrNull(slot)?.let {
                added.add(it)
                continue
            }
            matrix.rowOrNull(slot)?.let { added.addAll(PresolveMatrixCodec.materializeRow(it)) }
        }
        if (dropped.isEmpty() && added.isEmpty()) return PassDelta()
        return PassDelta(droppedIndices = dropped.toIntArray(), addedFactors = added)
    }

    // Phases 1, 2 and 4 justify each drop by another retained row, never by a column's extent. Phases 3 and 5
    // charge a column its whole width, so here they decline any row or global mentioning an open column side.
    fun removeRedundantSourceConstraints(
        problem: Problem,
        cancellation: ExecutionControl,
    ): SourceDelta = removeRedundantConstraints(
        problem, ColumnRanges.of(problem.intBounds), cancellation,
    ).asSourceDelta()

    // Phases 3-5 directly on PresolveMatrix: variable-subset domination, clique-implied knapsacks, and
    // vacuous globals, tombstoning redundant slots in place without materializing intermediate factor lists.
    internal fun applyPhases3To5OnMatrix(
        matrix: PresolveMatrix,
        subsets: SubsetDomination,
        subsetCursor: MatrixChangeCursor,
        globalCursor: MatrixChangeCursor,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): Boolean {
        var changed = false
        if (subsets.removeDominatedOnMatrix(matrix, subsetCursor, cancellation)) changed = true
        if (dropCliqueImpliedKnapsacksOnMatrix(matrix, cancellation)) changed = true
        if (dropVacuousGlobalsOnMatrix(matrix, globalCursor, cancellation)) changed = true
        return changed
    }

    // An AllDifferent over pairwise-disjoint [min, max] intervals can never prune, for every variant:
    // absence and excepted values only relax it. Hole-induced disjointness is not claimed.
    private fun dropVacuousGlobalsOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        cancellation: ExecutionControl,
    ): Boolean {
        if (matrix.numIntVars == 0 || matrix.liveNonLinearCount == 0) {
            matrix.syncCursor(cursor)
            return false
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingIntCols(cursor)
        ) {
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
        cancellation: ExecutionControl,
    ): Boolean {
        if (matrix.numBoolVars == 0 || matrix.liveRowCount == 0) return false
        val candidates = ArrayList<KnapsackCandidate>()
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isRow(slot)) continue
            val row = matrix.rowOrNull(slot) ?: continue
            if (row !is MatrixRow.LongRow || !row.isUnconditional || !row.isBoolOnly ||
                row.excluded || !row.hasUpper || row.hasLower || row.upperStrict ||
                row.upperDivisor != BIG_ONE || row.size == 0
            ) {
                continue
            }
            val origin = matrix.originOrNull(slot)
            if (origin is Cardinality) continue
            val candidate = extractPositiveKnapsack(slot, row, origin) ?: continue
            candidates.add(candidate)
        }
        if (candidates.isEmpty()) return false

        // Collect only persistent AMO clique sources (Clauses and Cardinality rows).
        val cliqueSources = ArrayList<Factor>()
        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            val factor = matrix.factorOrNull(slot)
            if (factor is Clause) {
                cliqueSources.add(factor)
                continue
            }
            val origin = matrix.originOrNull(slot)
            if (origin is Cardinality) {
                cliqueSources.add(origin)
                continue
            }
            val row = matrix.rowOrNull(slot)
            if (row is MatrixRow.LongRow && row.isUnconditional && row.isBoolOnly && !row.excluded && row.hasUpper) {
                // Include synthesized unit-weight AMO rows (sum(l_i) <= 1).
                if (isUnitAmoRow(row)) {
                    for (emitted in PresolveMatrixCodec.materializeRow(row)) {
                        if (emitted is Cardinality || emitted is Clause) cliqueSources.add(emitted)
                    }
                }
            }
        }
        if (cliqueSources.isEmpty()) return false
        val cliques = maximalPersistentAmoCliques(cliqueSources, cancellation)
        if (cliques.isEmpty()) return false
        var changed = false
        for (cand in candidates) {
            if (cliqueImpliesKnapsack(cand, cliques)) {
                matrix.tombstone(cand.slot, cancellation)
                changed = true
            }
        }
        return changed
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

    private fun cliqueImpliesKnapsack(knapsack: KnapsackCandidate, cliques: List<Set<Int>>): Boolean = try {
        cliqueActivityWithinBound(knapsack, cliques)
    } catch (_: CheckedLongOverflowException) {
        false
    }

    private fun cliqueActivityWithinBound(knapsack: KnapsackCandidate, cliques: List<Set<Int>>): Boolean {
        val weightByLit = knapsack.weightByLit
        val assigned = IntHashSet()
        var activity = 0L
        for (clique in cliques) {
            var maxW = 0L
            var any = false
            for (lit in clique) {
                if (lit in assigned) continue
                val w = weightByLit.getOrDefault(lit, 0L)
                if (w == 0L) continue
                any = true
                assigned.add(lit)
                if (w > maxW) maxW = w
            }
            if (any) activity = addExact(activity, maxW)
        }
        weightByLit.forEach { lit, weight -> if (lit !in assigned) activity = addExact(activity, weight) }
        return activity <= knapsack.bound
    }
}
