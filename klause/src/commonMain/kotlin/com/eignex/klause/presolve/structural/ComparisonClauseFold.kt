package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.BinaryColumnSubstitution
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PassDelta
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveOccurrenceIndex
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SharedIntOccurrence
import com.eignex.klause.presolve.SourceDelta
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.booleanFactorUses
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

internal class ComparisonClauseFoldResult(
    val changed: Boolean,
    val interrupted: Boolean,
)

// Folds the reified encoding of a comparison disjunction into one [ComparisonClause]. A clause whose
// indicators are each the sole-use aux of a single-variable reified comparison (`b ⇔ (c·x ⟨op⟩ k)`,
// `|c| = 1`) is exactly the disjunction of those comparisons, so the indicator definitions drop out.
// Reconstruction restores each indicator from its defining comparison.
//
// With `keepBinary`, a clause stays when a comparison reads a `{0, 1}` column [BinaryColumnSubstitution]
// would turn into a literal: kept reified, it stays a Boolean clause that search branches on and conflict
// analysis learns from, instead of holding the column in the integer lane.
//
// Not solution-set preserving: dropped indicators are left unconstrained, so a complete enumerator would
// over-count.
internal object ComparisonClauseFold {
    private class IndexInterrupted : RuntimeException()

    // Folds sole-use reified comparison indicators into ComparisonClauses directly on PresolveMatrix,
    // querying matrix.occurrences.boolDegree directly with zero pass-private occurrence index.
    fun foldOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int> = emptySet(),
        keepBinary: Boolean = false,
        objectiveIntVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
    ): ComparisonClauseFoldResult {
        if (matrix.infeasible || matrix.numBoolVars == 0 || matrix.numIntVars == 0 || matrix.liveRowCount == 0) {
            matrix.syncCursor(cursor)
            return ComparisonClauseFoldResult(changed = false, interrupted = false)
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingIntCols(cursor)
        ) {
            return ComparisonClauseFoldResult(changed = false, interrupted = false)
        }
        if (control()) return ComparisonClauseFoldResult(changed = false, interrupted = true)

        val savedCursor = cursor.copy()
        return PresolveScan(control).use { scan ->
            if (scan.poll()) {
                return@use ComparisonClauseFoldResult(changed = false, interrupted = true)
            }
            val occ = matrix.occurrences
            val candidateClauses = IntArrayList()
            val seenClause = IntHashSet()

            fun collectPeerClause(aux: Int) {
                if (aux in objectiveBoolVars || occ.boolDegree(aux) != 2) return
                occ.forEachBoolSlot(aux, matrix, scan) { peerSlot ->
                    val c = matrix.factorOrNull(peerSlot) as? Clause
                    if (c != null && c.literals.size >= 2 && seenClause.add(peerSlot)) {
                        candidateClauses.add(peerSlot)
                    }
                    true
                }
            }

            if (!cursor.hasVisitedSlots) {
                for (slot in 0 until matrix.slotCount) {
                    if ((slot and 63) == 0 && scan.poll()) {
                        cursor.restoreFrom(savedCursor)
                        return@use ComparisonClauseFoldResult(changed = false, interrupted = true)
                    }
                    val row = matrix.rowOrNull(slot) ?: continue
                    if (row.isUnconditional || !row.isIntOnly) continue
                    collectPeerClause(row.activator)
                }
            } else {
                val touchedIds = matrix.drainChangedSlotIds(cursor, scan)
                var anyTombstoned = false
                for (slot in touchedIds) {
                    if (!matrix.isLive(slot)) {
                        anyTombstoned = true
                        continue
                    }
                    val c = matrix.factorOrNull(slot) as? Clause
                    if (c != null && c.literals.size >= 2 && seenClause.add(slot)) {
                        candidateClauses.add(slot)
                        continue
                    }
                    val row = matrix.rowOrNull(slot)
                    if (row != null && !row.isUnconditional && row.isIntOnly) {
                        collectPeerClause(row.activator)
                    }
                }
                val dirtyInts = matrix.drainChangedIntCols(cursor, scan)
                for (v in dirtyInts) {
                    if (scan.poll()) {
                        cursor.restoreFrom(savedCursor)
                        return@use ComparisonClauseFoldResult(changed = false, interrupted = true)
                    }
                    occ.forEachIntSlot(v, matrix, scan) { slot ->
                        val row = matrix.rowOrNull(slot)
                        if (row != null && !row.isUnconditional && row.isIntOnly) {
                            collectPeerClause(row.activator)
                        }
                        true
                    }
                }
                if (anyTombstoned) {
                    for (slot in 0 until matrix.slotCount) {
                        if ((slot and 63) == 0 && scan.poll()) {
                            cursor.restoreFrom(savedCursor)
                            return@use ComparisonClauseFoldResult(changed = false, interrupted = true)
                        }
                        val row = matrix.rowOrNull(slot) ?: continue
                        if (row.isUnconditional || !row.isIntOnly) continue
                        collectPeerClause(row.activator)
                    }
                }
            }

            if (candidateClauses.isEmpty()) {
                matrix.syncCursor(cursor)
                return@use ComparisonClauseFoldResult(changed = false, interrupted = false)
            }

            val orderedClauses = candidateClauses.toIntArray().also { it.sort() }
            val substitutable = if (keepBinary) {
                lazy(LazyThreadSafetyMode.NONE) {
                    BinaryColumnSubstitution.substitutableColumnsOnMatrix(matrix, objectiveIntVars, scan)
                }
            } else {
                null
            }
            var changed = false
            var interrupted = false
            val allRebuilds = ArrayList<RebuildStep>()

            for (clauseSlot in orderedClauses) {
                if (scan.poll()) {
                    interrupted = true
                    break
                }
                val clause = matrix.factorOrNull(clauseSlot) as? Clause ?: continue
                if (clause.literals.size < 2) continue
                scan.charge(FOLD_WORK_WEIGHT * (1L + clause.literals.size))
                val folded = foldMatrixClause(
                    matrix, clauseSlot, clause, objectiveBoolVars, substitutable, scan,
                ) ?: continue
                if (scan.poll()) {
                    interrupted = true
                    break
                }
                matrix.tombstone(clauseSlot, scan)
                for (defSlot in folded.second) matrix.tombstone(defSlot, scan)
                matrix.addFactor(folded.first, implied = false, control = scan)
                allRebuilds.addAll(folded.third)
                changed = true
            }

            if (allRebuilds.isNotEmpty()) {
                matrix.pushRebuild(SourceRebuilds(allRebuilds))
            }
            if (interrupted) {
                cursor.restoreFrom(savedCursor)
            } else {
                matrix.syncCursor(cursor)
            }
            ComparisonClauseFoldResult(changed = changed, interrupted = interrupted)
        }
    }

    private fun foldMatrixClause(
        matrix: PresolveMatrix,
        clauseSlot: Int,
        clause: Clause,
        objectiveBoolVars: Set<Int>,
        substitutable: Lazy<BooleanArray?>?,
        scan: ExecutionControl,
    ): Triple<ComparisonClause, IntArray, List<RebuildStep>>? {
        val columns = matrix.columns
        val occ = matrix.occurrences
        val vars = IntArrayList()
        val ops = ArrayList<LinearOp>()
        val consts = LongArrayList()
        val consumed = IntArrayList()
        val rebuilds = ArrayList<RebuildStep>()
        val seen = IntHashSet()
        for (lit in clause.literals) {
            val aux = Lit.variable(lit)
            if (aux >= matrix.numBoolVars || !seen.add(aux)) return null
            if (occ.boolDegree(aux) != 2) return null
            if (aux in objectiveBoolVars) return null
            val slots = matrix.liveBoolSlots(aux, scan)
            if (slots.size != 2) return null
            val defSlot = if (slots[0] ==
                clauseSlot) slots[1] else if (slots[1] == clauseSlot) slots[0] else return null
            val defRow = matrix.readRow(defSlot, scan) ?: return null
            if (defRow.activator != aux) return null
            val comp = singleVarMatrixComparison(defRow, columns) ?: return null
            val v = comp.first
            if (columns.isIntClosed(v) && columns.intLower(v) == 0L && columns.intUpper(v) == 1L &&
                substitutable?.value?.get(v) == true
            ) {
                return null
            }
            rebuilds.add(RebuildStep.ComparisonValue(aux, v, comp.second, comp.third))
            val lifted = if (Lit.isPositive(lit)) comp else negate(comp) ?: return null
            vars.add(lifted.first)
            ops.add(lifted.second)
            consts.add(lifted.third)
            consumed.add(defSlot)
        }
        return Triple(
            ComparisonClause(vars.toIntArray(), ops.toTypedArray(), consts.toLongArray()),
            consumed.toIntArray(),
            rebuilds,
        )
    }

    private fun singleVarMatrixComparison(row: MatrixRow, columns: MatrixColumns): Triple<Int, LinearOp, Long>? {
        if (row !is MatrixRow.LongRow || row.isUnconditional || !row.isIntOnly) return null
        if (row.lowerStrict || row.upperStrict || row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) {
            return null
        }
        val op: LinearOp
        var bound: Long
        when {
            row.excluded -> {
                op = LinearOp.NE
                bound = row.lower
            }
            row.hasLower && row.hasUpper && row.lower == row.upper -> {
                op = LinearOp.EQ
                bound = row.lower
            }
            row.hasUpper && !row.hasLower -> {
                op = LinearOp.LE
                bound = row.upper
            }
            row.hasLower && !row.hasUpper -> {
                op = LinearOp.GE
                bound = row.lower
            }
            else -> return null
        }
        var freeVar = -1
        var freeCoeff = 0L
        try {
            for (i in 0 until row.size) {
                val v = Term.intVar(row.refs[i])
                if (columns.isIntFixed(v)) {
                    bound = subExact(bound, mulExact(row.coeffs[i], columns.intFixedValue(v)))
                } else if (freeVar < 0) {
                    freeVar = v
                    freeCoeff = row.coeffs[i]
                } else {
                    return null
                }
            }
        } catch (_: CheckedLongOverflowException) {
            return null
        }
        return when {
            freeVar < 0 -> null
            freeCoeff == 1L -> Triple(freeVar, op, bound)
            freeCoeff == -1L && bound != Long.MIN_VALUE -> Triple(freeVar, op.flipSign(), -bound)
            else -> null
        }
    }

    // Root-propagated domains pin more columns than the declarations do.
    fun fold(
        problem: BakedProblem,
        objectiveBoolVars: Set<Int> = emptySet(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        keepBinary: Boolean = false,
        objectiveIntVars: Set<Int> = emptySet(),
        occurrences: PresolveOccurrenceIndex? = null,
    ): PassDelta {
        val ranges = ColumnRanges.of(problem.rootIntDomainsInPlace)
        val substitutable =
            if (keepBinary) problem.substitutableColumns(ranges, objectiveIntVars, occurrences?.let {
                { it.denseIntegers(problem.factors) }
            }) else null
        return foldAll(problem, ranges, objectiveBoolVars, cancellation, substitutable) {
            occurrences?.booleanUses() ?: booleanFactorUses(problem.numBoolVars, problem.factors.asList())
        }.asPassDelta(problem.rootIntDomainsInPlace)
    }

    // Only declaration-fixed terms move to the bound; an open column keeps its term, so the row declines
    // rather than being read at an invented endpoint.
    fun foldSource(
        problem: Problem,
        objectiveBoolVars: Set<Int> = emptySet(),
        cancellation: ExecutionControl = ExecutionControl.Never,
        keepBinary: Boolean = false,
        objectiveIntVars: Set<Int> = emptySet(),
        occurrences: PresolveOccurrenceIndex? = null,
    ): SourceDelta = ScanMeter(cancellation).use { scan ->
        val ranges = ColumnRanges.of(problem.intBounds)
        val substitutable =
            if (keepBinary) problem.substitutableColumns(ranges, objectiveIntVars, occurrences?.let {
                { it.denseIntegers(problem.factors, scan) ?: throw IndexInterrupted() }
            }) else null
        try {
            foldAll(problem, ranges, objectiveBoolVars, cancellation, substitutable) {
                if (occurrences == null) booleanFactorUses(problem.numBoolVars, problem.factors.asList())
                else occurrences.booleanUses(scan) ?: throw IndexInterrupted()
            }
        } catch (_: IndexInterrupted) {
            cancellation()
            SourceDelta()
        }
    }

    private fun Problem.substitutableColumns(
        ranges: ColumnRanges,
        objectiveIntVars: Set<Int>,
        occurrence: (() -> SharedIntOccurrence)?,
    ): Lazy<BooleanArray?> = lazy(LazyThreadSafetyMode.NONE) {
        BinaryColumnSubstitution.substitutableColumns(factors, numIntVars, ranges, objectiveIntVars, occurrence)
    }

    private fun foldAll(
        problem: Problem,
        ranges: ColumnRanges,
        objectiveBoolVars: Set<Int>,
        cancellation: ExecutionControl,
        substitutable: Lazy<BooleanArray?>?,
        booleanUses: () -> IntArray,
    ): SourceDelta {
        val factors = problem.factors
        // A consumed definition must be equivalent to its single reified row.
        val defByAux = MutableIntObjectMap<Pair<Int, LinearRow>>()
        for (i in factors.indices) {
            if (factors[i] is Clause) continue
            val row = (factors[i].linearForm as? LinearForm.Conjunction)?.rows?.singleOrNull() ?: continue
            if (row.activator != LinearRow.ALWAYS) defByAux.put(row.activator, i to row)
        }
        if (defByAux.isEmpty()) return SourceDelta()

        // A factor can read an indicator in another engine even when it has no CP propagator.
        val uses = booleanUses()

        val dropped = IntArrayList()
        val added = ArrayList<Factor>()
        val rebuilds = ArrayList<RebuildStep>()
        for (i in factors.indices) {
            val f = factors[i]
            if (f !is Clause || f.literals.size < 2) continue
            cancellation.charge(FOLD_WORK_WEIGHT * (1L + f.literals.size))
            foldClause(f, defByAux, uses, objectiveBoolVars, ranges, substitutable)?.let { (clause, consumed, steps) ->
                dropped.add(i)
                for (c in consumed) dropped.add(c)
                added.add(clause)
                rebuilds.addAll(steps)
            }
        }
        return SourceDelta(dropped.toIntArray(), added, rebuild = SourceRebuilds(rebuilds))
    }

    private fun foldClause(
        clause: Clause,
        defByAux: MutableIntObjectMap<Pair<Int, LinearRow>>,
        uses: IntArray,
        objectiveBoolVars: Set<Int>,
        ranges: ColumnRanges,
        substitutable: Lazy<BooleanArray?>?,
    ): Triple<ComparisonClause, IntArray, List<RebuildStep>>? {
        val vars = IntArrayList()
        val ops = ArrayList<LinearOp>()
        val consts = LongArrayList()
        val consumed = IntArrayList()
        val rebuilds = ArrayList<RebuildStep>()
        val seen = IntHashSet()
        for (lit in clause.literals) {
            val v = Lit.variable(lit)
            // A repeated indicator in one clause would drop its reified def twice; decline conservatively.
            if (!seen.add(v)) return null
            if (uses[v] != 2) return null
            // An objective weight prices the indicator, which the fold would leave unconstrained.
            if (v in objectiveBoolVars) return null
            val def = defByAux[v] ?: return null
            val comp = singleVarComparison(def.second, ranges) ?: return null
            if (ranges.isBinary(comp.first) && substitutable?.value?.get(comp.first) == true) return null
            rebuilds.add(RebuildStep.ComparisonValue(v, comp.first, comp.second, comp.third))
            val lifted = if (Lit.isPositive(lit)) comp else negate(comp) ?: return null
            vars.add(lifted.first)
            ops.add(lifted.second)
            consts.add(lifted.third)
            consumed.add(def.first)
        }
        return Triple(
            ComparisonClause(vars.toIntArray(), ops.toTypedArray(), consts.toLongArray()),
            consumed.toIntArray(),
            rebuilds,
        )
    }

    // Reduces a reified row to `(var, op, const)`, substituting fixed variables into the bound. Null unless
    // exactly one variable stays free with coefficient ±1 and the bound fits in Long.
    private fun singleVarComparison(r: LinearRow, ranges: ColumnRanges): Triple<Int, LinearOp, Long>? {
        val row = r.constants as? IntegerConstants ?: return null
        if (r.strict || !r.isIntegerOnly) return null
        var freeVar = -1
        var freeCoeff = 0L
        var bound = row.bound
        try {
            for (i in 0 until r.size) {
                val v = Term.intVar(r.ref(i))
                if (ranges.isFixed(v)) {
                    bound = subExact(bound, mulExact(row.coeff(i), ranges.min(v)))
                } else if (freeVar < 0) {
                    freeVar = v
                    freeCoeff = row.coeff(i)
                } else {
                    return null
                }
            }
        } catch (_: CheckedLongOverflowException) {
            return null
        }
        // Every term fixed (freeVar < 0) is a constant relation, not a comparison literal.
        return when {
            freeVar < 0 -> null
            freeCoeff == 1L -> Triple(freeVar, r.relation, bound)
            freeCoeff == -1L && bound != Long.MIN_VALUE -> Triple(freeVar, r.relation.flipSign(), -bound)
            else -> null
        }
    }

    private fun LinearOp.flipSign(): LinearOp = when (this) {
        LinearOp.LE -> LinearOp.GE
        LinearOp.GE -> LinearOp.LE
        LinearOp.EQ -> LinearOp.EQ
        LinearOp.NE -> LinearOp.NE
    }

    private fun negate(lit: Triple<Int, LinearOp, Long>): Triple<Int, LinearOp, Long>? {
        val (v, op, c) = lit
        return when (op) {
            LinearOp.LE -> if (c == Long.MAX_VALUE) null else Triple(v, LinearOp.GE, c + 1)
            LinearOp.GE -> if (c == Long.MIN_VALUE) null else Triple(v, LinearOp.LE, c - 1)
            LinearOp.EQ -> Triple(v, LinearOp.NE, c)
            LinearOp.NE -> Triple(v, LinearOp.EQ, c)
        }
    }

    private fun ColumnRanges.isFixed(v: Int): Boolean = hasLower(v) && hasUpper(v) && min(v) == max(v)

    private const val FOLD_WORK_WEIGHT = 10L
}
