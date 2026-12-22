package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.presolve.BinaryColumnSubstitution
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.RebuildStep
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact

internal class ComparisonClauseFoldResult(
    val changed: Boolean,
    val interrupted: Boolean,
)

// Folds the reified encoding of a comparison disjunction into one `ComparisonClause`. A clause whose
// indicators are each the sole-use aux of a single-variable reified comparison (`b ⇔ (c·x ⟨op⟩ k)`,
// `|c| = 1`) is exactly the disjunction of those comparisons, so the indicator definitions drop out.
// Reconstruction restores each indicator from its defining comparison.
//
// With `keepBinary`, a clause stays when a comparison reads a `{0, 1}` column `BinaryColumnSubstitution`
// would turn into a literal: kept reified, it stays a Boolean clause that search branches on and conflict
// analysis learns from, instead of holding the column in the integer lane.
//
// An indicator that only implies its comparison (`b ⇒ (c·x ⟨op⟩ k)`) folds the same way under `foldImplied`, but
// reconstruction then never returns the solutions that leave it false while the comparison holds.
//
// Not solution-set preserving: dropped indicators are left unconstrained, so a complete enumerator would
// over-count.
internal object ComparisonClauseFold {
    // Folds sole-use reified comparison indicators into ComparisonClauses directly on PresolveMatrix,
    // querying matrix.occurrences.boolDegree directly with zero pass-private occurrence index.
    fun foldOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        objectiveBoolVars: Set<Int> = emptySet(),
        keepBinary: Boolean = false,
        objectiveIntVars: Set<Int> = emptySet(),
        control: ExecutionControl = ExecutionControl.Never,
        foldImplied: Boolean = true,
    ): ComparisonClauseFoldResult {
        if (matrix.infeasible || matrix.numBoolVars == 0 || matrix.numIntVars == 0) {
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

            fun collectSlot(slot: Int) {
                val row = matrix.rowOrNull(slot)
                if (row != null) {
                    if (!row.isUnconditional && row.isIntOnly) collectPeerClause(row.activator)
                    return
                }
                val implied = matrix.factorOrNull(slot) as? Linear
                if (foldImplied && implied != null && implied.isImpliedIntegerRow) {
                    collectPeerClause(implied.activatorBoolVar)
                }
            }

            if (!cursor.hasVisitedSlots) {
                for (slot in 0 until matrix.slotCount) {
                    if ((slot and 63) == 0 && scan.poll()) {
                        cursor.restoreFrom(savedCursor)
                        return@use ComparisonClauseFoldResult(changed = false, interrupted = true)
                    }
                    collectSlot(slot)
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
                    collectSlot(slot)
                }
                val dirtyInts = matrix.drainChangedIntCols(cursor, scan)
                for (v in dirtyInts) {
                    if (scan.poll()) {
                        cursor.restoreFrom(savedCursor)
                        return@use ComparisonClauseFoldResult(changed = false, interrupted = true)
                    }
                    occ.forEachIntSlot(v, matrix, scan) { slot ->
                        collectSlot(slot)
                        true
                    }
                }
                if (anyTombstoned) {
                    for (slot in 0 until matrix.slotCount) {
                        if ((slot and 63) == 0 && scan.poll()) {
                            cursor.restoreFrom(savedCursor)
                            return@use ComparisonClauseFoldResult(changed = false, interrupted = true)
                        }
                        collectSlot(slot)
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
                    matrix, clauseSlot, clause, objectiveBoolVars, substitutable, foldImplied, scan,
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
        foldImplied: Boolean,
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
            val defRow = matrix.readRow(defSlot, scan)
            val comp: Triple<Int, LinearOp, Long>
            val lifted: Triple<Int, LinearOp, Long>
            val rebuildComp: Triple<Int, LinearOp, Long>
            if (defRow != null) {
                if (defRow.activator != aux) return null
                comp = singleVarMatrixComparison(defRow, columns) ?: return null
                lifted = if (Lit.isPositive(lit)) comp else negate(comp) ?: return null
                rebuildComp = comp
            } else {
                if (!foldImplied) return null
                val implied = matrix.factorOrNull(defSlot) as? Linear ?: return null
                if (!implied.isImpliedIntegerRow || implied.activatorLit != lit) return null
                comp = singleVarImpliedComparison(implied, columns) ?: return null
                lifted = comp
                rebuildComp = if (Lit.isPositive(lit)) comp else negate(comp) ?: return null
            }
            val v = comp.first
            if (columns.isIntClosed(v) && columns.intLower(v) == 0L && columns.intUpper(v) == 1L &&
                substitutable?.value?.get(v) == true
            ) {
                return null
            }
            rebuilds.add(RebuildStep.ComparisonValue(aux, v, rebuildComp.second, rebuildComp.third))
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

    private fun singleVarImpliedComparison(factor: Linear, columns: MatrixColumns): Triple<Int, LinearOp, Long>? {
        val c = factor.integerConstants ?: return null
        var bound = c.bound
        var freeVar = -1
        var freeCoeff = 0L
        try {
            for (i in factor.vars.indices) {
                val v = factor.vars[i]
                if (columns.isIntFixed(v)) {
                    bound = subExact(bound, mulExact(c.coeff(i), columns.intFixedValue(v)))
                } else if (freeVar < 0) {
                    freeVar = v
                    freeCoeff = c.coeff(i)
                } else {
                    return null
                }
            }
        } catch (_: CheckedLongOverflowException) {
            return null
        }
        return when {
            freeVar < 0 -> null
            freeCoeff == 1L -> Triple(freeVar, factor.op, bound)
            freeCoeff == -1L && bound != Long.MIN_VALUE -> Triple(freeVar, factor.op.flipSign(), -bound)
            else -> null
        }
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

    private const val FOLD_WORK_WEIGHT = 10L
}
