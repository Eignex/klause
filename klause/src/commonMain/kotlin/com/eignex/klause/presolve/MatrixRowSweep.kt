package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.ir.intdomain.boundRestrictionWork
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RowGcds
import com.eignex.klause.util.equalityIsIndivisible
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.gcdMagnitude
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLongExact
import com.eignex.util.numbers.unaryMinus
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

// Controls which per-row rules run during a fused MatrixRowSweep visit.
internal data class RowSweepOptions(
    val foldFixed: Boolean = true,
    val tightenActivity: Boolean = true,
    val strengthenCoefficients: Boolean = true,
    val reduceDiophantine: Boolean = true,
    val carveSmallDomains: Boolean = true,
    val maxRevisitsPerRow: Int = DEFAULT_MAX_REVISITS,
) {
    companion object {
        internal const val DEFAULT_MAX_REVISITS = 4
    }
}

// Outcome of one MatrixRowSweep invocation.
internal class RowSweepResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

// Fused changed-row sweep directly over PresolveMatrix.
// Round 1 visits all live linear rows (and indicator / relaxation factor slots); later rounds
// drain only rows dirtied since the caller's MatrixChangeCursor and iterate newly dirtied rows
// up to a bounded fixpoint. Every row visit applies fixed-column substitution and bound folding,
// Bool/Int/Real interval activity bound tightening, GCD reduction with bounded-integer coefficient
// clamping, and Diophantine modular tightening in one fused visit.
internal object MatrixRowSweep {
    private const val DIOPHANTINE_SIZE_CAP = 4096L
    private const val POLL_STRIDE = 64
    private const val HALF_LONG_LIMIT = 1L shl 31
    private const val SAFE_INT_DOUBLE_LIMIT = 4.5e15
    private const val HIGHAM_U = 1.2e-16
    private const val REAL_MIN_ABS_IMPROVEMENT = 1e-9
    private const val REAL_MIN_REL_IMPROVEMENT = 1e-6

    fun sweep(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        options: RowSweepOptions = RowSweepOptions(),
        control: ExecutionControl = ExecutionControl.Never,
    ): RowSweepResult {
        if (matrix.infeasible) return RowSweepResult(changed = false, infeasible = true, interrupted = false)
        if (control.presolveStopped()) return RowSweepResult(changed = false, infeasible = false, interrupted = true)

        val savedCursor = cursor.copy()
        val slotLogStart = matrix.changeLog.slotLogSize
        val boolLogStart = matrix.changeLog.boolColLogSize
        val intLogStart = matrix.changeLog.intColLogSize
        val realLogStart = matrix.changeLog.realColLogSize

        PresolveScan(control).use { scan ->
            if (scan.poll()) {
                return RowSweepResult(changed = false, infeasible = false, interrupted = true)
            }

            val queue = IntArrayList(64)
            val queued = DynamicBits(matrix.slotCount)
            var visitCounts = IntArray(maxOf(16, matrix.slotCount))

            fun ensureCapacity(slot: Int) {
                while (queued.size <= slot) queued.add(false)
                if (visitCounts.size <= slot) {
                    visitCounts = visitCounts.copyOf(maxOf(slot + 1, visitCounts.size * 2))
                }
            }

            fun enqueue(slot: Int) {
                if (!matrix.isLive(slot)) return
                if (!isSweepSlot(matrix, slot)) return
                ensureCapacity(slot)
                if (queued[slot] || visitCounts[slot] >= options.maxRevisitsPerRow) return
                queued.set(slot)
                queue.add(slot)
            }

            val pinnedBoolQueue = IntArrayList()
            val enqueuedPinnedBool = DynamicBits(matrix.numBoolVars)
            var pinnedBoolHead = 0

            fun enqueuePinnedBool(b: Int) {
                if (!options.foldFixed || !matrix.columns.isBoolPinned(b)) return
                while (enqueuedPinnedBool.size <= b) enqueuedPinnedBool.add(false)
                if (enqueuedPinnedBool[b]) return
                enqueuedPinnedBool.set(b)
                pinnedBoolQueue.add(b)
            }

            fun propagatePinnedBools(): Boolean {
                val cols = matrix.columns
                while (pinnedBoolHead < pinnedBoolQueue.size && !matrix.infeasible) {
                    if (scan.poll()) return false
                    val b = pinnedBoolQueue[pinnedBoolHead++]
                    var stopped = false
                    matrix.occurrences.forEachBoolSlot(b, matrix, scan) { slot ->
                        if (matrix.isRow(slot)) {
                            enqueue(slot)
                            return@forEachBoolSlot true
                        }
                        val clause = matrix.factorOrNull(slot) as? Clause ?: return@forEachBoolSlot true
                        val lits = clause.literals
                        val work = 1L + lits.size
                        if (!scan.fitsPresolveWork(work)) {
                            stopped = true
                            return@forEachBoolSlot false
                        }
                        scan.charge(work)
                        var satisfied = false
                        var unpinned = 0
                        var unitLit = 0
                        for (lit in lits) {
                            val assigned = cols.boolValueOrNull(Lit.variable(lit))
                            if (assigned == null) {
                                unpinned++
                                unitLit = lit
                                if (unpinned >= 2) break
                            } else if (assigned == Lit.isPositive(lit)) {
                                satisfied = true
                                break
                            }
                        }
                        if (!satisfied) {
                            if (unpinned == 0) {
                                matrix.markInfeasible()
                                return@forEachBoolSlot false
                            }
                            if (unpinned == 1) {
                                val uv = Lit.variable(unitLit)
                                val uval = Lit.isPositive(unitLit)
                                if (matrix.pinBool(uv, uval, scan)) enqueuePinnedBool(uv)
                                if (matrix.infeasible) return@forEachBoolSlot false
                            }
                        }
                        if (scan.poll()) {
                            stopped = true
                            return@forEachBoolSlot false
                        }
                        true
                    }
                    if (stopped) return false
                }
                return true
            }

            if (!cursor.hasVisitedSlots) {
                val initialSlots = matrix.drainChangedSlots(cursor, scan)
                matrix.syncCursor(cursor)
                for (slot in initialSlots) {
                    if (scan.poll()) {
                        cursor.restoreFrom(savedCursor)
                        return RowSweepResult(
                            changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                            infeasible = matrix.infeasible,
                            interrupted = true,
                        )
                    }
                    enqueue(slot)
                }
                if (options.foldFixed) {
                    for (b in 0 until matrix.numBoolVars) {
                        if (matrix.columns.isBoolPinned(b)) enqueuePinnedBool(b)
                    }
                }
            } else {
                val dirtySlots = matrix.drainChangedSlots(cursor, scan)
                for (slot in dirtySlots) enqueue(slot)
                val dirtyBools = matrix.drainChangedBoolCols(cursor, scan)
                for (b in dirtyBools) {
                    if (scan.poll()) {
                        cursor.restoreFrom(savedCursor)
                        return RowSweepResult(
                            changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                            infeasible = matrix.infeasible,
                            interrupted = true,
                        )
                    }
                    if (options.foldFixed && matrix.columns.isBoolPinned(b)) {
                        enqueuePinnedBool(b)
                        continue
                    }
                    matrix.occurrences.forEachBoolSlot(b, matrix, scan) { slot ->
                        if (matrix.isRow(slot)) enqueue(slot)
                        true
                    }
                }
                val dirtyInts = matrix.drainChangedIntCols(cursor, scan)
                for (v in dirtyInts) {
                    if (scan.poll()) {
                        cursor.restoreFrom(savedCursor)
                        return RowSweepResult(
                            changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                            infeasible = matrix.infeasible,
                            interrupted = true,
                        )
                    }
                    matrix.occurrences.forEachIntSlot(v, matrix, scan) { slot ->
                        if (isSweepSlot(matrix, slot)) enqueue(slot)
                        true
                    }
                }
                val dirtyReals = matrix.drainChangedRealCols(cursor, scan)
                for (r in dirtyReals) {
                    if (scan.poll()) {
                        cursor.restoreFrom(savedCursor)
                        return RowSweepResult(
                            changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                            infeasible = matrix.infeasible,
                            interrupted = true,
                        )
                    }
                    matrix.occurrences.forEachRealSlot(r, matrix, scan) { slot ->
                        if (matrix.isRow(slot)) enqueue(slot)
                        true
                    }
                }
            }

            // Watch cursor tracks mutations caused during this sweep so newly dirtied rows cascade to fixpoint.
            val watch = MatrixChangeCursor()
            matrix.syncCursor(watch)

            fun harvestNewlyDirtied(justVisitedSlot: Int): Boolean {
                val revisitSameForTwoSided = options.tightenActivity &&
                    matrix.rowOrNull(justVisitedSlot)?.let { isTwoSided(it) } == true
                for (slot in matrix.drainChangedSlots(watch, scan)) {
                    enqueue(slot)
                }
                for (b in matrix.drainChangedBoolCols(watch, scan)) {
                    if (scan.poll()) return false
                    if (options.foldFixed && matrix.columns.isBoolPinned(b)) {
                        enqueuePinnedBool(b)
                        continue
                    }
                    matrix.occurrences.forEachBoolSlot(b, matrix, scan) { slot ->
                        if (matrix.isRow(slot) && (slot != justVisitedSlot || revisitSameForTwoSided)) {
                            enqueue(slot)
                        }
                        true
                    }
                }
                for (v in matrix.drainChangedIntCols(watch, scan)) {
                    if (scan.poll()) return false
                    val revisitSame = (options.foldFixed && matrix.columns.isIntFixed(v)) || revisitSameForTwoSided
                    matrix.occurrences.forEachIntSlot(v, matrix, scan) { slot ->
                        if (isSweepSlot(matrix, slot) && (slot != justVisitedSlot || revisitSame)) {
                            enqueue(slot)
                        }
                        true
                    }
                }
                for (r in matrix.drainChangedRealCols(watch, scan)) {
                    if (scan.poll()) return false
                    val revisitSame = (options.foldFixed && matrix.columns.isRealFixed(r)) || revisitSameForTwoSided
                    matrix.occurrences.forEachRealSlot(r, matrix, scan) { slot ->
                        if (matrix.isRow(slot) && (slot != justVisitedSlot || revisitSame)) {
                            enqueue(slot)
                        }
                        true
                    }
                }
                return true
            }

            var head = 0
            while ((head < queue.size || pinnedBoolHead < pinnedBoolQueue.size) && !matrix.infeasible) {
                if (pinnedBoolHead < pinnedBoolQueue.size) {
                    if (!propagatePinnedBools()) {
                        cursor.restoreFrom(savedCursor)
                        return RowSweepResult(
                            changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                            infeasible = matrix.infeasible,
                            interrupted = true,
                        )
                    }
                    if (matrix.infeasible) {
                        matrix.syncCursor(cursor)
                        return RowSweepResult(changed = true, infeasible = true, interrupted = false)
                    }
                    if (head >= queue.size) continue
                }
                if (scan.poll()) {
                    cursor.restoreFrom(savedCursor)
                    return RowSweepResult(
                        changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                        infeasible = matrix.infeasible,
                        interrupted = true,
                    )
                }
                val slot = queue[head++]
                if (slot < queued.size) queued.clear(slot)
                if (!matrix.isLive(slot)) continue
                ensureCapacity(slot)
                if (visitCounts[slot] >= options.maxRevisitsPerRow) continue
                visitCounts[slot]++

                val completed = visitSlot(matrix, slot, options, scan)
                if (matrix.infeasible) {
                    matrix.syncCursor(cursor)
                    return RowSweepResult(changed = true, infeasible = true, interrupted = false)
                }
                if (!completed) {
                    cursor.restoreFrom(savedCursor)
                    return RowSweepResult(
                        changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                        infeasible = matrix.infeasible,
                        interrupted = true,
                    )
                }
                if (!harvestNewlyDirtied(slot)) {
                    cursor.restoreFrom(savedCursor)
                    return RowSweepResult(
                        changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                        infeasible = matrix.infeasible,
                        interrupted = true,
                    )
                }
            }

            matrix.syncCursor(cursor)
            return RowSweepResult(
                changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                infeasible = matrix.infeasible,
                interrupted = false,
            )
        }
    }

    private fun isTwoSided(row: MatrixRow): Boolean = when (row) {
        is MatrixRow.LongRow -> row.hasLower && row.hasUpper
        is MatrixRow.WideRow -> row.lower != null && row.upper != null
        is MatrixRow.DoubleRow -> row.lower.isFinite() && row.upper.isFinite()
    }

    private fun isSweepSlot(matrix: PresolveMatrix, slot: Int): Boolean {
        if (matrix.isRow(slot)) return true
        val factor = matrix.factorOrNull(slot) ?: return false
        if (factor is Clause) return false
        return matrix.isIndicatorSlot(slot) || factor.linearForm != null
    }

    private fun hasChangedSince(
        matrix: PresolveMatrix,
        slotStart: Int,
        boolStart: Int,
        intStart: Int,
        realStart: Int,
    ): Boolean = matrix.infeasible ||
        matrix.changeLog.slotLogSize > slotStart ||
        matrix.changeLog.boolColLogSize > boolStart ||
        matrix.changeLog.intColLogSize > intStart ||
        matrix.changeLog.realColLogSize > realStart

    // Returns true when the slot visit completed without interruption.
    private fun visitSlot(
        matrix: PresolveMatrix,
        slot: Int,
        options: RowSweepOptions,
        scan: PresolveScan,
    ): Boolean {
        val initialRow = matrix.readRow(slot, scan)
        if (initialRow == null) {
            val factor = matrix.factorOrNull(slot) ?: return true
            return visitNonLinearSlot(matrix, slot, factor, options, scan)
        }
        val columns = matrix.columns
        var curRow: MatrixRow = initialRow

        // (a) Fixed-column substitution and 0/1-variable bound folding.
        if (options.foldFixed) {
            val substituted = curRow.substituteFixed(columns)
            if (substituted !== curRow) {
                curRow = substituted
                if (curRow.size == 0 || (curRow.isUnconditional && curRow.size == 1)) {
                    matrix.replaceRow(slot, curRow, foldSingleVar = true, control = scan)
                    return !scan.stopped
                }
            } else if (curRow.size == 0 || (curRow.isUnconditional && curRow.size == 1)) {
                if (matrix.foldSlot(slot, scan)) {
                    return !scan.stopped
                }
            }
        }
        if (matrix.infeasible || !matrix.isLive(slot)) return !scan.stopped
        if (scan.poll()) return false

        // (b) Row activity computation and interval bound tightening across Bool, Int, and Real.
        if (options.tightenActivity && curRow.size >= 1) {
            when (val activityOutcome = applyActivityPass(matrix, slot, curRow, scan)) {
                ActivityOutcome.Infeasible -> {
                    matrix.markInfeasible()
                    return true
                }
                ActivityOutcome.Tombstone -> {
                    matrix.tombstone(slot, scan)
                    return !scan.stopped
                }
                ActivityOutcome.Interrupted -> return false
                is ActivityOutcome.Keep -> curRow = activityOutcome.row
            }
        }
        if (matrix.infeasible || !matrix.isLive(slot)) return !scan.stopped
        if (scan.poll()) return false

        // (c) GCD reduction and bounded-integer / knapsack coefficient clamping on unconditional integral rows.
        if (options.strengthenCoefficients && curRow.isUnconditional && curRow.size >= 1) {
            when (val strengthOutcome = applyStrengthenPass(matrix, curRow, scan)) {
                StrengthenOutcome.Infeasible -> {
                    matrix.markInfeasible()
                    return true
                }
                StrengthenOutcome.Tombstone -> {
                    matrix.tombstone(slot, scan)
                    return !scan.stopped
                }
                StrengthenOutcome.Interrupted -> return false
                is StrengthenOutcome.Keep -> curRow = strengthOutcome.row
            }
        }
        if (matrix.infeasible || !matrix.isLive(slot)) return !scan.stopped
        if (scan.poll()) return false

        // (d) Diophantine modular tightening on unconditional integral equalities.
        if (options.reduceDiophantine && curRow.isUnconditional && curRow.size >= 2) {
            if (!applyDiophantinePass(matrix, curRow, options.carveSmallDomains, scan)) return false
        }
        if (matrix.infeasible || !matrix.isLive(slot)) return !scan.stopped

        if (curRow !== initialRow) {
            matrix.replaceRow(slot, curRow, foldSingleVar = options.foldFixed, control = scan)
        }
        return !scan.stopped
    }

    // Handles LinearIndicator/LinearIntervalIndicator specialization and implied linear rows on non-linear factors.
    private fun visitNonLinearSlot(
        matrix: PresolveMatrix,
        slot: Int,
        factor: Factor,
        options: RowSweepOptions,
        scan: PresolveScan,
    ): Boolean {
        if (options.foldFixed && matrix.isIndicatorSlot(slot)) {
            matrix.substituteFixedInSlot(slot, scan)
            return !scan.stopped
        }
        val implied = factor.impliedLinearRows
        if (implied.isEmpty()) return true
        val columns = matrix.columns
        for (row in implied) {
            scan.charge(1L + row.size)
            PresolveMatrix.recordRowVisit(scan, 1L)
            if (scan.poll()) return false
            if (row.activator != LinearRow.ALWAYS || row.strict) continue
            val constants = row.constants as? IntegerConstants ?: continue
            var hasReal = false
            for (k in 0 until row.size) {
                if (Term.isReal(row.ref(k))) {
                    hasReal = true
                    break
                }
            }
            if (hasReal) continue
            val rowRelaxed = columns.semantics.relaxesRows(0)
            if (rowRelaxed && (columns.absTolerance >= 0.5 || columns.relTolerance > 0.0)) continue
            if (options.strengthenCoefficients && row.relation == LinearOp.EQ) {
                val g = PresolveShared.gcdOf(constants.coeffs)
                if (equalityIsIndivisible(constants.bound, g)) {
                    matrix.markInfeasible()
                    return true
                }
            }
            if (options.reduceDiophantine && row.relation == LinearOp.EQ && row.size >= 2) {
                val mRow = PresolveMatrixCodec.rowFromLinearRow(row)
                if (!applyDiophantinePass(matrix, mRow, options.carveSmallDomains, scan)) return false
                if (matrix.infeasible) return true
            }
        }
        // Single-row custom Conjunction factor (not a concrete linear class ingested as MatrixRow):
        // strengthen in place only when safe and requested.
        if (options.strengthenCoefficients && factor.linearForm is LinearForm.Conjunction && implied.size == 1) {
            val single = implied[0]
            if (single.activator == LinearRow.ALWAYS && !single.strict && single.constants is IntegerConstants) {
                val mRow = PresolveMatrixCodec.rowFromLinearRow(single)
                if (!mRow.hasReals && mRow.size >= 1) {
                    when (val outcome = applyStrengthenPass(matrix, mRow, scan)) {
                        StrengthenOutcome.Infeasible -> {
                            matrix.markInfeasible()
                            return true
                        }
                        StrengthenOutcome.Tombstone -> {
                            matrix.tombstone(slot, scan)
                            return !scan.stopped
                        }
                        StrengthenOutcome.Interrupted -> return false
                        is StrengthenOutcome.Keep -> {
                            if (outcome.row !== mRow) {
                                val wasImplied = matrix.isImplied(slot)
                                matrix.tombstone(slot, scan)
                                matrix.addRow(
                                    row = outcome.row,
                                    implied = wasImplied,
                                    origin = null,
                                    foldSingleVar = options.foldFixed,
                                    control = scan,
                                )
                            }
                        }
                    }
                }
            }
        }
        return !scan.stopped
    }

    // --- Rule (b): Activity computation and interval bound tightening ---

    private sealed interface ActivityOutcome {
        data object Infeasible : ActivityOutcome
        data object Tombstone : ActivityOutcome
        data object Interrupted : ActivityOutcome
        class Keep(val row: MatrixRow) : ActivityOutcome
    }

    private fun applyActivityPass(
        matrix: PresolveMatrix,
        slot: Int,
        row: MatrixRow,
        scan: PresolveScan,
    ): ActivityOutcome {
        val columns = matrix.columns
        val rowRelaxed = columns.semantics.relaxesRows(row.realCount)
        if (rowRelaxed) {
            return applyNumericalActivity(matrix, row, scan)
        }
        return when {
            !row.hasReals && row is MatrixRow.LongRow -> applyExactLongActivity(matrix, slot, row, scan)
            !row.hasReals && row is MatrixRow.WideRow -> applyExactWideActivity(matrix, row, scan)
            else -> applyExactFractionActivity(matrix, row, scan)
        }
    }

    private fun applyExactLongActivity(
        matrix: PresolveMatrix,
        slot: Int,
        row: MatrixRow.LongRow,
        scan: PresolveScan,
    ): ActivityOutcome {
        val columns = matrix.columns
        val n = row.size
        if (row.hasLower && row.hasUpper && row.lower > row.upper) {
            return handleViolatedRow(matrix, row, scan)
        }

        var minSum = 0L
        var maxSum = 0L
        var infMinCount = 0
        var infMinIdx = -1
        var infMaxCount = 0
        var infMaxIdx = -1
        val termMin = LongArray(n)
        val termMax = LongArray(n)

        for (k in 0 until n) {
            if ((k and (POLL_STRIDE - 1)) == 0 && scan.poll()) return ActivityOutcome.Interrupted
            val c = row.coeffs[k]
            val ref = row.refs[k]
            var hasLo = true
            var hasHi = true
            var lo = 0L
            var hi = 1L
            if (Term.isBool(ref)) {
                val v = Lit.variable(Term.lit(ref))
                val bv = columns.boolValueOrNull(v)
                if (bv != null) {
                    lo = if (bv) 1L else 0L
                    hi = lo
                }
            } else {
                val v = Term.intVar(ref)
                hasLo = columns.hasIntLower(v)
                hasHi = columns.hasIntUpper(v)
                if (hasLo) lo = columns.intLower(v)
                if (hasHi) hi = columns.intUpper(v)
            }
            if (c > 0L) {
                if (!hasLo) {
                    infMinCount++
                    infMinIdx = k
                } else {
                    val prod = mulExactOrNull(c, lo)
                        ?: return applyExactWideActivity(matrix, row.toWide(), scan)
                    termMin[k] = prod
                    minSum = addExactOrNull(minSum, prod)
                        ?: return applyExactWideActivity(matrix, row.toWide(), scan)
                }
                if (!hasHi) {
                    infMaxCount++
                    infMaxIdx = k
                } else {
                    val prod = mulExactOrNull(c, hi)
                        ?: return applyExactWideActivity(matrix, row.toWide(), scan)
                    termMax[k] = prod
                    maxSum = addExactOrNull(maxSum, prod)
                        ?: return applyExactWideActivity(matrix, row.toWide(), scan)
                }
            } else {
                if (!hasHi) {
                    infMinCount++
                    infMinIdx = k
                } else {
                    val prod = mulExactOrNull(c, hi)
                        ?: return applyExactWideActivity(matrix, row.toWide(), scan)
                    termMin[k] = prod
                    minSum = addExactOrNull(minSum, prod)
                        ?: return applyExactWideActivity(matrix, row.toWide(), scan)
                }
                if (!hasLo) {
                    infMaxCount++
                    infMaxIdx = k
                } else {
                    val prod = mulExactOrNull(c, lo)
                        ?: return applyExactWideActivity(matrix, row.toWide(), scan)
                    termMax[k] = prod
                    maxSum = addExactOrNull(maxSum, prod)
                        ?: return applyExactWideActivity(matrix, row.toWide(), scan)
                }
            }
        }
        scan.charge(n.toLong())

        if (row.excluded) {
            val vacuous = (infMinCount == 0 && minSum > row.lower) || (infMaxCount == 0 && maxSum < row.lower)
            if (vacuous) return handleVacuousRow(matrix, row, scan)
            if (infMinCount == 0 && infMaxCount == 0 && minSum == row.lower && maxSum == row.lower) {
                return handleViolatedRow(matrix, row, scan)
            }
            return ActivityOutcome.Keep(row)
        }

        val lowerViolated = row.hasLower && infMaxCount == 0 && maxSum < row.lower
        val upperViolated = row.hasUpper && infMinCount == 0 && minSum > row.upper
        if (lowerViolated || upperViolated) {
            return handleViolatedRow(matrix, row, scan)
        }

        val lowerVacuous = !row.hasLower || (infMinCount == 0 && minSum >= row.lower)
        val upperVacuous = !row.hasUpper || (infMaxCount == 0 && maxSum <= row.upper)
        if (lowerVacuous && upperVacuous) {
            return handleVacuousRow(matrix, row, scan)
        }

        if (!row.isUnconditional) return ActivityOutcome.Keep(row)

        var outRow = row
        val isCardinalityOrigin = row.isBoolOnly &&
            matrix.originOrNull(slot) is com.eignex.klause.factor.bool.Cardinality
        if (row.hasLower && row.hasUpper && !isCardinalityOrigin) {
            if (lowerVacuous) {
                outRow = MatrixRow.LongRow(
                    refs = row.refs, coeffs = row.coeffs,
                    hasLower = false, lower = 0L, hasUpper = true, upper = row.upper,
                    lowerStrict = false, upperStrict = row.upperStrict, excluded = false,
                    activator = row.activator, lowerDivisor = BIG_ONE, upperDivisor = row.upperDivisor,
                )
            } else if (upperVacuous) {
                outRow = MatrixRow.LongRow(
                    refs = row.refs, coeffs = row.coeffs,
                    hasLower = true, lower = row.lower, hasUpper = false, upper = 0L,
                    lowerStrict = row.lowerStrict, upperStrict = false, excluded = false,
                    activator = row.activator, lowerDivisor = row.lowerDivisor, upperDivisor = BIG_ONE,
                )
            }
        }

        // Tighten columns from upper side: sum c_k x_k <= upper.
        if (outRow.hasUpper && infMinCount <= 1) {
            val start = if (infMinCount == 1) infMinIdx else 0
            val end = if (infMinCount == 1) infMinIdx + 1 else n
            for (k in start until end) {
                if (matrix.infeasible) return ActivityOutcome.Infeasible
                val otherMin = if (infMinCount == 1) {
                    minSum
                } else {
                    subExactOrNull(minSum, termMin[k]) ?: continue
                }
                val rem = subExactOrNull(outRow.upper, otherMin) ?: continue
                if (!tightenDiscreteUpper(matrix, outRow.refs[k], outRow.coeffs[k], rem, scan)) {
                    return ActivityOutcome.Infeasible
                }
            }
        }

        // Tighten columns from lower side: sum c_k x_k >= lower.
        if (!matrix.infeasible && outRow.hasLower && infMaxCount <= 1) {
            val start = if (infMaxCount == 1) infMaxIdx else 0
            val end = if (infMaxCount == 1) infMaxIdx + 1 else n
            for (k in start until end) {
                if (matrix.infeasible) return ActivityOutcome.Infeasible
                val otherMax = if (infMaxCount == 1) {
                    maxSum
                } else {
                    subExactOrNull(maxSum, termMax[k]) ?: continue
                }
                val rem = subExactOrNull(outRow.lower, otherMax) ?: continue
                if (!tightenDiscreteLower(matrix, outRow.refs[k], outRow.coeffs[k], rem, scan)) {
                    return ActivityOutcome.Infeasible
                }
            }
        }

        return if (matrix.infeasible) ActivityOutcome.Infeasible else ActivityOutcome.Keep(outRow)
    }

    // Enforces c * x <= rem on a Bool or Int column. Returns false on infeasibility.
    private fun tightenDiscreteUpper(
        matrix: PresolveMatrix,
        ref: Int,
        c: Long,
        rem: Long,
        scan: PresolveScan,
    ): Boolean {
        if (Term.isBool(ref)) {
            val b = Lit.variable(Term.lit(ref))
            val ok0 = 0L <= rem
            val ok1 = c <= rem
            if (!ok0 && !ok1) return false
            if (!ok0) matrix.pinBool(b, true, scan)
            else if (!ok1) matrix.pinBool(b, false, scan)
            return !matrix.infeasible
        }
        val v = Term.intVar(ref)
        if (c > 0L) {
            val cand = floorDivLong(rem, c) ?: return true
            matrix.tightenIntUpper(v, cand, scan)
        } else {
            val cand = ceilDivLong(rem, c) ?: return true
            matrix.tightenIntLower(v, cand, scan)
        }
        return !matrix.infeasible
    }

    // Enforces c * x >= rem on a Bool or Int column. Returns false on infeasibility.
    private fun tightenDiscreteLower(
        matrix: PresolveMatrix,
        ref: Int,
        c: Long,
        rem: Long,
        scan: PresolveScan,
    ): Boolean {
        if (Term.isBool(ref)) {
            val b = Lit.variable(Term.lit(ref))
            val ok0 = 0L >= rem
            val ok1 = c >= rem
            if (!ok0 && !ok1) return false
            if (!ok0) matrix.pinBool(b, true, scan)
            else if (!ok1) matrix.pinBool(b, false, scan)
            return !matrix.infeasible
        }
        val v = Term.intVar(ref)
        if (c > 0L) {
            val cand = ceilDivLong(rem, c) ?: return true
            matrix.tightenIntLower(v, cand, scan)
        } else {
            val cand = floorDivLong(rem, c) ?: return true
            matrix.tightenIntUpper(v, cand, scan)
        }
        return !matrix.infeasible
    }

    private fun applyExactWideActivity(
        matrix: PresolveMatrix,
        row: MatrixRow.WideRow,
        scan: PresolveScan,
    ): ActivityOutcome {
        val columns = matrix.columns
        val n = row.size
        if (row.hasLower && row.hasUpper && checkNotNull(row.lower) > checkNotNull(row.upper)) {
            return handleViolatedRow(matrix, row, scan)
        }

        var minSum = BIG_ZERO
        var maxSum = BIG_ZERO
        var infMinCount = 0
        var infMinIdx = -1
        var infMaxCount = 0
        var infMaxIdx = -1
        val termMin = arrayOfNulls<BigInt>(n)
        val termMax = arrayOfNulls<BigInt>(n)

        for (k in 0 until n) {
            if ((k and (POLL_STRIDE - 1)) == 0 && scan.poll()) return ActivityOutcome.Interrupted
            val c = row.coeffs[k]
            val ref = row.refs[k]
            var hasLo = true
            var hasHi = true
            var lo = BIG_ZERO
            var hi = BIG_ONE
            if (Term.isBool(ref)) {
                val bv = columns.boolValueOrNull(Lit.variable(Term.lit(ref)))
                if (bv != null) {
                    lo = if (bv) BIG_ONE else BIG_ZERO
                    hi = lo
                }
            } else {
                val v = Term.intVar(ref)
                hasLo = columns.hasIntLower(v)
                hasHi = columns.hasIntUpper(v)
                if (hasLo) lo = bigIntOf(columns.intLower(v))
                if (hasHi) hi = bigIntOf(columns.intUpper(v))
            }
            if (c.signum() > 0) {
                if (!hasLo) {
                    infMinCount++
                    infMinIdx = k
                } else {
                    val p = c * lo
                    termMin[k] = p
                    minSum += p
                }
                if (!hasHi) {
                    infMaxCount++
                    infMaxIdx = k
                } else {
                    val p = c * hi
                    termMax[k] = p
                    maxSum += p
                }
            } else {
                if (!hasHi) {
                    infMinCount++
                    infMinIdx = k
                } else {
                    val p = c * hi
                    termMin[k] = p
                    minSum += p
                }
                if (!hasLo) {
                    infMaxCount++
                    infMaxIdx = k
                } else {
                    val p = c * lo
                    termMax[k] = p
                    maxSum += p
                }
            }
        }
        scan.charge(n.toLong())

        if (row.excluded) {
            val pt = row.lower ?: return ActivityOutcome.Keep(row)
            val vacuous = (infMinCount == 0 && minSum > pt) || (infMaxCount == 0 && maxSum < pt)
            if (vacuous) return handleVacuousRow(matrix, row, scan)
            if (infMinCount == 0 && infMaxCount == 0 && minSum == pt && maxSum == pt) {
                return handleViolatedRow(matrix, row, scan)
            }
            return ActivityOutcome.Keep(row)
        }

        val loBound = row.lower
        val hiBound = row.upper
        if ((loBound != null && infMaxCount == 0 && maxSum < loBound) ||
            (hiBound != null && infMinCount == 0 && minSum > hiBound)
        ) {
            return handleViolatedRow(matrix, row, scan)
        }

        val lowerVacuous = loBound == null || (infMinCount == 0 && minSum >= loBound)
        val upperVacuous = hiBound == null || (infMaxCount == 0 && maxSum <= hiBound)
        if (lowerVacuous && upperVacuous) return handleVacuousRow(matrix, row, scan)

        if (!row.isUnconditional) return ActivityOutcome.Keep(row)

        var outRow: MatrixRow = row
        if (loBound != null && hiBound != null) {
            if (lowerVacuous) {
                outRow = MatrixRow.ofWide(
                    row.refs, row.coeffs, lower = null, upper = hiBound,
                    lowerStrict = false, upperStrict = row.upperStrict, excluded = false,
                    activator = row.activator, lowerDivisor = BIG_ONE, upperDivisor = row.upperDivisor,
                )
            } else if (upperVacuous) {
                outRow = MatrixRow.ofWide(
                    row.refs, row.coeffs, lower = loBound, upper = null,
                    lowerStrict = row.lowerStrict, upperStrict = false, excluded = false,
                    activator = row.activator, lowerDivisor = row.lowerDivisor, upperDivisor = BIG_ONE,
                )
            }
        }

        if (hiBound != null && !upperVacuous && infMinCount <= 1) {
            val start = if (infMinCount == 1) infMinIdx else 0
            val end = if (infMinCount == 1) infMinIdx + 1 else n
            for (k in start until end) {
                if (matrix.infeasible) return ActivityOutcome.Infeasible
                val otherMin = if (infMinCount == 1) minSum else minSum - checkNotNull(termMin[k])
                val rem = hiBound - otherMin
                if (!tightenWideDiscrete(matrix, row.refs[k], row.coeffs[k], rem, isUpper = true, scan)) {
                    return ActivityOutcome.Infeasible
                }
            }
        }
        if (!matrix.infeasible && loBound != null && !lowerVacuous && infMaxCount <= 1) {
            val start = if (infMaxCount == 1) infMaxIdx else 0
            val end = if (infMaxCount == 1) infMaxIdx + 1 else n
            for (k in start until end) {
                if (matrix.infeasible) return ActivityOutcome.Infeasible
                val otherMax = if (infMaxCount == 1) maxSum else maxSum - checkNotNull(termMax[k])
                val rem = loBound - otherMax
                if (!tightenWideDiscrete(matrix, row.refs[k], row.coeffs[k], rem, isUpper = false, scan)) {
                    return ActivityOutcome.Infeasible
                }
            }
        }

        return if (matrix.infeasible) ActivityOutcome.Infeasible else ActivityOutcome.Keep(outRow)
    }

    private fun tightenWideDiscrete(
        matrix: PresolveMatrix,
        ref: Int,
        c: BigInt,
        rem: BigInt,
        isUpper: Boolean,
        scan: PresolveScan,
    ): Boolean {
        if (Term.isBool(ref)) {
            val b = Lit.variable(Term.lit(ref))
            val ok0 = if (isUpper) BIG_ZERO <= rem else BIG_ZERO >= rem
            val ok1 = if (isUpper) c <= rem else c >= rem
            if (!ok0 && !ok1) return false
            if (!ok0) matrix.pinBool(b, true, scan)
            else if (!ok1) matrix.pinBool(b, false, scan)
            return !matrix.infeasible
        }
        val v = Term.intVar(ref)
        val tightenUpperSide = (c.signum() > 0) == isUpper
        val bound = if (tightenUpperSide) floorDiv(rem, c) else ceilDiv(rem, c)
        if (bound.fitsLong()) {
            if (tightenUpperSide) {
                matrix.tightenIntUpper(v, bound.toLongExact(), scan)
            } else {
                matrix.tightenIntLower(v, bound.toLongExact(), scan)
            }
        } else if (tightenUpperSide && bound.signum() < 0 && matrix.columns.hasIntLower(v)) {
            return false
        } else if (!tightenUpperSide && bound.signum() > 0 && matrix.columns.hasIntUpper(v)) {
            return false
        }
        return !matrix.infeasible
    }

    // Exact-mode activity for rows containing Real variables or DoubleRow under zero feasibility tolerance.
    private fun applyExactFractionActivity(
        matrix: PresolveMatrix,
        row: MatrixRow,
        scan: PresolveScan,
    ): ActivityOutcome {
        val columns = matrix.columns
        val n = row.size
        val coeffs = Array(n) { k ->
            when (row) {
                is MatrixRow.LongRow -> BigFraction.ofLong(row.coeffs[k])
                is MatrixRow.WideRow -> BigFraction.of(row.coeffs[k], BIG_ONE)
                is MatrixRow.DoubleRow -> BigFraction.ofDouble(row.coeffs[k]) ?: return ActivityOutcome.Keep(row)
            }
        }
        val loBound: BigFraction? = when (row) {
            is MatrixRow.LongRow -> if (row.hasLower || row.excluded) BigFraction.ofLong(row.lower) else null
            is MatrixRow.WideRow -> row.lower?.let { BigFraction.of(it, BIG_ONE) }
            is MatrixRow.DoubleRow -> if (row.hasLower || row.excluded) {
                BigFraction.ofDouble(row.lower) ?: return ActivityOutcome.Keep(row)
            } else {
                null
            }
        }
        val hiBound: BigFraction? = when (row) {
            is MatrixRow.LongRow -> if (row.hasUpper) BigFraction.ofLong(row.upper) else null
            is MatrixRow.WideRow -> row.upper?.let { BigFraction.of(it, BIG_ONE) }
            is MatrixRow.DoubleRow -> if (row.hasUpper) {
                BigFraction.ofDouble(row.upper) ?: return ActivityOutcome.Keep(row)
            } else {
                null
            }
        }
        if (!row.excluded && loBound != null && hiBound != null) {
            val cmp = loBound.compareTo(hiBound)
            if (cmp > 0 || (cmp == 0 && (row.lowerStrict || row.upperStrict))) {
                return handleViolatedRow(matrix, row, scan)
            }
        }

        var minSum = BigFraction.ZERO
        var maxSum = BigFraction.ZERO
        var infMinCount = 0
        var infMinIdx = -1
        var infMaxCount = 0
        var infMaxIdx = -1
        val termMin = arrayOfNulls<BigFraction>(n)
        val termMax = arrayOfNulls<BigFraction>(n)

        for (k in 0 until n) {
            if ((k and (POLL_STRIDE - 1)) == 0 && scan.poll()) return ActivityOutcome.Interrupted
            val c = coeffs[k]
            val ref = row.refs[k]
            val colLo: BigFraction?
            val colHi: BigFraction?
            when {
                Term.isBool(ref) -> {
                    val bv = columns.boolValueOrNull(Lit.variable(Term.lit(ref)))
                    colLo = if (bv == true) BigFraction.ONE else BigFraction.ZERO
                    colHi = if (bv == false) BigFraction.ZERO else BigFraction.ONE
                }
                Term.isInt(ref) -> {
                    val v = Term.intVar(ref)
                    colLo = if (columns.hasIntLower(v)) BigFraction.ofLong(columns.intLower(v)) else null
                    colHi = if (columns.hasIntUpper(v)) BigFraction.ofLong(columns.intUpper(v)) else null
                }
                else -> {
                    val r = Term.realVar(ref)
                    colLo = if (columns.hasRealLower(r)) BigFraction.ofDouble(columns.realLower(r)) else null
                    colHi = if (columns.hasRealUpper(r)) BigFraction.ofDouble(columns.realUpper(r)) else null
                }
            }
            if (c.num.signum() > 0) {
                if (colLo == null) {
                    infMinCount++
                    infMinIdx = k
                } else {
                    val p = c * colLo
                    termMin[k] = p
                    minSum += p
                }
                if (colHi == null) {
                    infMaxCount++
                    infMaxIdx = k
                } else {
                    val p = c * colHi
                    termMax[k] = p
                    maxSum += p
                }
            } else {
                if (colHi == null) {
                    infMinCount++
                    infMinIdx = k
                } else {
                    val p = c * colHi
                    termMin[k] = p
                    minSum += p
                }
                if (colLo == null) {
                    infMaxCount++
                    infMaxIdx = k
                } else {
                    val p = c * colLo
                    termMax[k] = p
                    maxSum += p
                }
            }
        }
        scan.charge(n.toLong())

        if (row.excluded) {
            val pt = loBound ?: return ActivityOutcome.Keep(row)
            val vacuous = (infMinCount == 0 && minSum > pt) || (infMaxCount == 0 && maxSum < pt)
            if (vacuous) return handleVacuousRow(matrix, row, scan)
            if (infMinCount == 0 && infMaxCount == 0 && minSum == pt && maxSum == pt) {
                return handleViolatedRow(matrix, row, scan)
            }
            return ActivityOutcome.Keep(row)
        }

        val lowerViolated = loBound != null && infMaxCount == 0 &&
            (maxSum < loBound || (row.lowerStrict && maxSum == loBound))
        val upperViolated = hiBound != null && infMinCount == 0 &&
            (minSum > hiBound || (row.upperStrict && minSum == hiBound))
        if (lowerViolated || upperViolated) return handleViolatedRow(matrix, row, scan)

        val lowerVacuous = loBound == null || (infMinCount == 0 &&
            (minSum > loBound || (!row.lowerStrict && minSum == loBound)))
        val upperVacuous = hiBound == null || (infMaxCount == 0 &&
            (maxSum < hiBound || (!row.upperStrict && maxSum == hiBound)))
        if (lowerVacuous && upperVacuous) return handleVacuousRow(matrix, row, scan)

        if (!row.isUnconditional) return ActivityOutcome.Keep(row)

        var outRow = row
        if (loBound != null && hiBound != null) {
            if (lowerVacuous) outRow = dropRowSide(row, dropLower = true)
            else if (upperVacuous) outRow = dropRowSide(row, dropLower = false)
        }

        if (hiBound != null && !upperVacuous && infMinCount <= 1) {
            val start = if (infMinCount == 1) infMinIdx else 0
            val end = if (infMinCount == 1) infMinIdx + 1 else n
            for (k in start until end) {
                if (matrix.infeasible) return ActivityOutcome.Infeasible
                val otherMin = if (infMinCount == 1) minSum else minSum - checkNotNull(termMin[k])
                val rem = hiBound - otherMin
                if (!tightenExactFractionTerm(
                        matrix, row.refs[k], coeffs[k], rem, isUpper = true, strict = row.upperStrict, scan,
                    )
                ) {
                    return ActivityOutcome.Infeasible
                }
            }
        }
        if (!matrix.infeasible && loBound != null && !lowerVacuous && infMaxCount <= 1) {
            val start = if (infMaxCount == 1) infMaxIdx else 0
            val end = if (infMaxCount == 1) infMaxIdx + 1 else n
            for (k in start until end) {
                if (matrix.infeasible) return ActivityOutcome.Infeasible
                val otherMax = if (infMaxCount == 1) maxSum else maxSum - checkNotNull(termMax[k])
                val rem = loBound - otherMax
                if (!tightenExactFractionTerm(
                        matrix, row.refs[k], coeffs[k], rem, isUpper = false, strict = row.lowerStrict, scan,
                    )
                ) {
                    return ActivityOutcome.Infeasible
                }
            }
        }

        return if (matrix.infeasible) ActivityOutcome.Infeasible else ActivityOutcome.Keep(outRow)
    }

    private fun tightenExactFractionTerm(
        matrix: PresolveMatrix,
        ref: Int,
        c: BigFraction,
        rem: BigFraction,
        isUpper: Boolean,
        strict: Boolean,
        scan: PresolveScan,
    ): Boolean {
        if (Term.isBool(ref)) {
            val b = Lit.variable(Term.lit(ref))
            val ok0 = if (isUpper) {
                if (strict) BigFraction.ZERO < rem else BigFraction.ZERO <= rem
            } else {
                if (strict) BigFraction.ZERO > rem else BigFraction.ZERO >= rem
            }
            val ok1 = if (isUpper) {
                if (strict) c < rem else c <= rem
            } else {
                if (strict) c > rem else c >= rem
            }
            if (!ok0 && !ok1) return false
            if (!ok0) matrix.pinBool(b, true, scan)
            else if (!ok1) matrix.pinBool(b, false, scan)
            return !matrix.infeasible
        }
        val ratio = rem * c.reciprocal()
        val tightenUpperSide = (c.num.signum() > 0) == isUpper
        if (Term.isInt(ref)) {
            val v = Term.intVar(ref)
            val bound = if (tightenUpperSide) {
                val q = floorDiv(ratio.num, ratio.den)
                if (strict && ratio.den == BIG_ONE) q - BIG_ONE else q
            } else {
                val q = ceilDiv(ratio.num, ratio.den)
                if (strict && ratio.den == BIG_ONE) q + BIG_ONE else q
            }
            if (bound.fitsLong()) {
                if (tightenUpperSide) {
                    matrix.tightenIntUpper(v, bound.toLongExact(), scan)
                } else {
                    matrix.tightenIntLower(v, bound.toLongExact(), scan)
                }
            } else if (tightenUpperSide && bound.signum() < 0 && matrix.columns.hasIntLower(v)) {
                return false
            } else if (!tightenUpperSide && bound.signum() > 0 && matrix.columns.hasIntUpper(v)) {
                return false
            }
            return !matrix.infeasible
        }
        val r = Term.realVar(ref)
        val raw = ratio.toDouble()
        if (!raw.isFinite()) return true
        val roundTrip = BigFraction.ofDouble(raw) ?: return true
        if (tightenUpperSide) {
            val safeHi = if (roundTrip < ratio) raw.nextUp() else raw
            if (safeHi.isFinite() && isMeaningfulRealUpper(matrix.columns.realUpper(r), safeHi)) {
                matrix.tightenRealUpper(r, safeHi, scan)
            }
        } else {
            val safeLo = if (roundTrip > ratio) raw.nextDown() else raw
            if (safeLo.isFinite() && isMeaningfulRealLower(matrix.columns.realLower(r), safeLo)) {
                matrix.tightenRealLower(r, safeLo, scan)
            }
        }
        return !matrix.infeasible
    }

    // Pure binary64 outward interval activity under positive feasibility tolerance; zero BigInt/BigFraction.
    private fun applyNumericalActivity(
        matrix: PresolveMatrix,
        row: MatrixRow,
        scan: PresolveScan,
    ): ActivityOutcome {
        val columns = matrix.columns
        val n = row.size
        val coeffs = DoubleArray(n)
        var lo: Double
        var hi: Double
        val lowerDivScale: Double
        val upperDivScale: Double
        when (row) {
            is MatrixRow.DoubleRow -> {
                for (k in 0 until n) coeffs[k] = row.coeffs[k]
                lo = row.lower
                hi = row.upper
                lowerDivScale = 1.0
                upperDivScale = 1.0
            }
            is MatrixRow.LongRow -> {
                for (k in 0 until n) coeffs[k] = row.coeffs[k].toDouble()
                lo = if (row.hasLower || row.excluded) row.lower.toDouble() else Double.NEGATIVE_INFINITY
                hi = if (row.hasUpper) row.upper.toDouble() else Double.POSITIVE_INFINITY
                lowerDivScale = row.lowerDivisor.toDouble()
                upperDivScale = row.upperDivisor.toDouble()
            }
            is MatrixRow.WideRow -> {
                for (k in 0 until n) coeffs[k] = row.coeffs[k].toDouble()
                lo = row.lower?.toDouble() ?: Double.NEGATIVE_INFINITY
                hi = row.upper?.toDouble() ?: Double.POSITIVE_INFINITY
                lowerDivScale = row.lowerDivisor.toDouble()
                upperDivScale = row.upperDivisor.toDouble()
            }
        }
        if (!lowerDivScale.isFinite() || lowerDivScale <= 0.0 || !upperDivScale.isFinite() || upperDivScale <= 0.0) {
            return ActivityOutcome.Keep(row)
        }
        var maxAbsCoeff = 0.0
        for (k in 0 until n) {
            val ac = abs(coeffs[k])
            if (!ac.isFinite() || ac == 0.0) return ActivityOutcome.Keep(row)
            if (ac > maxAbsCoeff) maxAbsCoeff = ac
        }
        // Source row equilibration scales a(i)·x by a power of two 2^p(i) with 2^-p(i) up to 2 * max |c_k|.
        val equilScale = maxOf(1.0, 2.0 * maxAbsCoeff)
        val effLowerScale = maxOf(lowerDivScale, equilScale)
        val effUpperScale = maxOf(upperDivScale, equilScale)
        if (!effLowerScale.isFinite() || !effUpperScale.isFinite()) return ActivityOutcome.Keep(row)

        var minSum = 0.0
        var maxSum = 0.0
        var minAbsSum = 0.0
        var maxAbsSum = 0.0
        var infMinCount = 0
        var infMinIdx = -1
        var infMaxCount = 0
        var infMaxIdx = -1
        val termMin = DoubleArray(n)
        val termMax = DoubleArray(n)
        val termMinAbs = DoubleArray(n)
        val termMaxAbs = DoubleArray(n)

        for (k in 0 until n) {
            if ((k and (POLL_STRIDE - 1)) == 0 && scan.poll()) return ActivityOutcome.Interrupted
            val c = coeffs[k]
            val ref = row.refs[k]
            val colLo: Double
            val colHi: Double
            when {
                Term.isBool(ref) -> {
                    val bv = columns.boolValueOrNull(Lit.variable(Term.lit(ref)))
                    colLo = if (bv == true) 1.0 else 0.0
                    colHi = if (bv == false) 0.0 else 1.0
                }
                Term.isInt(ref) -> {
                    val v = Term.intVar(ref)
                    colLo = if (columns.hasIntLower(v)) columns.intLower(v).toDouble() else Double.NEGATIVE_INFINITY
                    colHi = if (columns.hasIntUpper(v)) columns.intUpper(v).toDouble() else Double.POSITIVE_INFINITY
                }
                else -> {
                    val r = Term.realVar(ref)
                    colLo = columns.realLower(r)
                    colHi = columns.realUpper(r)
                }
            }
            val minEnd = if (c > 0.0) colLo else colHi
            val maxEnd = if (c > 0.0) colHi else colLo
            if (!minEnd.isFinite()) {
                infMinCount++
                infMinIdx = k
            } else {
                val p = c * minEnd
                if (!p.isFinite()) {
                    infMinCount++
                    infMinIdx = k
                } else {
                    termMin[k] = p
                    val ap = abs(p)
                    termMinAbs[k] = ap
                    minSum += p
                    minAbsSum += ap
                }
            }
            if (!maxEnd.isFinite()) {
                infMaxCount++
                infMaxIdx = k
            } else {
                val p = c * maxEnd
                if (!p.isFinite()) {
                    infMaxCount++
                    infMaxIdx = k
                } else {
                    termMax[k] = p
                    val ap = abs(p)
                    termMaxAbs[k] = ap
                    maxSum += p
                    maxAbsSum += ap
                }
            }
        }
        scan.charge(n.toLong())

        if (!minSum.isFinite() || !minAbsSum.isFinite()) infMinCount = 2
        if (!maxSum.isFinite() || !maxAbsSum.isFinite()) infMaxCount = 2

        val gamma = (n + 2).toDouble() * HIGHAM_U
        if (gamma >= 0.01) return ActivityOutcome.Keep(row)
        val minErr = if (infMinCount == 0) gamma * minAbsSum + 1e-300 else 0.0
        val maxErr = if (infMaxCount == 0) gamma * maxAbsSum + 1e-300 else 0.0

        if (row.excluded) {
            if (!lo.isFinite()) return ActivityOutcome.Keep(row)
            val vacuous = (infMinCount == 0 && minSum - minErr > lo) || (infMaxCount == 0 && maxSum + maxErr < lo)
            if (vacuous) return handleVacuousRow(matrix, row, scan)
            return ActivityOutcome.Keep(row)
        }

        val absTol = columns.absTolerance
        val relTol = columns.relTolerance
        val hasLo = lo.isFinite()
        val hasHi = hi.isFinite()
        val canRefuteRel = relTol < 0.5

        val lowerSlack = if (!hasLo || row.lowerStrict) {
            0.0
        } else {
            val baseSlack = maxOf(absTol * effLowerScale, relTol * abs(lo))
            baseSlack + relTol * maxAbsSum
        }
        val upperSlack = if (!hasHi || row.upperStrict) {
            0.0
        } else {
            val baseSlack = maxOf(absTol * effUpperScale, relTol * abs(hi))
            baseSlack + relTol * minAbsSum
        }

        val lowerViolated = hasLo && canRefuteRel && infMaxCount == 0 &&
            (maxSum + maxErr < lo - lowerSlack || (row.lowerStrict && maxSum + maxErr <= lo))
        val upperViolated = hasHi && canRefuteRel && infMinCount == 0 &&
            (minSum - minErr > hi + upperSlack || (row.upperStrict && minSum - minErr >= hi))
        if (lowerViolated || upperViolated) return handleViolatedRow(matrix, row, scan)

        // Vacuousness uses zero slack so nominal constraints are never weakened.
        val lowerVacuous = !hasLo || (infMinCount == 0 &&
            (minSum - minErr > lo || (!row.lowerStrict && minSum - minErr >= lo)))
        val upperVacuous = !hasHi || (infMaxCount == 0 &&
            (maxSum + maxErr < hi || (!row.upperStrict && maxSum + maxErr <= hi)))
        if (lowerVacuous && upperVacuous) return handleVacuousRow(matrix, row, scan)

        if (!row.isUnconditional || !canRefuteRel) return ActivityOutcome.Keep(row)

        var outRow = row
        if (hasLo && hasHi) {
            if (lowerVacuous) outRow = dropRowSide(row, dropLower = true)
            else if (upperVacuous) outRow = dropRowSide(row, dropLower = false)
        }

        if (hasHi && !upperVacuous && !row.upperStrict && infMinCount <= 1) {
            val baseSlack = maxOf(absTol * effUpperScale, relTol * abs(hi))
            val start = if (infMinCount == 1) infMinIdx else 0
            val end = if (infMinCount == 1) infMinIdx + 1 else n
            for (k in start until end) {
                if (matrix.infeasible) return ActivityOutcome.Infeasible
                val otherMin = if (infMinCount == 1) minSum else minSum - termMin[k]
                val otherAbs = if (infMinCount == 1) minAbsSum else (minAbsSum - termMinAbs[k]).coerceAtLeast(0.0)
                val remErr = gamma * (otherAbs + abs(hi)) + 1e-300
                val rhsRaw = ((hi + baseSlack) - otherMin + relTol * otherAbs + remErr).nextUp()
                if (!rhsRaw.isFinite()) continue
                val rhsAdj = adjustForRelTolUpper(rhsRaw, relTol)
                if (!rhsAdj.isFinite()) continue
                if (!tightenNumericalTerm(matrix, outRow.refs[k], coeffs[k], rhsAdj, isUpper = true, scan)) {
                    return ActivityOutcome.Infeasible
                }
            }
        }

        if (!matrix.infeasible && hasLo && !lowerVacuous && !row.lowerStrict && infMaxCount <= 1) {
            val baseSlack = maxOf(absTol * effLowerScale, relTol * abs(lo))
            val start = if (infMaxCount == 1) infMaxIdx else 0
            val end = if (infMaxCount == 1) infMaxIdx + 1 else n
            for (k in start until end) {
                if (matrix.infeasible) return ActivityOutcome.Infeasible
                val otherMax = if (infMaxCount == 1) maxSum else maxSum - termMax[k]
                val otherAbs = if (infMaxCount == 1) maxAbsSum else (maxAbsSum - termMaxAbs[k]).coerceAtLeast(0.0)
                val remErr = gamma * (otherAbs + abs(lo)) + 1e-300
                val rhsRaw = ((lo - baseSlack) - otherMax - relTol * otherAbs - remErr).nextDown()
                if (!rhsRaw.isFinite()) continue
                val rhsAdj = adjustForRelTolLower(rhsRaw, relTol)
                if (!rhsAdj.isFinite()) continue
                if (!tightenNumericalTerm(matrix, outRow.refs[k], coeffs[k], rhsAdj, isUpper = false, scan)) {
                    return ActivityOutcome.Infeasible
                }
            }
        }

        return if (matrix.infeasible) ActivityOutcome.Infeasible else ActivityOutcome.Keep(outRow)
    }

    private fun adjustForRelTolUpper(rhs: Double, relTol: Double): Double {
        if (relTol == 0.0) return rhs
        val denom = if (rhs >= 0.0) (1.0 - relTol) else (1.0 + relTol)
        return (rhs / denom).nextUp()
    }

    private fun adjustForRelTolLower(rhs: Double, relTol: Double): Double {
        if (relTol == 0.0) return rhs
        val denom = if (rhs <= 0.0) (1.0 - relTol) else (1.0 + relTol)
        return (rhs / denom).nextDown()
    }

    private fun tightenNumericalTerm(
        matrix: PresolveMatrix,
        ref: Int,
        c: Double,
        rhs: Double,
        isUpper: Boolean,
        scan: PresolveScan,
    ): Boolean {
        if (Term.isBool(ref)) {
            val b = Lit.variable(Term.lit(ref))
            val ok0 = if (isUpper) 0.0 <= rhs else 0.0 >= rhs
            val ok1 = if (isUpper) c <= rhs else c >= rhs
            if (!ok0 && !ok1) return false
            if (!ok0) matrix.pinBool(b, true, scan)
            else if (!ok1) matrix.pinBool(b, false, scan)
            return !matrix.infeasible
        }
        val tightenUpperSide = (c > 0.0) == isUpper
        val raw = rhs / c
        if (!raw.isFinite()) return true
        val safe = if (tightenUpperSide) raw.nextUp() else raw.nextDown()
        if (!safe.isFinite()) return true
        if (Term.isInt(ref)) {
            if (abs(safe) > SAFE_INT_DOUBLE_LIMIT) return true
            val v = Term.intVar(ref)
            if (tightenUpperSide) {
                matrix.tightenIntUpper(v, floor(safe).toLong(), scan)
            } else {
                matrix.tightenIntLower(v, ceil(safe).toLong(), scan)
            }
            return !matrix.infeasible
        }
        // Numerical mode leaves real column boxes untouched during activity tightening: rows stay live
        // for the LP engine, and outward-rounded binary64 endpoints inject 53-bit denominators that can
        // trigger scalar representation declines without shrinking the LP relaxation.
        return true
    }

    private fun isMeaningfulRealUpper(current: Double, candidate: Double): Boolean {
        if (!candidate.isFinite()) return false
        if (!current.isFinite()) return true
        if (candidate >= current) return false
        val threshold = maxOf(REAL_MIN_ABS_IMPROVEMENT, REAL_MIN_REL_IMPROVEMENT * maxOf(abs(current), abs(candidate)))
        return current - candidate >= threshold
    }

    private fun isMeaningfulRealLower(current: Double, candidate: Double): Boolean {
        if (!candidate.isFinite()) return false
        if (!current.isFinite()) return true
        if (candidate <= current) return false
        val threshold = maxOf(REAL_MIN_ABS_IMPROVEMENT, REAL_MIN_REL_IMPROVEMENT * maxOf(abs(current), abs(candidate)))
        return candidate - current >= threshold
    }

    private fun handleViolatedRow(matrix: PresolveMatrix, row: MatrixRow, scan: PresolveScan): ActivityOutcome {
        if (row.isUnconditional) return ActivityOutcome.Infeasible
        matrix.pinBool(row.activator, false, scan)
        return if (matrix.infeasible) ActivityOutcome.Infeasible else ActivityOutcome.Tombstone
    }

    private fun handleVacuousRow(matrix: PresolveMatrix, row: MatrixRow, scan: PresolveScan): ActivityOutcome {
        if (row.isUnconditional) return ActivityOutcome.Tombstone
        matrix.pinBool(row.activator, true, scan)
        return if (matrix.infeasible) ActivityOutcome.Infeasible else ActivityOutcome.Tombstone
    }

    private fun dropRowSide(row: MatrixRow, dropLower: Boolean): MatrixRow = when (row) {
        is MatrixRow.LongRow -> MatrixRow.LongRow(
            refs = row.refs,
            coeffs = row.coeffs,
            hasLower = !dropLower && row.hasLower,
            lower = if (dropLower) 0L else row.lower,
            hasUpper = dropLower && row.hasUpper,
            upper = if (dropLower) row.upper else 0L,
            lowerStrict = if (dropLower) false else row.lowerStrict,
            upperStrict = if (dropLower) row.upperStrict else false,
            excluded = false,
            activator = row.activator,
            lowerDivisor = if (dropLower) BIG_ONE else row.lowerDivisor,
            upperDivisor = if (dropLower) row.upperDivisor else BIG_ONE,
        )
        is MatrixRow.WideRow -> MatrixRow.WideRow(
            refs = row.refs,
            coeffs = row.coeffs,
            lower = if (dropLower) null else row.lower,
            upper = if (dropLower) row.upper else null,
            lowerStrict = if (dropLower) false else row.lowerStrict,
            upperStrict = if (dropLower) row.upperStrict else false,
            excluded = false,
            activator = row.activator,
            lowerDivisor = if (dropLower) BIG_ONE else row.lowerDivisor,
            upperDivisor = if (dropLower) row.upperDivisor else BIG_ONE,
        )
        is MatrixRow.DoubleRow -> MatrixRow.DoubleRow(
            refs = row.refs,
            coeffs = row.coeffs,
            lower = if (dropLower) Double.NEGATIVE_INFINITY else row.lower,
            upper = if (dropLower) row.upper else Double.POSITIVE_INFINITY,
            lowerStrict = if (dropLower) false else row.lowerStrict,
            upperStrict = if (dropLower) row.upperStrict else false,
            excluded = false,
            activator = row.activator,
        )
    }

    // --- Rule (c): GCD reduction and bounded-integer / knapsack coefficient clamping ---

    private sealed interface StrengthenOutcome {
        data object Infeasible : StrengthenOutcome
        data object Tombstone : StrengthenOutcome
        data object Interrupted : StrengthenOutcome
        class Keep(val row: MatrixRow) : StrengthenOutcome
    }

    private fun applyStrengthenPass(
        matrix: PresolveMatrix,
        row: MatrixRow,
        scan: PresolveScan,
    ): StrengthenOutcome {
        if (row.hasReals || row is MatrixRow.DoubleRow) return StrengthenOutcome.Keep(row)
        val columns = matrix.columns
        if (row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) return StrengthenOutcome.Keep(row)
        val rowRelaxed = columns.semantics.relaxesRows(0)
        if (rowRelaxed && (columns.absTolerance >= 0.5 || columns.relTolerance > 0.0)) {
            return StrengthenOutcome.Keep(row)
        }
        return when (row) {
            is MatrixRow.LongRow -> strengthenLongRow(matrix, row, scan)
            is MatrixRow.WideRow -> if (rowRelaxed) StrengthenOutcome.Keep(row) else strengthenWideRow(row, scan)
            is MatrixRow.DoubleRow -> StrengthenOutcome.Keep(row)
        }
    }

    private fun strengthenLongRow(
        matrix: PresolveMatrix,
        row: MatrixRow.LongRow,
        scan: PresolveScan,
    ): StrengthenOutcome {
        if (scan.poll()) return StrengthenOutcome.Interrupted
        scan.charge(row.size.toLong())
        val g = PresolveShared.gcdOf(row.coeffs)
        if (row.excluded) {
            if (equalityIsIndivisible(row.lower, g)) return StrengthenOutcome.Tombstone
            if (g <= 1L) return StrengthenOutcome.Keep(row)
            val reduced = MatrixRow.LongRow(
                refs = row.refs,
                coeffs = PresolveShared.divAll(row.coeffs, g),
                hasLower = false,
                lower = row.lower / g,
                hasUpper = false,
                upper = 0L,
                lowerStrict = false,
                upperStrict = false,
                excluded = true,
                activator = row.activator,
            )
            return StrengthenOutcome.Keep(reduced)
        }
        if (row.hasLower && row.hasUpper && row.lower == row.upper && equalityIsIndivisible(row.lower, g)) {
            return StrengthenOutcome.Infeasible
        }
        val gcdReduced = if (g > 1L) {
            val newLo = if (row.hasLower) ceilDivPosLong(row.lower, g) else 0L
            val newHi = if (row.hasUpper) row.upper.floorDiv(g) else 0L
            if (row.hasLower && row.hasUpper && newLo > newHi) return StrengthenOutcome.Infeasible
            MatrixRow.LongRow(
                refs = row.refs,
                coeffs = PresolveShared.divAll(row.coeffs, g),
                hasLower = row.hasLower,
                lower = newLo,
                hasUpper = row.hasUpper,
                upper = newHi,
                lowerStrict = false,
                upperStrict = false,
                excluded = false,
                activator = row.activator,
            )
        } else {
            row
        }
        return liftBoundedRow(matrix.columns, gcdReduced)
    }

    private fun strengthenWideRow(row: MatrixRow.WideRow, scan: PresolveScan): StrengthenOutcome {
        scan.charge(row.size.toLong())
        var g = BIG_ZERO
        for (c in row.coeffs) {
            g = g.gcd(c.abs())
            if (g == BIG_ONE) break
        }
        if (row.excluded) {
            val pt = row.lower ?: return StrengthenOutcome.Keep(row)
            if (equalityIsIndivisible(pt, g)) return StrengthenOutcome.Tombstone
            if (g <= BIG_ONE) return StrengthenOutcome.Keep(row)
            return StrengthenOutcome.Keep(
                MatrixRow.ofWide(
                    refs = row.refs,
                    coeffs = Array(row.size) { row.coeffs[it] / g },
                    lower = pt / g,
                    upper = null,
                    excluded = true,
                    activator = row.activator,
                ),
            )
        }
        if (row.lower != null && row.upper != null && row.lower == row.upper && equalityIsIndivisible(row.lower, g)) {
            return StrengthenOutcome.Infeasible
        }
        if (g <= BIG_ONE) return StrengthenOutcome.Keep(row)
        val newLo = row.lower?.let { ceilDiv(it, g) }
        val newHi = row.upper?.let { floorDiv(it, g) }
        if (newLo != null && newHi != null && newLo > newHi) return StrengthenOutcome.Infeasible
        return StrengthenOutcome.Keep(
            MatrixRow.ofWide(
                refs = row.refs,
                coeffs = Array(row.size) { row.coeffs[it] / g },
                lower = newLo,
                upper = newHi,
                activator = row.activator,
            ),
        )
    }

    // MIP coefficient tightening over bounded integers and Booleans `x_j in [l_j, u_j]`
    // (M. W. P. Savelsbergh, "Preprocessing and Probing Techniques for Mixed Integer Programming Problems",
    // ORSA J. Computing 1994, https://doi.org/10.1287/ijoc.6.4.445; T. Achterberg et al., "Presolve Reductions
    // in Mixed Integer Programming", INFORMS J. Computing 2020, https://doi.org/10.1287/ijoc.2018.0857).
    //
    // Shift or complement each column to a positive knapsack `sum(a_bar(j) * z(j)) <= B`, `z(j) in [0, c(j)]`,
    // `c(j) = u(j) - l(j)`, whose complement is the cover `sum(a_bar(j) * z_bar(j)) >= d` with
    // `d = sum(a_bar(j) * c(j)) - B`. Clamping `a_bar(j) -> min(a_bar(j), d)` is exact for bounded `z_bar(j)`:
    // a term with `z_bar(j) >= 1` and `a_bar(j) > d` already reaches `d` alone. Mapping back gives the bound
    // `sum(min(a_bar(j), d) * c(j)) - d`. Fixed columns are never clamped, and any overflow declines the lift
    // while retaining any completed GCD reduction.
    private fun liftBoundedRow(columns: MatrixColumns, row: MatrixRow.LongRow): StrengthenOutcome {
        // Only one-sided inequalities lift; equalities and two-sided intervals tie both directions.
        if (row.hasLower == row.hasUpper) return StrengthenOutcome.Keep(row)
        val n = row.size
        for (k in 0 until n) {
            val ref = row.refs[k]
            if (Term.isInt(ref) && !columns.isIntClosed(Term.intVar(ref))) {
                return StrengthenOutcome.Keep(row)
            }
        }
        return try {
            liftBoundedRowExact(columns, row)
        } catch (_: CheckedLongOverflowException) {
            StrengthenOutcome.Keep(row)
        }
    }

    private fun liftBoundedRowExact(columns: MatrixColumns, row: MatrixRow.LongRow): StrengthenOutcome {
        val negate = row.hasLower
        val bound = if (negate) subExact(0L, row.lower) else row.upper
        val n = row.size
        var b = bound
        var amax = 0L
        var maxUnfixedMagnitude = 0L
        for (k in 0 until n) {
            val a = if (negate) subExact(0L, row.coeffs[k]) else row.coeffs[k]
            val lo: Long
            val hi: Long
            val ref = row.refs[k]
            if (Term.isBool(ref)) {
                val bv = columns.boolValueOrNull(Lit.variable(Term.lit(ref)))
                lo = if (bv == true) 1L else 0L
                hi = if (bv == false) 0L else 1L
            } else {
                val v = Term.intVar(ref)
                lo = columns.intLower(v)
                hi = columns.intUpper(v)
            }
            val cap = subExact(hi, lo)
            val magnitude = if (a < 0L) subExact(0L, a) else a
            val zeroEnd = if (a >= 0L) lo else hi
            b = subExact(b, mulExact(a, zeroEnd))
            amax = addExact(amax, mulExact(magnitude, cap))
            if (cap > 0L) maxUnfixedMagnitude = maxOf(maxUnfixedMagnitude, magnitude)
        }
        val d = subExact(amax, b)
        if (d <= 0L) return StrengthenOutcome.Tombstone
        if (maxUnfixedMagnitude <= d) return StrengthenOutcome.Keep(row)

        val newCoeffs = LongArray(n)
        var newBound = -d
        for (k in 0 until n) {
            val a = if (negate) subExact(0L, row.coeffs[k]) else row.coeffs[k]
            val lo: Long
            val hi: Long
            val ref = row.refs[k]
            if (Term.isBool(ref)) {
                val bv = columns.boolValueOrNull(Lit.variable(Term.lit(ref)))
                lo = if (bv == true) 1L else 0L
                hi = if (bv == false) 0L else 1L
            } else {
                val v = Term.intVar(ref)
                lo = columns.intLower(v)
                hi = columns.intUpper(v)
            }
            val cap = subExact(hi, lo)
            val magnitude = if (a < 0L) subExact(0L, a) else a
            val lifted = if (cap > 0L) minOf(magnitude, d) else magnitude
            newCoeffs[k] = if (a >= 0L) lifted else -lifted
            newBound = addExact(newBound, mulExact(lifted, cap))
        }
        for (k in 0 until n) {
            val a = newCoeffs[k]
            val lo: Long
            val hi: Long
            val ref = row.refs[k]
            if (Term.isBool(ref)) {
                val bv = columns.boolValueOrNull(Lit.variable(Term.lit(ref)))
                lo = if (bv == true) 1L else 0L
                hi = if (bv == false) 0L else 1L
            } else {
                val v = Term.intVar(ref)
                lo = columns.intLower(v)
                hi = columns.intUpper(v)
            }
            newBound = if (a >= 0L) {
                addExact(newBound, mulExact(a, lo))
            } else {
                subExact(newBound, mulExact(-a, hi))
            }
        }
        return StrengthenOutcome.Keep(
            MatrixRow.LongRow(
                refs = row.refs,
                coeffs = newCoeffs,
                hasLower = false,
                lower = 0L,
                hasUpper = true,
                upper = newBound,
                lowerStrict = false,
                upperStrict = false,
                excluded = false,
                activator = row.activator,
            ),
        )
    }

    // --- Rule (d): Diophantine modular tightening on unconditional integral equalities ---

    // Returns true if completed without interruption.
    private fun applyDiophantinePass(
        matrix: PresolveMatrix,
        row: MatrixRow,
        carveSmallDomains: Boolean,
        scan: PresolveScan,
    ): Boolean {
        if (row !is MatrixRow.LongRow || row.hasReals || row.excluded) return true
        if (!row.hasLower || !row.hasUpper || row.lower != row.upper) return true
        if (row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) return true
        val columns = matrix.columns
        val rowRelaxed = columns.semantics.relaxesRows(0)
        if (rowRelaxed && (columns.absTolerance >= 0.5 || columns.relTolerance > 0.0)) return true
        val b = row.lower
        val n = row.size
        if (n < 2 || !fitsHalfLong(b)) return true
        for (k in 0 until n) {
            if ((k and (POLL_STRIDE - 1)) == 0 && scan.poll()) return false
            if (!fitsHalfLong(row.coeffs[k])) return true
        }
        scan.charge(n.toLong())
        if (scan.poll()) return false

        val gcds = RowGcds.of(n, coefficient = { idx -> row.coeffs[idx] }) { left, right ->
            gcdMagnitude(left, right).toLong()
        }
        for (j in 0 until n) {
            if (j > 0 && (j and (POLL_STRIDE - 1)) == 0 && scan.poll()) return false
            val m = gcds.excluding(j) { left, right -> gcdMagnitude(left, right).toLong() }
            if (m <= 1L) continue
            val solution = solveCongruence(row.coeffs[j], b, m)
            if (solution == null) {
                matrix.markInfeasible()
                return true
            }
            val (root, mod) = solution
            if (mod <= 1L) continue
            val ref = row.refs[j]
            if (Term.isBool(ref)) {
                val boolVar = Lit.variable(Term.lit(ref))
                val ok0 = 0L == root
                val ok1 = (1L % mod) == root
                if (!ok0 && !ok1) {
                    matrix.markInfeasible()
                    return true
                }
                if (!ok0) matrix.pinBool(boolVar, true, scan)
                else if (!ok1) matrix.pinBool(boolVar, false, scan)
                if (matrix.infeasible) return true
                continue
            }
            val v = Term.intVar(ref)
            val dom = if (carveSmallDomains && columns.isIntClosed(v)) columns.closedIntDomainOrNull(v) else null
            val live = dom?.spanOrNull(DIOPHANTINE_SIZE_CAP)
            val curLo = if (columns.hasIntLower(v)) columns.intLower(v) else null
            val curHi = if (columns.hasIntUpper(v)) columns.intUpper(v) else null
            val nextLo = curLo?.let { addExactOrNull(it, floorMod(root - floorMod(it, mod), mod)) }
            val nextHi = curHi?.let { addExactOrNull(it, -floorMod(floorMod(it, mod) - root, mod)) }
            val loChanged = curLo != null && (nextLo == null || nextLo > curLo)
            val hiChanged = curHi != null && (nextHi == null || nextHi < curHi)
            if (dom != null && live == null && (loChanged || hiChanged)) {
                val work = dom.boundRestrictionWork()
                if (!scan.fitsPresolveWork(work)) return false
                scan.charge(work)
            }
            if (curLo != null) {
                if (nextLo == null) {
                    if (curHi != null) {
                        matrix.markInfeasible()
                        return true
                    }
                } else if (nextLo > curLo) {
                    matrix.tightenIntLower(v, nextLo, scan)
                    if (matrix.infeasible) return true
                }
            }
            if (curHi != null) {
                if (nextHi == null) {
                    if (curLo != null) {
                        matrix.markInfeasible()
                        return true
                    }
                } else if (nextHi < curHi) {
                    matrix.tightenIntUpper(v, nextHi, scan)
                    if (matrix.infeasible) return true
                }
            }
            if (live != null) {
                val updatedDom = columns.closedIntDomainOrNull(v) ?: continue
                val updatedLive = updatedDom.spanOrNull(DIOPHANTINE_SIZE_CAP) ?: continue
                val remove = LongArrayList()
                var scanned = 0
                while (scanned < updatedLive.size) {
                    val end = minOf(scanned + POLL_STRIDE, updatedLive.size)
                    for (k in scanned until end) {
                        val x = updatedLive.valueAt(k)
                        if (floorMod(x, mod) != root) remove.add(x)
                    }
                    scan.charge((end - scanned).toLong())
                    if (scan.isCancelled()) return false
                    scanned = end
                }
                if (!remove.isEmpty()) {
                    matrix.excludeIntValues(v, remove.toLongArray(), scan)
                    if (matrix.infeasible) return true
                }
            }
        }
        return true
    }

    private fun fitsHalfLong(v: Long): Boolean = v > -HALF_LONG_LIMIT && v < HALF_LONG_LIMIT

    private fun floorMod(x: Long, m: Long): Long {
        val r = x % m
        return if (r < 0L) r + m else r
    }

    // Solves a * x = b (mod m) as x = root (mod mod), or returns null when unsolvable.
    private fun solveCongruence(a: Long, b: Long, m: Long): Pair<Long, Long>? {
        val aMod = floorMod(a, m)
        var oldR = aMod
        var r = m
        var oldS = 1L
        var s = 0L
        while (r != 0L) {
            val q = oldR / r
            val tR = oldR - q * r
            oldR = r
            r = tR
            val tS = oldS - q * s
            oldS = s
            s = tS
        }
        val g = oldR
        val bMod = floorMod(b, m)
        if (g == 0L || bMod % g != 0L) return null
        val mod = m / g
        val sMod = floorMod(oldS, mod)
        val root = (sMod * ((bMod / g) % mod)) % mod
        return root to mod
    }

    private fun ceilDivPosLong(a: Long, g: Long): Long {
        val q = a.floorDiv(g)
        return if (a % g != 0L) q + 1L else q
    }

    private fun floorDivLong(a: Long, b: Long): Long? =
        if (a == Long.MIN_VALUE && b == -1L) null else a.floorDiv(b)

    private fun ceilDivLong(a: Long, b: Long): Long? {
        if (a == Long.MIN_VALUE && b == -1L) return null
        val q = a.floorDiv(b)
        return if (a % b != 0L) (if (q == Long.MAX_VALUE) null else q + 1L) else q
    }
}
