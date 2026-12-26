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
import com.eignex.klause.util.ceilDivLong
import com.eignex.klause.util.ceilDivOrNull
import com.eignex.klause.util.equalityIsIndivisible
import com.eignex.klause.util.floorDivOrNull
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

// Fused changed-row sweep directly over PresolveMatrix.
// Round 1 visits all live linear rows (and indicator / relaxation factor slots); later rounds
// drain only rows dirtied since the caller's MatrixChangeCursor and iterate newly dirtied rows
// Every row visit applies fixed-column substitution and bound folding, interval activity checks with
// Bool/Int bound tightening, GCD reduction with bounded-integer coefficient clamping, and
// Diophantine modular tightening in one fused visit.
internal object MatrixRowSweep {
    private const val HALF_LONG_LIMIT = 1L shl 31

    fun sweep(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        options: RowSweepOptions = RowSweepOptions(),
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (control.presolveStopped()) return MatrixPassResult.INTERRUPTED

        val savedCursor = cursor.copy()
        val slotLogStart = matrix.changeLog.slotLogSize
        val boolLogStart = matrix.changeLog.boolColLogSize
        val intLogStart = matrix.changeLog.intColLogSize
        val realLogStart = matrix.changeLog.realColLogSize

        fun interruptedSweep(): MatrixPassResult {
            cursor.restoreFrom(savedCursor)
            return MatrixPassResult(
                changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                infeasible = matrix.infeasible,
                interrupted = true,
            )
        }

        PresolveScan(control).use { scan ->
            if (scan.poll()) return MatrixPassResult.INTERRUPTED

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
                        if (matrix.isRow(slot) || matrix.isIndicatorSlot(slot)) {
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

            // Enqueues the slots that changes since [since] reach. The slot just visited returns only when the change
            // can move it again.
            fun enqueueDirtied(since: MatrixChangeCursor, justVisitedSlot: Int = -1): Boolean {
                val revisitSameForTwoSided = options.tightenActivity && justVisitedSlot >= 0 &&
                    matrix.rowOrNull(justVisitedSlot)?.let { it.hasLower && it.hasUpper } == true
                for (slot in matrix.drainChangedSlots(since, scan)) enqueue(slot)
                for (b in matrix.drainChangedBoolCols(since, scan)) {
                    if (scan.poll()) return false
                    if (options.foldFixed && matrix.columns.isBoolPinned(b)) {
                        enqueuePinnedBool(b)
                        continue
                    }
                    matrix.occurrences.forEachBoolSlot(b, matrix, scan) { slot ->
                        if (slot != justVisitedSlot || revisitSameForTwoSided) enqueue(slot)
                        true
                    }
                }
                for (v in matrix.drainChangedIntCols(since, scan)) {
                    if (scan.poll()) return false
                    val revisitSame = (options.foldFixed && matrix.columns.isIntFixed(v)) || revisitSameForTwoSided
                    matrix.occurrences.forEachIntSlot(v, matrix, scan) { slot ->
                        if (slot != justVisitedSlot || revisitSame) enqueue(slot)
                        true
                    }
                }
                for (r in matrix.drainChangedRealCols(since, scan)) {
                    if (scan.poll()) return false
                    val revisitSame = (options.foldFixed && matrix.columns.isRealFixed(r)) || revisitSameForTwoSided
                    matrix.occurrences.forEachRealSlot(r, matrix, scan) { slot ->
                        if (matrix.isRow(slot) && (slot != justVisitedSlot || revisitSame)) enqueue(slot)
                        true
                    }
                }
                return true
            }

            if (!cursor.hasVisitedSlots) {
                val initialSlots = matrix.drainChangedSlots(cursor, scan)
                matrix.syncCursor(cursor)
                for (slot in initialSlots) {
                    if (scan.poll()) return interruptedSweep()
                    enqueue(slot)
                }
                if (options.foldFixed) {
                    for (b in 0 until matrix.numBoolVars) {
                        if (matrix.columns.isBoolPinned(b)) enqueuePinnedBool(b)
                    }
                }
            } else {
                if (!enqueueDirtied(cursor)) return interruptedSweep()
            }

            // Watch cursor tracks mutations caused during this sweep so newly dirtied rows cascade to fixpoint.
            val watch = MatrixChangeCursor()
            matrix.syncCursor(watch)

            var head = 0
            while ((head < queue.size || pinnedBoolHead < pinnedBoolQueue.size) && !matrix.infeasible) {
                if (pinnedBoolHead < pinnedBoolQueue.size) {
                    if (!propagatePinnedBools()) return interruptedSweep()
                    if (matrix.infeasible) {
                        matrix.syncCursor(cursor)
                        return MatrixPassResult.REFUTED
                    }
                    if (head >= queue.size) continue
                }
                if (scan.poll()) return interruptedSweep()
                val slot = queue[head++]
                if (slot < queued.size) queued.clear(slot)
                if (!matrix.isLive(slot)) continue
                ensureCapacity(slot)
                if (visitCounts[slot] >= options.maxRevisitsPerRow) continue
                visitCounts[slot]++

                val completed = visitSlot(matrix, slot, options, scan)
                if (matrix.infeasible) {
                    matrix.syncCursor(cursor)
                    return MatrixPassResult.REFUTED
                }
                if (!completed || !enqueueDirtied(watch, slot)) return interruptedSweep()
            }

            matrix.syncCursor(cursor)
            return MatrixPassResult(
                changed = hasChangedSince(matrix, slotLogStart, boolLogStart, intLogStart, realLogStart),
                infeasible = matrix.infeasible,
                interrupted = false,
            )
        }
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

    private sealed interface RowOutcome {
        data object Infeasible : RowOutcome
        data object Tombstone : RowOutcome
        data object Interrupted : RowOutcome
        class Keep(val row: MatrixRow) : RowOutcome
    }

    // The row a pass leaves in [slot]. Ends the visit through [finish], given whether it completed, when none is left.
    private inline fun rowAfter(
        matrix: PresolveMatrix,
        slot: Int,
        outcome: RowOutcome,
        scan: PresolveScan,
        finish: (completed: Boolean) -> Nothing,
    ): MatrixRow = when (outcome) {
        RowOutcome.Infeasible -> {
            matrix.markInfeasible()
            finish(true)
        }
        RowOutcome.Tombstone -> {
            matrix.tombstone(slot, scan)
            finish(!scan.stopped)
        }
        RowOutcome.Interrupted -> finish(false)
        is RowOutcome.Keep -> outcome.row
    }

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
            if (substituted.isFoldable) {
                if (substituted !== curRow) {
                    matrix.replaceRow(slot, substituted, foldSingleVar = true, control = scan)
                    return !scan.stopped
                }
                if (matrix.foldSlot(slot, scan)) return !scan.stopped
            }
            curRow = substituted
        }
        if (matrix.infeasible || !matrix.isLive(slot)) return !scan.stopped
        if (scan.poll()) return false

        // (b) Row activity computation and interval bound tightening across Bool, Int, and Real.
        if (options.tightenActivity && curRow.size >= 1) {
            curRow = rowAfter(matrix, slot, applyActivityPass(matrix, slot, curRow, scan), scan) { return it }
        }
        if (matrix.infeasible || !matrix.isLive(slot)) return !scan.stopped
        if (scan.poll()) return false

        // (c) GCD reduction and bounded-integer / knapsack coefficient clamping on unconditional integral rows.
        if (options.strengthenCoefficients && curRow.isUnconditional && curRow.size >= 1) {
            curRow = rowAfter(matrix, slot, applyStrengthenPass(matrix, curRow, scan), scan) { return it }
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

    // Handles implied Linear specialization and implied linear rows on non-linear factors.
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
            if (columns.rowAdmitsIntegerSlack(constants.coeffs)) continue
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
                    val outcome = applyStrengthenPass(matrix, mRow, scan)
                    val strengthened = rowAfter(matrix, slot, outcome, scan) { return it }
                    if (strengthened !== mRow) {
                        val wasImplied = matrix.isImplied(slot)
                        matrix.tombstone(slot, scan)
                        matrix.addRow(
                            row = strengthened,
                            implied = wasImplied,
                            origin = null,
                            foldSingleVar = options.foldFixed,
                            control = scan,
                        )
                    }
                }
            }
        }
        return !scan.stopped
    }

    // --- Rule (b): Activity computation and interval bound tightening ---

    private fun applyActivityPass(
        matrix: PresolveMatrix,
        slot: Int,
        row: MatrixRow,
        scan: PresolveScan,
    ): RowOutcome {
        val columns = matrix.columns
        val rowRelaxed = columns.semantics.relaxesRows(row.realCount)
        if (rowRelaxed) {
            return applyNumericalActivity(matrix, row, scan)
        }
        return when {
            !row.hasReals && row is MatrixRow.LongRow -> applyExactLongActivity(matrix, slot, row, scan)
            !row.hasReals && row is MatrixRow.WideRow -> applyWideActivity(matrix, row, scan)
            else -> applyExactFractionActivity(matrix, row, scan)
        }
    }

    private fun applyExactLongActivity(
        matrix: PresolveMatrix,
        slot: Int,
        row: MatrixRow.LongRow,
        scan: PresolveScan,
    ): RowOutcome {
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
            if ((k and (ROW_SWEEP_POLL_STRIDE - 1)) == 0 && scan.poll()) return RowOutcome.Interrupted
            val c = row.coeffs[k]
            val ref = row.refs[k]
            val rising = c > 0L
            if (columns.hasEnd(ref, lower = rising)) {
                val prod = mulExactOrNull(c, columns.end(ref, lower = rising))
                    ?: return applyWideActivity(matrix, row.toWide(), scan)
                termMin[k] = prod
                minSum = addExactOrNull(minSum, prod) ?: return applyWideActivity(matrix, row.toWide(), scan)
            } else {
                infMinCount++
                infMinIdx = k
            }
            if (columns.hasEnd(ref, lower = !rising)) {
                val prod = mulExactOrNull(c, columns.end(ref, lower = !rising))
                    ?: return applyWideActivity(matrix, row.toWide(), scan)
                termMax[k] = prod
                maxSum = addExactOrNull(maxSum, prod) ?: return applyWideActivity(matrix, row.toWide(), scan)
            } else {
                infMaxCount++
                infMaxIdx = k
            }
        }
        scan.charge(n.toLong())

        if (row.excluded) {
            val vacuous = (infMinCount == 0 && minSum > row.lower) || (infMaxCount == 0 && maxSum < row.lower)
            if (vacuous) return handleVacuousRow(matrix, row, scan)
            if (infMinCount == 0 && infMaxCount == 0 && minSum == row.lower && maxSum == row.lower) {
                return handleViolatedRow(matrix, row, scan)
            }
            return RowOutcome.Keep(row)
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

        if (!row.isUnconditional) return RowOutcome.Keep(row)

        val origin = matrix.originOrNull(slot)
        val isCardinalityOrigin = row.isBoolOnly &&
            (origin is com.eignex.klause.factor.bool.Cardinality ||
                origin is com.eignex.klause.factor.arithmetic.ReifiedCardinality)
        val dropsSide = row.hasLower && row.hasUpper && !isCardinalityOrigin && (lowerVacuous || upperVacuous)
        val outRow = if (dropsSide) row.withoutSide(dropLower = lowerVacuous) else row

        // Tightens every column that the other terms leave a finite remainder for.
        fun tightenSide(isUpper: Boolean, sum: Long, terms: LongArray, infCount: Int, infIdx: Int): Boolean {
            if (infCount > 1) return true
            for (k in if (infCount == 1) infIdx..infIdx else row.refs.indices) {
                if (matrix.infeasible) return false
                val others = if (infCount == 1) sum else subExactOrNull(sum, terms[k]) ?: continue
                val rem = subExactOrNull(if (isUpper) row.upper else row.lower, others) ?: continue
                if (!tightenDiscrete(matrix, row.refs[k], row.coeffs[k], rem, isUpper, scan)) return false
            }
            return !matrix.infeasible
        }
        val upperHolds = !row.hasUpper || (dropsSide && upperVacuous) ||
            tightenSide(isUpper = true, minSum, termMin, infMinCount, infMinIdx)
        val lowerHolds = !row.hasLower || (dropsSide && lowerVacuous) ||
            (upperHolds && tightenSide(isUpper = false, maxSum, termMax, infMaxCount, infMaxIdx))
        return if (upperHolds && lowerHolds) RowOutcome.Keep(outRow) else RowOutcome.Infeasible
    }

    // Whether the source tolerance alone (without row equilibration) admits non-exact integers.
    private fun MatrixColumns.toleranceAdmitsIntegers(): Boolean =
        semantics.relaxesRows(0) && (absTolerance >= 0.5 || relTolerance > 0.0)

    // Whether the Bool or Int term [ref] has a finite end on the given side.
    private fun MatrixColumns.hasEnd(ref: Int, lower: Boolean): Boolean = Term.isBool(ref) ||
        (if (lower) hasIntLower(Term.intVar(ref)) else hasIntUpper(Term.intVar(ref)))

    private fun MatrixColumns.binary64End(ref: Int, lower: Boolean): Double = when {
        Term.isReal(ref) -> if (lower) realLower(Term.realVar(ref)) else realUpper(Term.realVar(ref))
        hasEnd(ref, lower) -> end(ref, lower).toDouble()
        lower -> Double.NEGATIVE_INFINITY
        else -> Double.POSITIVE_INFINITY
    }

    private fun MatrixColumns.end(ref: Int, lower: Boolean): Long {
        if (!Term.isBool(ref)) return if (lower) intLower(Term.intVar(ref)) else intUpper(Term.intVar(ref))
        val value = boolValueOrNull(Lit.variable(Term.lit(ref))) ?: !lower
        return if (value) 1L else 0L
    }

    // Enforces c * x <= rem, or c * x >= rem, on a Bool or Int column. Returns false on infeasibility.
    private fun tightenDiscrete(
        matrix: PresolveMatrix,
        ref: Int,
        c: Long,
        rem: Long,
        isUpper: Boolean,
        scan: PresolveScan,
    ): Boolean {
        if (Term.isBool(ref)) {
            return pinAdmitted(
                matrix, ref, if (isUpper) 0L <= rem else 0L >= rem, if (isUpper) c <= rem else c >= rem, scan,
            )
        }
        val v = Term.intVar(ref)
        if ((c > 0L) == isUpper) {
            matrix.tightenIntUpper(v, floorDivOrNull(rem, c) ?: return true, scan)
        } else {
            matrix.tightenIntLower(v, ceilDivOrNull(rem, c) ?: return true, scan)
        }
        return !matrix.infeasible
    }

    // Pins the Bool column of [ref] when the row admits only one of its values. Returns false on infeasibility.
    private fun pinAdmitted(
        matrix: PresolveMatrix,
        ref: Int,
        admitsFalse: Boolean,
        admitsTrue: Boolean,
        scan: PresolveScan,
    ): Boolean {
        if (!admitsFalse && !admitsTrue) return false
        if (admitsFalse != admitsTrue) matrix.pinBool(Lit.variable(Term.lit(ref)), admitsTrue, scan)
        return !matrix.infeasible
    }

    private fun applyWideActivity(
        matrix: PresolveMatrix,
        row: MatrixRow.WideRow,
        scan: PresolveScan,
    ): RowOutcome = applyExactActivity(matrix, row, WideNumbers, row.coeffs.asList(), row.lower, row.upper, scan)

    // Exact-mode activity for rows containing Real variables or DoubleRow under zero feasibility tolerance.
    private fun applyExactFractionActivity(
        matrix: PresolveMatrix,
        row: MatrixRow,
        scan: PresolveScan,
    ): RowOutcome {
        val coeffs = List(row.size) { row.exactCoeff(it) ?: return RowOutcome.Keep(row) }
        return applyExactActivity(matrix, row, FractionNumbers, coeffs, row.exactLower(), row.exactUpper(), scan)
    }

    // The arithmetic an exact activity is summed in.
    private abstract class ActivityNumbers<T : Any>(val zero: T) {
        abstract fun end(columns: MatrixColumns, ref: Int, lower: Boolean): T?
        abstract fun plus(a: T, b: T): T
        abstract fun minus(a: T, b: T): T
        abstract fun times(a: T, b: T): T
        abstract fun compare(a: T, b: T): Int

        // The last integer x that satisfies `c * x` against [rem], from below when [floor] and from above otherwise.
        abstract fun integerQuotient(rem: T, c: T, floor: Boolean, strict: Boolean): BigInt
    }

    // Rows without Real variables, whose strict sides are already folded into the bounds.
    private object WideNumbers : ActivityNumbers<BigInt>(BIG_ZERO) {
        override fun end(columns: MatrixColumns, ref: Int, lower: Boolean): BigInt? =
            if (columns.hasEnd(ref, lower)) bigIntOf(columns.end(ref, lower)) else null

        override fun plus(a: BigInt, b: BigInt): BigInt = a + b
        override fun minus(a: BigInt, b: BigInt): BigInt = a - b
        override fun times(a: BigInt, b: BigInt): BigInt = a * b
        override fun compare(a: BigInt, b: BigInt): Int = a.compareTo(b)
        override fun integerQuotient(rem: BigInt, c: BigInt, floor: Boolean, strict: Boolean): BigInt =
            if (floor) floorDiv(rem, c) else ceilDiv(rem, c)
    }

    private object FractionNumbers : ActivityNumbers<BigFraction>(BigFraction.ZERO) {
        override fun end(columns: MatrixColumns, ref: Int, lower: Boolean): BigFraction? = when {
            Term.isReal(ref) -> {
                val end = if (lower) columns.realLower(Term.realVar(ref)) else columns.realUpper(Term.realVar(ref))
                if (end.isFinite()) BigFraction.ofDouble(end) else null
            }
            columns.hasEnd(ref, lower) -> BigFraction.ofLong(columns.end(ref, lower))
            else -> null
        }

        override fun plus(a: BigFraction, b: BigFraction): BigFraction = a + b
        override fun minus(a: BigFraction, b: BigFraction): BigFraction = a - b
        override fun times(a: BigFraction, b: BigFraction): BigFraction = a * b
        override fun compare(a: BigFraction, b: BigFraction): Int = a.compareTo(b)
        override fun integerQuotient(rem: BigFraction, c: BigFraction, floor: Boolean, strict: Boolean): BigInt {
            val ratio = rem * c.reciprocal()
            val excludesEnd = strict && ratio.isInteger
            return if (floor) {
                ratio.floorInteger().let { if (excludesEnd) it - BIG_ONE else it }
            } else {
                ratio.ceilInteger().let { if (excludesEnd) it + BIG_ONE else it }
            }
        }
    }

    // One end of a row's activity: the sum of its finite terms, and how many terms have no finite end.
    private class ActivityEnd<T : Any>(private val numbers: ActivityNumbers<T>, size: Int) {
        private var sum = numbers.zero
        private val terms = ArrayList<T?>(size)
        private var infCount = 0
        private var infIdx = -1

        fun add(coeff: T, end: T?) {
            if (end == null) {
                infCount++
                infIdx = terms.size
                terms.add(null)
            } else {
                val term = numbers.times(coeff, end)
                terms.add(term)
                sum = numbers.plus(sum, term)
            }
        }

        // Null when this end is infinite or the row has no such [bound].
        fun compareTo(bound: T?): Int? = if (infCount > 0 || bound == null) null else numbers.compare(sum, bound)

        // The terms that the others leave a finite remainder for.
        val tightenable: IntRange
            get() = when (infCount) {
                0 -> terms.indices
                1 -> infIdx..infIdx
                else -> IntRange.EMPTY
            }

        fun without(k: Int): T = terms[k]?.let { numbers.minus(sum, it) } ?: sum
    }

    private fun <T : Any> applyExactActivity(
        matrix: PresolveMatrix,
        row: MatrixRow,
        numbers: ActivityNumbers<T>,
        coeffs: List<T>,
        lower: T?,
        upper: T?,
        scan: PresolveScan,
    ): RowOutcome {
        if (!row.excluded && lower != null && upper != null) {
            val cmp = numbers.compare(lower, upper)
            if (cmp > 0 || (cmp == 0 && (row.lowerStrict || row.upperStrict))) {
                return handleViolatedRow(matrix, row, scan)
            }
        }
        val min = ActivityEnd(numbers, row.size)
        val max = ActivityEnd(numbers, row.size)
        for (k in coeffs.indices) {
            if ((k and (ROW_SWEEP_POLL_STRIDE - 1)) == 0 && scan.poll()) return RowOutcome.Interrupted
            val rising = numbers.compare(coeffs[k], numbers.zero) > 0
            min.add(coeffs[k], numbers.end(matrix.columns, row.refs[k], lower = rising))
            max.add(coeffs[k], numbers.end(matrix.columns, row.refs[k], lower = !rising))
        }
        scan.charge(row.size.toLong())

        val minToLower = min.compareTo(lower)
        val maxToLower = max.compareTo(lower)
        if (row.excluded) {
            return when {
                (minToLower != null && minToLower > 0) || (maxToLower != null && maxToLower < 0) ->
                    handleVacuousRow(matrix, row, scan)
                minToLower == 0 && maxToLower == 0 -> handleViolatedRow(matrix, row, scan)
                else -> RowOutcome.Keep(row)
            }
        }
        val minToUpper = min.compareTo(upper)
        val maxToUpper = max.compareTo(upper)
        val lowerViolated = maxToLower != null && (maxToLower < 0 || (row.lowerStrict && maxToLower == 0))
        val upperViolated = minToUpper != null && (minToUpper > 0 || (row.upperStrict && minToUpper == 0))
        if (lowerViolated || upperViolated) return handleViolatedRow(matrix, row, scan)

        val lowerVacuous = lower == null ||
            (minToLower != null && (minToLower > 0 || (!row.lowerStrict && minToLower == 0)))
        val upperVacuous = upper == null ||
            (maxToUpper != null && (maxToUpper < 0 || (!row.upperStrict && maxToUpper == 0)))
        if (lowerVacuous && upperVacuous) return handleVacuousRow(matrix, row, scan)

        if (!row.isUnconditional) return RowOutcome.Keep(row)

        fun tightenSide(end: ActivityEnd<T>, bound: T, isUpper: Boolean, strict: Boolean): Boolean {
            for (k in end.tightenable) {
                if (matrix.infeasible) return false
                val rem = numbers.minus(bound, end.without(k))
                if (!tightenExactTerm(matrix, numbers, row.refs[k], coeffs[k], rem, isUpper, strict, scan)) return false
            }
            return !matrix.infeasible
        }
        if (upper != null && !upperVacuous && !tightenSide(min, upper, isUpper = true, row.upperStrict)) {
            return RowOutcome.Infeasible
        }
        if (lower != null && !lowerVacuous && !tightenSide(max, lower, isUpper = false, row.lowerStrict)) {
            return RowOutcome.Infeasible
        }
        val dropsSide = lower != null && upper != null && (lowerVacuous || upperVacuous)
        return RowOutcome.Keep(if (dropsSide) row.withoutSide(dropLower = lowerVacuous) else row)
    }

    private fun <T : Any> tightenExactTerm(
        matrix: PresolveMatrix,
        numbers: ActivityNumbers<T>,
        ref: Int,
        c: T,
        rem: T,
        isUpper: Boolean,
        strict: Boolean,
        scan: PresolveScan,
    ): Boolean {
        if (Term.isBool(ref)) {
            fun admits(term: T): Boolean {
                val cmp = numbers.compare(term, rem)
                return if (cmp == 0) !strict else (cmp < 0) == isUpper
            }
            return pinAdmitted(matrix, ref, admits(numbers.zero), admits(c), scan)
        }
        // Exact mode leaves real column boxes untouched during multi-variable activity tightening:
        // rows stay live for the LP engine and exact theories, and writing binary64 endpoints into
        // column boxes rounds non-dyadic bounds outward (injecting 53-bit denominators) and adds
        // redundant univariate bound atoms to exact polynomial models without shrinking the linear
        // relaxation. Single-variable exact real rows still fold via exactBinary64OrNull.
        if (Term.isReal(ref)) return true
        val v = Term.intVar(ref)
        val upperSide = (numbers.compare(c, numbers.zero) > 0) == isUpper
        val bound = numbers.integerQuotient(rem, c, floor = upperSide, strict)
        when {
            bound.fitsLong() && upperSide -> matrix.tightenIntUpper(v, bound.toLongExact(), scan)
            bound.fitsLong() -> matrix.tightenIntLower(v, bound.toLongExact(), scan)
            upperSide && bound.signum() < 0 && matrix.columns.hasIntLower(v) -> return false
            !upperSide && bound.signum() > 0 && matrix.columns.hasIntUpper(v) -> return false
        }
        return !matrix.infeasible
    }

    // Pure binary64 outward interval activity under positive feasibility tolerance; zero BigInt/BigFraction.
    private fun applyNumericalActivity(
        matrix: PresolveMatrix,
        row: MatrixRow,
        scan: PresolveScan,
    ): RowOutcome {
        val columns = matrix.columns
        val n = row.size
        val source = row.inDoubles()
        val coeffs = source.coeffs
        val lo = source.lower
        val hi = source.upper
        val lowerDivScale = source.lowerDivisor
        val upperDivScale = source.upperDivisor
        if (!lowerDivScale.isFinite() || lowerDivScale <= 0.0 || !upperDivScale.isFinite() || upperDivScale <= 0.0) {
            return RowOutcome.Keep(row)
        }
        var maxAbsCoeff = 0.0
        for (k in 0 until n) {
            val ac = abs(coeffs[k])
            if (!ac.isFinite() || ac == 0.0) return RowOutcome.Keep(row)
            if (ac > maxAbsCoeff) maxAbsCoeff = ac
        }
        // Source row equilibration scales a(i)·x by a power of two 2^p(i) with 2^-p(i) up to 2 * max |c_k|.
        val equilScale = maxOf(1.0, 2.0 * maxAbsCoeff)
        val effLowerScale = maxOf(lowerDivScale, equilScale)
        val effUpperScale = maxOf(upperDivScale, equilScale)
        if (!effLowerScale.isFinite() || !effUpperScale.isFinite()) return RowOutcome.Keep(row)

        val min = NumericalEnd(n)
        val max = NumericalEnd(n)
        for (k in 0 until n) {
            if ((k and (ROW_SWEEP_POLL_STRIDE - 1)) == 0 && scan.poll()) return RowOutcome.Interrupted
            val ref = row.refs[k]
            val c = coeffs[k]
            val rising = c > 0.0
            val loEnd = columns.binary64End(ref, lower = rising)
            val hiEnd = columns.binary64End(ref, lower = !rising)
            val isReal = Term.isReal(ref)
            min.add(k, c * loEnd, if (isReal && loEnd.isFinite()) abs(c) * columns.boundSlack(loEnd) else 0.0)
            max.add(k, c * hiEnd, if (isReal && hiEnd.isFinite()) abs(c) * columns.boundSlack(hiEnd) else 0.0)
        }
        scan.charge(n.toLong())

        val gamma = (n + 2).toDouble() * HIGHAM_U
        if (gamma >= 0.01) return RowOutcome.Keep(row)
        val least = min.outward(gamma, sign = -1.0)
        val greatest = max.outward(gamma, sign = 1.0)

        if (row.excluded) {
            if (!lo.isFinite()) return RowOutcome.Keep(row)
            return if (least > lo || greatest < lo) handleVacuousRow(matrix, row, scan) else RowOutcome.Keep(row)
        }

        val absTol = columns.absTolerance
        val relTol = columns.relTolerance
        val hasLo = lo.isFinite()
        val hasHi = hi.isFinite()
        val canRefuteRel = relTol < 0.5

        val leastFeasible = min.outwardWithBoundSlack(gamma, sign = -1.0)
        val greatestFeasible = max.outwardWithBoundSlack(gamma, sign = 1.0)
        val lowerSlack = maxOf(absTol * effLowerScale, relTol * abs(lo))
        val upperSlack = maxOf(absTol * effUpperScale, relTol * abs(hi))
        val lowerViolated = hasLo && canRefuteRel && if (row.lowerStrict) {
            greatestFeasible <= lo
        } else {
            greatestFeasible < lo - (lowerSlack + relTol * max.magnitude)
        }
        val upperViolated = hasHi && canRefuteRel && if (row.upperStrict) {
            leastFeasible >= hi
        } else {
            leastFeasible > hi + (upperSlack + relTol * min.magnitude)
        }
        if (lowerViolated || upperViolated) return handleViolatedRow(matrix, row, scan)

        // Vacuousness uses zero slack so nominal constraints are never weakened.
        val lowerVacuous = !hasLo || if (row.lowerStrict) least > lo else least >= lo
        val upperVacuous = !hasHi || if (row.upperStrict) greatest < hi else greatest <= hi
        if (lowerVacuous && upperVacuous) return handleVacuousRow(matrix, row, scan)

        if (!row.isUnconditional || !canRefuteRel) return RowOutcome.Keep(row)

        val remainder = DoubleArray(4)
        // A lower side is tightened as the upper side of the negated row, whose rounding mirrors it exactly.
        fun tightenSide(end: NumericalEnd, bound: Double, slack: Double, isUpper: Boolean): Boolean {
            val sign = if (isUpper) 1.0 else -1.0
            for (k in end.tightenable) {
                if (matrix.infeasible) return false
                end.remainderWithout(k, remainder)
                val sumWithout = remainder[0]
                val magWithout = remainder[1]
                val slackWithout = remainder[2]
                val errMag = remainder[3]
                if (!sumWithout.isFinite() || !magWithout.isFinite() || !slackWithout.isFinite()) continue
                val error = gamma * (errMag + abs(bound)) + RELAXED_ROUNDING_ERROR_FLOOR
                val boundSlackPart = slackWithout * (1.0 + gamma)
                val raw = (
                    (sign * bound + slack + boundSlackPart) - sign * sumWithout + relTol * magWithout + error
                ).nextUp()
                if (!raw.isFinite()) continue
                val rhs = sign * adjustForRelTol(raw, relTol)
                if (!rhs.isFinite()) continue
                if (!tightenNumericalTerm(matrix, row.refs[k], coeffs[k], maxAbsCoeff, rhs, isUpper, scan)) return false
            }
            return true
        }
        if (hasHi && !upperVacuous && !row.upperStrict && !tightenSide(min, hi, upperSlack, isUpper = true)) {
            return RowOutcome.Infeasible
        }
        if (hasLo && !lowerVacuous && !row.lowerStrict && !tightenSide(max, lo, lowerSlack, isUpper = false)) {
            return RowOutcome.Infeasible
        }
        val dropsSide = hasLo && hasHi && (lowerVacuous || upperVacuous)
        return RowOutcome.Keep(if (dropsSide) row.withoutSide(dropLower = lowerVacuous) else row)
    }

    // One end of a row's activity in binary64, with the summed term magnitudes and real column bound slacks
    // that its rounding error and source-feasible envelope grow with.
    private class NumericalEnd(size: Int) {
        private val terms = DoubleArray(size)
        private val boundSlacks = DoubleArray(size)
        private var sum = 0.0
        private var boundSlackSum = 0.0
        private var infCount = 0
        private var infIdx = -1
        var magnitude = 0.0
            private set

        private val overflows: Boolean get() = !sum.isFinite() || !magnitude.isFinite() || !boundSlackSum.isFinite()

        fun add(k: Int, term: Double, boundSlack: Double) {
            if (term.isFinite()) {
                terms[k] = term
                boundSlacks[k] = boundSlack
                sum += term
                magnitude += abs(term)
                boundSlackSum += boundSlack
            } else {
                infCount++
                infIdx = k
            }
        }

        // This end moved outward by its rounding error, or infinite when it has no finite sum.
        fun outward(gamma: Double, sign: Double): Double {
            if (infCount > 0 || overflows) return sign * Double.POSITIVE_INFINITY
            return sum + sign * (gamma * magnitude + RELAXED_ROUNDING_ERROR_FLOOR)
        }

        // This end moved outward by both rounding error and every finite real column's bound slack.
        fun outwardWithBoundSlack(gamma: Double, sign: Double): Double {
            if (infCount > 0 || overflows) return sign * Double.POSITIVE_INFINITY
            return sum + sign * (boundSlackSum * (1.0 + gamma) + gamma * magnitude + RELAXED_ROUNDING_ERROR_FLOOR)
        }

        // The terms that the others leave a finite remainder for.
        val tightenable: IntRange
            get() = when {
                overflows || infCount > 1 -> IntRange.EMPTY
                infCount == 1 -> infIdx..infIdx
                else -> terms.indices
            }

        // Writes [sumWithout, magWithout, slackWithout, errMag] for all terms except k.
        // Recomputes directly when term k dominates the sum or bound-slack sum (at most twice per row, so O(n)
        // total across the row), eliminating catastrophic cancellation when a real column carries a huge bound.
        fun remainderWithout(k: Int, out: DoubleArray) {
            if (infCount == 1) {
                out[0] = sum
                out[1] = magnitude
                out[2] = boundSlackSum
                out[3] = magnitude
                return
            }
            if (abs(terms[k]) <= 0.5 * magnitude && boundSlacks[k] <= 0.5 * boundSlackSum) {
                out[0] = sum - terms[k]
                out[1] = (magnitude - abs(terms[k])).coerceAtLeast(0.0)
                out[2] = (boundSlackSum - boundSlacks[k]).coerceAtLeast(0.0)
                out[3] = magnitude
                return
            }
            var s = 0.0
            var m = 0.0
            var b = 0.0
            for (j in terms.indices) {
                if (j == k) continue
                val t = terms[j]
                s += t
                m += abs(t)
                b += boundSlacks[j]
            }
            out[0] = s
            out[1] = m
            out[2] = b
            out[3] = m
        }
    }

    private fun tightenNumericalTerm(
        matrix: PresolveMatrix,
        ref: Int,
        c: Double,
        maxAbsCoeff: Double,
        rhs: Double,
        isUpper: Boolean,
        scan: PresolveScan,
    ): Boolean {
        if (Term.isBool(ref)) {
            return pinAdmitted(
                matrix, ref, if (isUpper) 0.0 <= rhs else 0.0 >= rhs, if (isUpper) c <= rhs else c >= rhs, scan,
            )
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
        // Guard against tiny-coefficient amplification on ill-conditioned rows before writing real bounds.
        if (abs(c) < ROW_SWEEP_REAL_MIN_COEFF_RATIO * maxAbsCoeff) return true
        // Numerical mode tightens real column boxes with outward-rounded binary64 endpoints while keeping
        // the originating rows live until proven vacuous at zero slack, guarding against Zeno ping-pong.
        val r = Term.realVar(ref)
        val columns = matrix.columns
        val curLo = columns.realLower(r)
        val curHi = columns.realUpper(r)
        if (tightenUpperSide) {
            val improves = !curHi.isFinite() || safe <= curLo ||
                (curHi - safe > maxOf(ROW_SWEEP_REAL_MIN_ABS, ROW_SWEEP_REAL_MIN_REL * maxOf(abs(curHi), abs(safe))))
            if (improves) matrix.tightenRealUpper(r, safe, scan)
        } else {
            val improves = !curLo.isFinite() || safe >= curHi ||
                (safe - curLo > maxOf(ROW_SWEEP_REAL_MIN_ABS, ROW_SWEEP_REAL_MIN_REL * maxOf(abs(curLo), abs(safe))))
            if (improves) matrix.tightenRealLower(r, safe, scan)
        }
        return !matrix.infeasible
    }

    private fun handleViolatedRow(matrix: PresolveMatrix, row: MatrixRow, scan: PresolveScan): RowOutcome {
        if (row.isUnconditional) return RowOutcome.Infeasible
        matrix.pinBool(row.activator, false, scan)
        return if (matrix.infeasible) RowOutcome.Infeasible else RowOutcome.Tombstone
    }

    private fun handleVacuousRow(matrix: PresolveMatrix, row: MatrixRow, scan: PresolveScan): RowOutcome {
        if (row.isUnconditional) return RowOutcome.Tombstone
        matrix.pinBool(row.activator, true, scan)
        return if (matrix.infeasible) RowOutcome.Infeasible else RowOutcome.Tombstone
    }

    // --- Rule (c): GCD reduction and bounded-integer / knapsack coefficient clamping ---

    private fun applyStrengthenPass(
        matrix: PresolveMatrix,
        row: MatrixRow,
        scan: PresolveScan,
    ): RowOutcome {
        if (row.hasReals || row is MatrixRow.DoubleRow) return RowOutcome.Keep(row)
        val columns = matrix.columns
        if (row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) return RowOutcome.Keep(row)
        if (columns.toleranceAdmitsIntegers()) return RowOutcome.Keep(row)
        return when (row) {
            is MatrixRow.LongRow -> if (columns.rowAdmitsIntegerSlack(row.coeffs)) {
                RowOutcome.Keep(row)
            } else {
                strengthenLongRow(matrix, row, scan)
            }
            is MatrixRow.WideRow ->
                if (columns.semantics.relaxesRows(0)) RowOutcome.Keep(row) else strengthenWideRow(row, scan)
            is MatrixRow.DoubleRow -> RowOutcome.Keep(row)
        }
    }

    private fun strengthenLongRow(
        matrix: PresolveMatrix,
        row: MatrixRow.LongRow,
        scan: PresolveScan,
    ): RowOutcome {
        if (scan.poll()) return RowOutcome.Interrupted
        scan.charge(row.size.toLong())
        val g = PresolveShared.gcdOf(row.coeffs)
        if (row.excluded) {
            if (equalityIsIndivisible(row.lower, g)) return RowOutcome.Tombstone
            if (g <= 1L) return RowOutcome.Keep(row)
            val reduced = MatrixRow.LongRow(
                refs = row.refs,
                coeffs = PresolveShared.divAll(row.coeffs, g),
                hasLower = false,
                lower = row.lower / g,
                hasUpper = false,
                upper = 0L,
                excluded = true,
                activator = row.activator,
            )
            return RowOutcome.Keep(reduced)
        }
        if (row.hasLower && row.hasUpper && row.lower == row.upper && equalityIsIndivisible(row.lower, g)) {
            return RowOutcome.Infeasible
        }
        val gcdReduced = if (g > 1L) {
            val newLo = if (row.hasLower) ceilDivLong(row.lower, g) else 0L
            val newHi = if (row.hasUpper) row.upper.floorDiv(g) else 0L
            if (row.hasLower && row.hasUpper && newLo > newHi) return RowOutcome.Infeasible
            MatrixRow.LongRow(
                refs = row.refs,
                coeffs = PresolveShared.divAll(row.coeffs, g),
                hasLower = row.hasLower,
                lower = newLo,
                hasUpper = row.hasUpper,
                upper = newHi,
                activator = row.activator,
            )
        } else {
            row
        }
        return liftBoundedRow(matrix.columns, gcdReduced)
    }

    private fun strengthenWideRow(row: MatrixRow.WideRow, scan: PresolveScan): RowOutcome {
        scan.charge(row.size.toLong())
        var g = BIG_ZERO
        for (c in row.coeffs) {
            g = g.gcd(c.abs())
            if (g == BIG_ONE) break
        }
        if (row.excluded) {
            val pt = row.lower ?: return RowOutcome.Keep(row)
            if (equalityIsIndivisible(pt, g)) return RowOutcome.Tombstone
            if (g <= BIG_ONE) return RowOutcome.Keep(row)
            return RowOutcome.Keep(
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
            return RowOutcome.Infeasible
        }
        if (g <= BIG_ONE) return RowOutcome.Keep(row)
        val newLo = row.lower?.let { ceilDiv(it, g) }
        val newHi = row.upper?.let { floorDiv(it, g) }
        if (newLo != null && newHi != null && newLo > newHi) return RowOutcome.Infeasible
        return RowOutcome.Keep(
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
    private fun liftBoundedRow(columns: MatrixColumns, row: MatrixRow.LongRow): RowOutcome {
        // Only one-sided inequalities lift; equalities and two-sided intervals tie both directions.
        if (row.hasLower == row.hasUpper) return RowOutcome.Keep(row)
        val n = row.size
        for (k in 0 until n) {
            val ref = row.refs[k]
            if (Term.isInt(ref) && !columns.isIntClosed(Term.intVar(ref))) {
                return RowOutcome.Keep(row)
            }
        }
        return try {
            liftBoundedRowExact(columns, row)
        } catch (_: CheckedLongOverflowException) {
            RowOutcome.Keep(row)
        }
    }

    private fun liftBoundedRowExact(columns: MatrixColumns, row: MatrixRow.LongRow): RowOutcome {
        val negate = row.hasLower
        val bound = if (negate) subExact(0L, row.lower) else row.upper
        val n = row.size
        var b = bound
        var amax = 0L
        var maxUnfixedMagnitude = 0L
        for (k in 0 until n) {
            val a = if (negate) subExact(0L, row.coeffs[k]) else row.coeffs[k]
            val lo = columns.end(row.refs[k], lower = true)
            val hi = columns.end(row.refs[k], lower = false)
            val cap = subExact(hi, lo)
            val magnitude = if (a < 0L) subExact(0L, a) else a
            val zeroEnd = if (a >= 0L) lo else hi
            b = subExact(b, mulExact(a, zeroEnd))
            amax = addExact(amax, mulExact(magnitude, cap))
            if (cap > 0L) maxUnfixedMagnitude = maxOf(maxUnfixedMagnitude, magnitude)
        }
        val d = subExact(amax, b)
        if (d <= 0L) return RowOutcome.Tombstone
        if (maxUnfixedMagnitude <= d) return RowOutcome.Keep(row)

        val newCoeffs = LongArray(n)
        var newBound = -d
        for (k in 0 until n) {
            val a = if (negate) subExact(0L, row.coeffs[k]) else row.coeffs[k]
            val lo = columns.end(row.refs[k], lower = true)
            val hi = columns.end(row.refs[k], lower = false)
            val cap = subExact(hi, lo)
            val magnitude = if (a < 0L) subExact(0L, a) else a
            val lifted = if (cap > 0L) minOf(magnitude, d) else magnitude
            newCoeffs[k] = if (a >= 0L) lifted else -lifted
            newBound = addExact(newBound, mulExact(lifted, cap))
        }
        for (k in 0 until n) {
            val a = newCoeffs[k]
            val lo = columns.end(row.refs[k], lower = true)
            val hi = columns.end(row.refs[k], lower = false)
            newBound = if (a >= 0L) {
                addExact(newBound, mulExact(a, lo))
            } else {
                subExact(newBound, mulExact(-a, hi))
            }
        }
        return RowOutcome.Keep(
            MatrixRow.LongRow(
                refs = row.refs,
                coeffs = newCoeffs,
                hasLower = false,
                lower = 0L,
                hasUpper = true,
                upper = newBound,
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
        if (columns.rowAdmitsIntegerSlack(row.coeffs)) return true
        val b = row.lower
        val n = row.size
        if (n < 2 || !fitsHalfLong(b)) return true
        for (k in 0 until n) {
            if ((k and (ROW_SWEEP_POLL_STRIDE - 1)) == 0 && scan.poll()) return false
            if (!fitsHalfLong(row.coeffs[k])) return true
        }
        scan.charge(n.toLong())
        if (scan.poll()) return false

        val gcds = RowGcds.of(n, coefficient = { idx -> row.coeffs[idx] }) { left, right ->
            gcdMagnitude(left, right).toLong()
        }
        for (j in 0 until n) {
            if (j > 0 && (j and (ROW_SWEEP_POLL_STRIDE - 1)) == 0 && scan.poll()) return false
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
            val spanCap = matrix.tuning.domainCarveSpanCap
            val dom = if (carveSmallDomains && columns.isIntClosed(v)) columns.closedIntDomainOrNull(v) else null
            val live = dom?.spanOrNull(spanCap)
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
                val updatedLive = updatedDom.spanOrNull(spanCap) ?: continue
                val remove = LongArrayList()
                var scanned = 0
                while (scanned < updatedLive.size) {
                    val end = minOf(scanned + ROW_SWEEP_POLL_STRIDE, updatedLive.size)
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
}

// The largest x with `x <= rhs + relTol * |x|`, rounded outward.
internal fun adjustForRelTol(rhs: Double, relTol: Double): Double {
    if (relTol == 0.0) return rhs
    val denom = if (rhs >= 0.0) (1.0 - relTol) else (1.0 + relTol)
    return (rhs / denom).nextUp()
}
