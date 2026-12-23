package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.lp.lattice.EchelonLimits
import com.eignex.klause.lp.lattice.SparseIntRow
import com.eignex.klause.lp.lattice.bareissEchelon
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.sortedRowColumns
import com.eignex.util.collections.Bits
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.div
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times

internal class DependentEqualitiesResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

// Exact sparse elimination over unconditional equalities directly on PresolveMatrix. Tagged coordinates keep
// integer and real namespaces disjoint. Only a whole single-equality slot can be tombstoned; implied rows from
// non-linear factors remain premises. Binary partition equations retain finite search structure.
internal object DependentEqualities {
    // Reading a row or converting one coefficient to exact form, in simplex-operation units. Elimination
    // steps keep the lattice weight, which prices big-integer arithmetic.
    internal const val ROW_READ_WORK_WEIGHT = 45L

    private val limits = EchelonLimits(maxRowEntries = 4096, maxTotalEntries = 262144, maxBits = 4096)

    fun dropImpliedOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
    ): DependentEqualitiesResult {
        if (matrix.infeasible) {
            return DependentEqualitiesResult(changed = false, infeasible = true, interrupted = false)
        }
        if (cursor.hasVisitedSlots) {
            if (!matrix.changeLog.hasPendingSlots(cursor)) {
                return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = false)
            }
            val touched = matrix.drainChangedSlots(cursor, control)
            val relaxed = matrix.columns.relaxesRows
            var anyNewEq = false
            for (slot in touched) {
                val row = matrix.rowOrNull(slot)
                if (row != null) {
                    val isEq = if (relaxed) {
                        FloatDependentEqualities.isUnconditionalNumericalEquality(row)
                    } else {
                        isUnconditionalExactEquality(row)
                    }
                    if (isEq) {
                        anyNewEq = true
                        break
                    }
                } else {
                    val factor = matrix.factorOrNull(slot) ?: continue
                    if (factor.impliedLinearRows.any {
                            it.relation == LinearOp.EQ && it.activator == LinearRow.ALWAYS && !it.strict
                        }
                    ) {
                        anyNewEq = true
                        break
                    }
                }
            }
            if (!anyNewEq) {
                matrix.syncCursor(cursor)
                return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = false)
            }
        }
        return PresolveScan(control).use { scan -> dropImpliedWithin(matrix, cursor, scan) }
    }

    private fun isUnconditionalExactEquality(row: MatrixRow): Boolean = when (row) {
        is MatrixRow.LongRow -> row.isUnconditional && !row.excluded &&
            row.hasLower && row.hasUpper && row.lower == row.upper &&
            !row.lowerStrict && !row.upperStrict &&
            row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE
        is MatrixRow.WideRow -> row.isUnconditional && !row.excluded &&
            row.lower != null && row.upper != null && row.lower == row.upper &&
            !row.lowerStrict && !row.upperStrict &&
            row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE
        is MatrixRow.DoubleRow -> row.isUnconditional && !row.excluded &&
            row.lower.isFinite() && row.upper.isFinite() && row.lower == row.upper &&
            !row.lowerStrict && !row.upperStrict
    }

    private fun dropImpliedWithin(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        scan: PresolveScan,
    ): DependentEqualitiesResult {
        val columns = MutableIntIntMap()
        val references = IntArrayList()
        val droppableSlotOf = IntArrayList()
        val rows = ArrayList<SparseIntRow>()
        val rhs = ArrayList<BigInt>()
        val constantDrops = IntArrayList()
        var entries = 0L
        var exactOverLimit = false
        // Exact elimination decides integer rows only under a tolerance; rows over real variables and floating-point
        // rows use pure binary64 elimination in FloatDependentEqualities instead.
        val relaxed = matrix.columns.relaxesRows

        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (scan.poll()) {
                return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = true)
            }
            scan.charge(ROW_READ_WORK_WEIGHT)
            val mRow = matrix.rowOrNull(slot)
            if (mRow != null) {
                if (!isUnconditionalExactEquality(mRow)) continue
                if (scan.poll()) {
                    return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = true)
                }
                PresolveMatrix.recordRowVisit(scan, 1L)
                if (relaxed && (mRow.hasReals || mRow is MatrixRow.DoubleRow)) continue
                if (exactOverLimit) continue
                val exact = exactMatrixRow(mRow, scan) ?: continue
                if (scan.poll()) {
                    return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = true)
                }
                if (exact.first.isEmpty()) {
                    if (!exact.second.isZero()) {
                        matrix.markInfeasible()
                        return DependentEqualitiesResult(changed = true, infeasible = true, interrupted = false)
                    }
                    constantDrops.add(slot)
                    continue
                }
                entries += exact.first.size
                if (entries > limits.maxTotalEntries) {
                    if (!relaxed) {
                        matrix.syncCursor(cursor)
                        return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = false)
                    }
                    exactOverLimit = true
                    continue
                }
                val removeSlot = !isBinaryPartition(exact.first, exact.second, matrix.columns)
                appendRow(
                    exact.first, exact.second, if (removeSlot) slot else -1,
                    columns, references, droppableSlotOf, rows, rhs,
                )
            } else {
                val factor = matrix.factorOrNull(slot) ?: continue
                for (declared in factor.impliedLinearRows) {
                    if (scan.poll()) {
                        return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = true)
                    }
                    if (declared.relation != LinearOp.EQ || declared.activator != LinearRow.ALWAYS || declared.strict) {
                        continue
                    }
                    if (relaxed && !isIntegral(declared)) continue
                    if (exactOverLimit) continue
                    val exact = exactLinearRow(declared, scan) ?: continue
                    if (scan.poll()) {
                        return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = true)
                    }
                    if (exact.first.isEmpty()) {
                        if (!exact.second.isZero()) {
                            matrix.markInfeasible()
                            return DependentEqualitiesResult(changed = true, infeasible = true, interrupted = false)
                        }
                        continue
                    }
                    entries += exact.first.size
                    if (entries > limits.maxTotalEntries) {
                        if (!relaxed) {
                            matrix.syncCursor(cursor)
                            return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = false)
                        }
                        exactOverLimit = true
                        continue
                    }
                    appendRow(exact.first, exact.second, -1, columns, references, droppableSlotOf, rows, rhs)
                }
            }
        }
        if (scan.stopped || scan.poll()) {
            return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = true)
        }
        val exactDrops = IntArrayList()
        for (k in 0 until constantDrops.size) exactDrops.add(constantDrops[k])
        if (!exactOverLimit && rows.size >= 2) {
            val echelon = bareissEchelon(rows, columns.size, rhs.toTypedArray(), scan, limits)
            if (scan.stopped || scan.poll()) {
                return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = true)
            }
            if (echelon.inconsistent) {
                matrix.markInfeasible()
                return DependentEqualitiesResult(changed = true, infeasible = true, interrupted = false)
            }
            for (rowIdx in echelon.dependentRows) {
                val s = droppableSlotOf[rowIdx]
                if (s >= 0) exactDrops.add(s)
            }
        }

        val floatDrops = if (relaxed) {
            val skipSlots = if (exactDrops.isEmpty()) {
                null
            } else {
                Bits(matrix.slotCount).also { bits ->
                    for (k in 0 until exactDrops.size) bits.set(exactDrops[k])
                }
            }
            val floatResult = FloatDependentEqualities.findDependentAndRefute(matrix, skipSlots, scan)
            if (floatResult.interrupted || scan.stopped || scan.poll()) {
                return DependentEqualitiesResult(changed = false, infeasible = false, interrupted = true)
            }
            if (floatResult.infeasible) {
                matrix.markInfeasible()
                return DependentEqualitiesResult(changed = true, infeasible = true, interrupted = false)
            }
            floatResult.droppedSlots
        } else {
            null
        }

        var changed = false
        for (k in 0 until exactDrops.size) {
            matrix.tombstone(exactDrops[k], scan)
            changed = true
        }
        if (floatDrops != null) {
            for (k in 0 until floatDrops.size) {
                matrix.tombstone(floatDrops[k], scan)
                changed = true
            }
        }
        matrix.syncCursor(cursor)
        return DependentEqualitiesResult(changed = changed, infeasible = false, interrupted = false)
    }

    private fun isIntegral(row: LinearRow): Boolean =
        row.constants is IntegralConstants && (0 until row.size).none { Term.isReal(row.ref(it)) }

    private fun appendRow(
        terms: Map<Int, BigInt>,
        bound: BigInt,
        droppableSlot: Int,
        columns: MutableIntIntMap,
        references: IntArrayList,
        droppableSlotOf: IntArrayList,
        rows: ArrayList<SparseIntRow>,
        rhs: ArrayList<BigInt>,
    ) {
        val indexed = sortedRowColumns(terms, columnOf = { ref ->
            val existing = columns.getOrDefault(ref, -1)
            if (existing >= 0) {
                existing
            } else {
                val next = references.size
                references.add(ref)
                columns.put(ref, next)
                next
            }
        })
        droppableSlotOf.add(droppableSlot)
        rows.add(SparseIntRow(indexed, Array(indexed.size) { terms.getValue(references[indexed[it]]) }))
        rhs.add(bound)
    }

    private fun isBinaryPartition(terms: Map<Int, BigInt>, bound: BigInt, columns: MatrixColumns): Boolean {
        if (bound.isZero()) return false
        for ((ref, coefficient) in terms) {
            if (!Term.isInt(ref) || coefficient != bound) return false
            val v = Term.intVar(ref)
            if (!columns.isIntClosed(v) || columns.intLower(v) < 0L || columns.intUpper(v) > 1L) {
                return false
            }
        }
        return true
    }

    private fun exactMatrixRow(row: MatrixRow, scan: PresolveScan): Pair<Map<Int, BigInt>, BigInt>? {
        if (row.hasBools || row.size > limits.maxRowEntries) return null
        return when (row) {
            is MatrixRow.LongRow -> {
                val bound = bigIntOf(row.lower)
                val merged = HashMap<Int, BigInt>(row.size)
                for (k in 0 until row.size) {
                    scan.charge(ROW_READ_WORK_WEIGHT)
                    if (scan.poll()) return null
                    val coeff = bigIntOf(row.coeffs[k])
                    if (!coeff.isZero()) merged[row.refs[k]] = coeff
                }
                merged to bound
            }
            is MatrixRow.WideRow -> {
                val bound = row.lower ?: return null
                if (bound.magnitudeBitLength() > limits.maxBits) return null
                val merged = HashMap<Int, BigInt>(row.size)
                for (k in 0 until row.size) {
                    scan.charge(ROW_READ_WORK_WEIGHT)
                    if (scan.poll()) return null
                    val coeff = row.coeffs[k]
                    if (coeff.magnitudeBitLength() > limits.maxBits) return null
                    if (!coeff.isZero()) merged[row.refs[k]] = coeff
                }
                merged to bound
            }
            is MatrixRow.DoubleRow -> {
                val values = ArrayList<BigFraction>(row.size + 1)
                values.add(BigFraction.ofDouble(row.lower) ?: return null)
                scan.charge(ROW_READ_WORK_WEIGHT * row.size)
                for (k in 0 until row.size) {
                    if (scan.poll()) return null
                    values.add(BigFraction.ofDouble(row.coeffs[k]) ?: return null)
                }
                // Binary64 denominators are powers of two, so the largest clears the entire row.
                val denominator = values.maxBy { it.denominatorBitLength() }.den
                val bound = values[0].num * (denominator / values[0].den)
                if (bound.magnitudeBitLength() > limits.maxBits) return null
                val merged = HashMap<Int, BigInt>(row.size)
                for (k in 0 until row.size) {
                    scan.charge(ROW_READ_WORK_WEIGHT)
                    if (scan.poll()) return null
                    val coeff = values[k + 1].num * (denominator / values[k + 1].den)
                    if (coeff.magnitudeBitLength() > limits.maxBits) return null
                    if (!coeff.isZero()) merged[row.refs[k]] = coeff
                }
                merged to bound
            }
        }
    }

    private fun exactLinearRow(row: LinearRow, scan: PresolveScan): Pair<Map<Int, BigInt>, BigInt>? {
        val constants = row.constants
        if (((constants as? RealConstants)?.sourceSize ?: row.size) > limits.maxRowEntries) return null
        val realValues = if (constants is RealConstants) {
            val values = ArrayList<BigFraction>(row.size + 1)
            values.add(BigFraction.ofDouble(constants.bound) ?: return null)
            scan.charge(ROW_READ_WORK_WEIGHT * constants.sourceSize)
            for (k in 0 until row.size) {
                if (scan.poll()) return null
                values.add(constants.exactCoeff(k) ?: return null)
            }
            values
        } else {
            null
        }
        val denominator = realValues?.maxBy { it.denominatorBitLength() }?.den ?: BIG_ONE
        val bound = if (constants is IntegralConstants) {
            constants.exactBound
        } else {
            realValues!![0].num * (denominator / realValues[0].den)
        }
        if (bound.magnitudeBitLength() > limits.maxBits) return null
        val merged = HashMap<Int, BigInt>(row.size)
        for (k in 0 until row.size) {
            scan.charge(ROW_READ_WORK_WEIGHT)
            if (scan.poll()) return null
            val ref = row.ref(k)
            if (!Term.isInt(ref) && !Term.isReal(ref)) return null
            val coefficient = if (constants is IntegralConstants) {
                constants.exactCoeff(k)
            } else {
                realValues!![k + 1].num * (denominator / realValues[k + 1].den)
            }
            if (coefficient.magnitudeBitLength() > limits.maxBits) return null
            val sum = (merged[ref] ?: BIG_ZERO) + coefficient
            if (sum.magnitudeBitLength() > limits.maxBits) return null
            if (sum.isZero()) merged.remove(ref) else merged[ref] = sum
        }
        return merged to bound
    }
}
