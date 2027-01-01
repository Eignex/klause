package com.eignex.klause.presolve.linear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.presolve.EQUALITY_ROW_READ_WORK_WEIGHT
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.sortedRowColumns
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
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedMul
import com.eignex.util.numbers.times
import kotlin.math.abs

internal val LinearRow.isUnconditionalEquality: Boolean
    get() = relation == LinearOp.EQ && activator == LinearRow.ALWAYS && !strict

// Whether term `ref` is an integer column within 0..1. An equality over such columns whose coefficients all equal its
// bound is a partition, which search needs even when other rows imply it.
internal fun MatrixColumns.isIntWithinUnit(ref: Int): Boolean {
    if (!Term.isInt(ref)) return false
    val v = Term.intVar(ref)
    return isIntClosed(v) && intLower(v) >= 0L && intUpper(v) <= 1L
}

// Dense 0-based column table mapping tagged term references for sparse equality elimination.
internal class DenseColumnIndex {
    private val map = MutableIntIntMap()
    val refs = IntArrayList()
    val size: Int get() = refs.size

    fun indexOf(ref: Int): Int {
        val existing = map.getOrDefault(ref, -1)
        if (existing >= 0) return existing
        val next = refs.size
        refs.add(ref)
        map.put(ref, next)
        return next
    }
}

// Largest magnitude in [coeffs], or NaN when any entry is non-finite (or zero when [rejectZero]).
internal fun maxAbsFinite(coeffs: DoubleArray, rejectZero: Boolean = false): Double {
    var largest = 0.0
    for (c in coeffs) {
        val a = abs(c)
        if (!a.isFinite() || (rejectZero && a == 0.0)) return Double.NaN
        if (a > largest) largest = a
    }
    return largest
}

// Exact sparse elimination over unconditional equalities directly on PresolveMatrix. Tagged coordinates keep
// integer and real namespaces disjoint. Only a whole single-equality slot can be tombstoned; implied rows from
// non-linear factors remain premises. Binary partition equations retain finite search structure.
@InternalKlauseApi
object DependentEqualities {
    fun dropImpliedOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
        exactEqualityEchelon: ExactEqualityEchelon? = null,
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (cursor.hasVisitedSlots) {
            if (!matrix.changeLog.hasPendingSlots(cursor)) return MatrixPassResult.UNCHANGED
            val saved = cursor.copy()
            val touched = matrix.drainChangedSlots(cursor, control) ?: return MatrixPassResult.INTERRUPTED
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
                    if (factor.impliedLinearRows.any { it.isUnconditionalEquality }) {
                        anyNewEq = true
                        break
                    }
                }
            }
            if (!anyNewEq) {
                matrix.syncCursor(cursor)
                return MatrixPassResult.UNCHANGED
            }
            cursor.restoreFrom(saved)
        }
        return PresolveScan(control).use { scan -> dropImpliedWithin(matrix, cursor, scan, exactEqualityEchelon) }
    }

    fun isUnconditionalExactEquality(row: MatrixRow): Boolean =
        row.lowerDivisor == BIG_ONE && FloatDependentEqualities.isUnconditionalNumericalEquality(row)

    private fun dropImpliedWithin(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        scan: PresolveScan,
        exactEqualityEchelon: ExactEqualityEchelon?,
    ): MatrixPassResult {
        val rowReadWork = EQUALITY_ROW_READ_WORK_WEIGHT
        val exactDrops = IntArrayList()
        // Exact elimination decides only unrelaxed exact rows; tolerance-relaxed rows (real rows in typed-float
        // formats, and every row in untyped decimal formats) use pure binary64 elimination in FloatDependentEqualities.
        val relaxed = matrix.columns.relaxesRows
        if (exactEqualityEchelon != null && (!relaxed || !matrix.columns.semantics.relaxesRows(0))) {
            val cols = DenseColumnIndex()
            val droppableSlotOf = IntArrayList()
            val rowIndices = ArrayList<IntArray>()
            val rowValues = ArrayList<Array<BigInt>>()
            val rhs = ArrayList<BigInt>()
            var earlyResult: MatrixPassResult? = null

            // False when elimination terminates early on a contradiction. Negative [slot] marks a premise.
            fun admit(terms: Map<Int, BigInt>, bound: BigInt, slot: Int): Boolean {
                if (terms.isEmpty()) {
                    if (!bound.isZero()) {
                        matrix.markInfeasible()
                        earlyResult = MatrixPassResult.REFUTED
                        return false
                    }
                    if (slot >= 0) exactDrops.add(slot)
                    return true
                }
                val isPartition = terms.all { (ref, coeff) -> coeff == bound && matrix.columns.isIntWithinUnit(ref) }
                val indexed = sortedRowColumns(terms, columnOf = cols::indexOf)
                droppableSlotOf.add(if (isPartition) -1 else slot)
                rowIndices.add(indexed)
                rowValues.add(Array(indexed.size) { terms.getValue(cols.refs[indexed[it]]) })
                rhs.add(bound)
                return true
            }

            val completed = matrix.forEachUnconditionalEquality(
                scan = scan,
                rowFilter = ::isUnconditionalExactEquality,
                onSlot = { scan.charge(rowReadWork) },
                onRow = { slot, mRow ->
                    if (scan.poll()) return@forEachUnconditionalEquality false
                    PresolveMatrix.recordRowVisit(scan, 1L)
                    if (matrix.columns.semantics.relaxesRows(mRow.realCount) ||
                        (relaxed && mRow is MatrixRow.DoubleRow)
                    ) {
                        return@forEachUnconditionalEquality true
                    }
                    val extracted = exactMatrixRow(mRow, rowReadWork, scan)
                    if (scan.stopped || scan.poll()) return@forEachUnconditionalEquality false
                    if (extracted == null) true else admit(extracted.first, extracted.second, slot)
                },
                onImplied = { declared ->
                    if (relaxed && !isIntegral(declared)) return@forEachUnconditionalEquality true
                    val extracted = exactLinearRow(declared, rowReadWork, scan)
                    if (scan.stopped || scan.poll()) return@forEachUnconditionalEquality false
                    if (extracted == null) true else admit(extracted.first, extracted.second, slot = -1)
                },
            )
            earlyResult?.let { return it }
            if (!completed || scan.stopped || scan.poll()) return MatrixPassResult.INTERRUPTED
            if (rowIndices.size >= 2) {
                val echelon = exactEqualityEchelon.eliminate(rowIndices, rowValues, cols.size, rhs.toTypedArray(), scan)
                if (scan.stopped || scan.poll()) return MatrixPassResult.INTERRUPTED
                if (echelon.inconsistent) {
                    matrix.markInfeasible()
                    return MatrixPassResult.REFUTED
                }
                for (rowIdx in echelon.dependentRows) {
                    val s = droppableSlotOf[rowIdx]
                    if (s >= 0) exactDrops.add(s)
                }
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
            if (floatResult.interrupted || scan.stopped || scan.poll()) return MatrixPassResult.INTERRUPTED
            if (floatResult.infeasible) {
                matrix.markInfeasible()
                return MatrixPassResult.REFUTED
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
        return MatrixPassResult(changed = changed)
    }

    private fun isIntegral(row: LinearRow): Boolean =
        row.constants is IntegralConstants && (0 until row.size).none { Term.isReal(row.ref(it)) }

    private fun exactMatrixRow(
        row: MatrixRow,
        rowReadWork: Long,
        scan: PresolveScan,
    ): Pair<Map<Int, BigInt>, BigInt>? {
        if (row.hasBools) return null
        if (!scan.fitsOrStop(saturatedMul(rowReadWork, row.size.toLong()))) return null
        return when (row) {
            is MatrixRow.LongRow ->
                termsOf(row, bigIntOf(row.lower), rowReadWork, scan) { bigIntOf(row.coeffs[it]) }
            is MatrixRow.WideRow ->
                termsOf(row, row.lower ?: return null, rowReadWork, scan) { row.coeffs[it] }
            is MatrixRow.DoubleRow -> {
                val scaled = clearBinary64Row(
                    size = row.size,
                    chargeCount = row.size.toLong(),
                    rowReadWork = rowReadWork,
                    scan = scan,
                    bound = BigFraction.ofDouble(row.lower) ?: return null,
                ) { BigFraction.ofDouble(row.coeffs[it]) } ?: return null
                termsOf(row, scaled[0], rowReadWork, scan) { scaled[it + 1] }
            }
        }
    }

    // Binary64 denominators are powers of two, so the largest denominator clears the entire row.
    private inline fun clearBinary64Row(
        size: Int,
        chargeCount: Long,
        rowReadWork: Long,
        scan: PresolveScan,
        bound: BigFraction,
        coeffAt: (Int) -> BigFraction?,
    ): Array<BigInt>? {
        val values = ArrayList<BigFraction>(size + 1)
        values.add(bound)
        scan.charge(saturatedMul(rowReadWork, chargeCount))
        for (k in 0 until size) {
            if (scan.poll()) return null
            values.add(coeffAt(k) ?: return null)
        }
        val denominator = values.maxBy { it.denominatorBitLength() }.den
        return Array(values.size) { values[it].num * (denominator / values[it].den) }
    }

    private inline fun termsOf(
        row: MatrixRow,
        bound: BigInt,
        rowReadWork: Long,
        scan: PresolveScan,
        coefficient: (Int) -> BigInt,
    ): Pair<Map<Int, BigInt>, BigInt>? {
        if (!scan.spend(saturatedMul(rowReadWork, bigIntWords(bound)))) return null
        val terms = HashMap<Int, BigInt>(row.size)
        for (k in 0 until row.size) {
            val coeff = coefficient(k)
            if (!scan.spend(saturatedMul(rowReadWork, bigIntWords(coeff)))) return null
            if (!coeff.isZero()) terms[row.refs[k]] = coeff
        }
        return terms to bound
    }

    private fun exactLinearRow(
        row: LinearRow,
        rowReadWork: Long,
        scan: PresolveScan,
    ): Pair<Map<Int, BigInt>, BigInt>? {
        val constants = row.constants
        val sourceSize = (constants as? RealConstants)?.sourceSize ?: row.size
        if (!scan.fitsOrStop(saturatedMul(rowReadWork, sourceSize.toLong()))) return null
        val cleared = if (constants is RealConstants) {
            clearBinary64Row(
                size = row.size,
                chargeCount = constants.sourceSize.toLong(),
                rowReadWork = rowReadWork,
                scan = scan,
                bound = BigFraction.ofDouble(constants.bound) ?: return null,
                coeffAt = constants::exactCoeff,
            ) ?: return null
        } else {
            null
        }
        val bound = if (constants is IntegralConstants) constants.exactBound else cleared!![0]
        if (!scan.spend(saturatedMul(rowReadWork, bigIntWords(bound)))) return null
        val merged = HashMap<Int, BigInt>(row.size)
        for (k in 0 until row.size) {
            if (scan.poll()) return null
            val ref = row.ref(k)
            if (!Term.isInt(ref) && !Term.isReal(ref)) return null
            val coefficient = if (constants is IntegralConstants) constants.exactCoeff(k) else cleared!![k + 1]
            if (!scan.spend(saturatedMul(rowReadWork, bigIntWords(coefficient)))) return null
            val sum = (merged[ref] ?: BIG_ZERO) + coefficient
            if (sum.isZero()) merged.remove(ref) else merged[ref] = sum
        }
        return merged to bound
    }
}
