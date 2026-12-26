package com.eignex.klause.presolve.linear

import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.lp.lattice.SparseIntRow
import com.eignex.klause.lp.lattice.bareissEchelon
import com.eignex.klause.presolve.EQUALITY_ROW_READ_WORK_WEIGHT
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixColumns
import com.eignex.klause.presolve.MatrixPassResult
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveScan
import com.eignex.klause.presolve.fitsPresolveWork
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
import com.eignex.util.numbers.saturatedMul
import com.eignex.util.numbers.times

// Exact sparse elimination over unconditional equalities directly on PresolveMatrix. Tagged coordinates keep
// integer and real namespaces disjoint. Only a whole single-equality slot can be tombstoned; implied rows from
// non-linear factors remain premises. Binary partition equations retain finite search structure.
internal object DependentEqualities {
    fun dropImpliedOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
    ): MatrixPassResult {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (cursor.hasVisitedSlots) {
            if (!matrix.changeLog.hasPendingSlots(cursor)) return MatrixPassResult.UNCHANGED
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
                return MatrixPassResult.UNCHANGED
            }
        }
        return PresolveScan(control).use { scan -> dropImpliedWithin(matrix, cursor, scan) }
    }

    fun isUnconditionalExactEquality(row: MatrixRow): Boolean =
        row.lowerDivisor == BIG_ONE && FloatDependentEqualities.isUnconditionalNumericalEquality(row)

    private fun dropImpliedWithin(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        scan: PresolveScan,
    ): MatrixPassResult {
        val rowReadWork = EQUALITY_ROW_READ_WORK_WEIGHT
        val columns = MutableIntIntMap()
        val references = IntArrayList()
        val droppableSlotOf = IntArrayList()
        val rows = ArrayList<SparseIntRow>()
        val rhs = ArrayList<BigInt>()
        val exactDrops = IntArrayList()
        // Exact elimination decides only unrelaxed exact rows; tolerance-relaxed rows (real rows in typed-float
        // formats, and every row in untyped decimal formats) use pure binary64 elimination in FloatDependentEqualities.
        val relaxed = matrix.columns.relaxesRows

        // Null while the scan goes on. A negative [slot] marks a premise that cannot be dropped.
        fun admit(terms: Map<Int, BigInt>, bound: BigInt, slot: Int): MatrixPassResult? {
            if (terms.isEmpty()) {
                if (!bound.isZero()) {
                    matrix.markInfeasible()
                    return MatrixPassResult.REFUTED
                }
                if (slot >= 0) exactDrops.add(slot)
                return null
            }
            val droppable = slot >= 0 && !isBinaryPartition(terms, bound, matrix.columns)
            appendRow(terms, bound, if (droppable) slot else -1, columns, references, droppableSlotOf, rows, rhs)
            return null
        }

        for (slot in 0 until matrix.slotCount) {
            if (!matrix.isLive(slot)) continue
            if (scan.poll()) return MatrixPassResult.INTERRUPTED
            scan.charge(rowReadWork)
            val mRow = matrix.rowOrNull(slot)
            if (mRow != null) {
                if (!isUnconditionalExactEquality(mRow)) continue
                if (scan.poll()) return MatrixPassResult.INTERRUPTED
                PresolveMatrix.recordRowVisit(scan, 1L)
                if (matrix.columns.semantics.relaxesRows(mRow.realCount) || (relaxed && mRow is MatrixRow.DoubleRow)) {
                    continue
                }
                val extracted = exactMatrixRow(mRow, rowReadWork, scan)
                if (scan.stopped || scan.poll()) return MatrixPassResult.INTERRUPTED
                if (extracted == null) continue
                val (terms, bound) = extracted
                admit(terms, bound, slot)?.let { return it }
            } else {
                val factor = matrix.factorOrNull(slot) ?: continue
                for (declared in factor.impliedLinearRows) {
                    if (scan.poll()) return MatrixPassResult.INTERRUPTED
                    if (declared.relation != LinearOp.EQ || declared.activator != LinearRow.ALWAYS || declared.strict) {
                        continue
                    }
                    if (relaxed && (matrix.columns.semantics.relaxesRows(0) || !isIntegral(declared))) continue
                    val extracted = exactLinearRow(declared, rowReadWork, scan)
                    if (scan.stopped || scan.poll()) return MatrixPassResult.INTERRUPTED
                    if (extracted == null) continue
                    val (terms, bound) = extracted
                    admit(terms, bound, slot = -1)?.let { return it }
                }
            }
        }
        if (scan.stopped || scan.poll()) return MatrixPassResult.INTERRUPTED
        if (rows.size >= 2) {
            val echelon = bareissEchelon(rows, columns.size, rhs.toTypedArray(), scan)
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

    private fun exactMatrixRow(
        row: MatrixRow,
        rowReadWork: Long,
        scan: PresolveScan,
    ): Pair<Map<Int, BigInt>, BigInt>? {
        if (row.hasBools) return null
        if (!scan.fitsPresolveWork(saturatedMul(rowReadWork, row.size.toLong()))) {
            scan.stopped = true
            return null
        }
        return when (row) {
            is MatrixRow.LongRow ->
                termsOf(row, bigIntOf(row.lower), rowReadWork, scan) { bigIntOf(row.coeffs[it]) }
            is MatrixRow.WideRow ->
                termsOf(row, row.lower ?: return null, rowReadWork, scan) { row.coeffs[it] }
            is MatrixRow.DoubleRow -> {
                val values = ArrayList<BigFraction>(row.size + 1)
                values.add(BigFraction.ofDouble(row.lower) ?: return null)
                scan.charge(saturatedMul(rowReadWork, row.size.toLong()))
                for (k in 0 until row.size) {
                    if (scan.poll()) return null
                    values.add(BigFraction.ofDouble(row.coeffs[k]) ?: return null)
                }
                // Binary64 denominators are powers of two, so the largest clears the entire row.
                val denominator = values.maxBy { it.denominatorBitLength() }.den
                termsOf(row, values[0].num * (denominator / values[0].den), rowReadWork, scan) {
                    values[it + 1].num * (denominator / values[it + 1].den)
                }
            }
        }
    }

    private inline fun termsOf(
        row: MatrixRow,
        bound: BigInt,
        rowReadWork: Long,
        scan: PresolveScan,
        coefficient: (Int) -> BigInt,
    ): Pair<Map<Int, BigInt>, BigInt>? {
        val boundWork = saturatedMul(rowReadWork, wordCount(bound))
        if (!scan.fitsPresolveWork(boundWork)) {
            scan.stopped = true
            return null
        }
        scan.charge(boundWork)
        if (scan.poll()) return null
        val terms = HashMap<Int, BigInt>(row.size)
        for (k in 0 until row.size) {
            val coeff = coefficient(k)
            val termWork = saturatedMul(rowReadWork, wordCount(coeff))
            if (!scan.fitsPresolveWork(termWork)) {
                scan.stopped = true
                return null
            }
            scan.charge(termWork)
            if (scan.poll()) return null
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
        if (!scan.fitsPresolveWork(saturatedMul(rowReadWork, sourceSize.toLong()))) {
            scan.stopped = true
            return null
        }
        val realValues = if (constants is RealConstants) {
            val values = ArrayList<BigFraction>(row.size + 1)
            values.add(BigFraction.ofDouble(constants.bound) ?: return null)
            scan.charge(saturatedMul(rowReadWork, constants.sourceSize.toLong()))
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
        val boundWork = saturatedMul(rowReadWork, wordCount(bound))
        if (!scan.fitsPresolveWork(boundWork)) {
            scan.stopped = true
            return null
        }
        scan.charge(boundWork)
        if (scan.poll()) return null
        val merged = HashMap<Int, BigInt>(row.size)
        for (k in 0 until row.size) {
            if (scan.poll()) return null
            val ref = row.ref(k)
            if (!Term.isInt(ref) && !Term.isReal(ref)) return null
            val coefficient = if (constants is IntegralConstants) {
                constants.exactCoeff(k)
            } else {
                realValues!![k + 1].num * (denominator / realValues[k + 1].den)
            }
            val coeffWork = saturatedMul(rowReadWork, wordCount(coefficient))
            if (!scan.fitsPresolveWork(coeffWork)) {
                scan.stopped = true
                return null
            }
            scan.charge(coeffWork)
            if (scan.poll()) return null
            val sum = (merged[ref] ?: BIG_ZERO) + coefficient
            if (sum.isZero()) merged.remove(ref) else merged[ref] = sum
        }
        return merged to bound
    }

    private fun wordCount(value: BigInt): Long {
        val bits = value.magnitudeBitLength()
        return if (bits <= Long.SIZE_BITS) 1L else ((bits - 1) / Long.SIZE_BITS + 1).toLong()
    }
}
