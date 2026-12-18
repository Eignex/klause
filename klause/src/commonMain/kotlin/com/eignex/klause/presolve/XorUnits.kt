package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Xor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.collections.storage.PackedBits
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.rem

internal class XorUnitsResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

internal object XorUnits {

    // In `rows × pivots × words`. Past it only the globally implied root units go underived; the parity rows
    // still propagate normally.
    private const val XOR_ELIMINATION_WORK_CAP = 100_000_000L

    // One-shot GF(2) elimination directly over PresolveMatrix: reads live Xor factors and unconditional
    // exact integral equalities, skips unchanged rounds via MatrixChangeCursor, and pins derived units
    // and 0/1 integer bounds directly into matrix.columns.
    fun deriveOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
    ): XorUnitsResult {
        if (matrix.infeasible) {
            return XorUnitsResult(changed = false, infeasible = true, interrupted = false)
        }
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingBoolCols(cursor) &&
            !matrix.changeLog.hasPendingIntCols(cursor)
        ) {
            return XorUnitsResult(changed = false, infeasible = false, interrupted = false)
        }
        return ScanMeter(control).use { work ->
            if (!work.check()) return@use XorUnitsResult(changed = false, infeasible = false, interrupted = true)
            val system = MatrixParitySystem(matrix, work, control)
            if (!system.collect() || !work.check()) {
                return@use XorUnitsResult(changed = false, infeasible = false, interrupted = true)
            }
            if (system.infeasible) {
                matrix.markInfeasible()
                matrix.syncCursor(cursor)
                return@use XorUnitsResult(changed = true, infeasible = true, interrupted = false)
            }
            if (system.rows.isEmpty() || system.columns.isEmpty()) {
                matrix.syncCursor(cursor)
                return@use XorUnitsResult(changed = false, infeasible = false, interrupted = false)
            }
            val vars = system.columns.toLongArray()
            val indexOf = MutableLongIntMap(vars.size)
            for (i in vars.indices) indexOf.put(vars[i], i)
            val words = (vars.size + 63) ushr 6
            val rowCount = system.rows.size
            if (rowCount.toLong() * minOf(rowCount, vars.size) > XOR_ELIMINATION_WORK_CAP / words) {
                matrix.syncCursor(cursor)
                return@use XorUnitsResult(changed = false, infeasible = false, interrupted = false)
            }
            val initWork = rowCount.toLong() * words
            if (!control.fitsPresolveWork(initWork) || control()) {
                return@use XorUnitsResult(changed = false, infeasible = false, interrupted = true)
            }
            control.charge(initWork)
            val rows = Array(rowCount) { LongArray(words) }
            val rhs = IntArray(rowCount)
            for (r in 0 until rowCount) {
                system.rows[r].forEach { column -> PackedBits.set(rows[r], indexOf.getOrDefault(column, -1)) }
                rhs[r] = system.rhs[r]
            }

            var pivotRow = 0
            for (col in vars.indices) {
                val searchWork = (rows.size - pivotRow).coerceAtLeast(1).toLong()
                if (!control.fitsPresolveWork(searchWork) || control()) {
                    return@use XorUnitsResult(changed = false, infeasible = false, interrupted = true)
                }
                control.charge(searchWork)
                var sel = -1
                for (r in pivotRow until rows.size) {
                    if (PackedBits.has(rows[r], col)) {
                        sel = r
                        break
                    }
                }
                if (sel < 0) continue
                val elimWork = rowCount.toLong() * words
                if (!control.fitsPresolveWork(elimWork) || control()) {
                    return@use XorUnitsResult(changed = false, infeasible = false, interrupted = true)
                }
                control.charge(elimWork)
                if (sel != pivotRow) {
                    val tmpMask = rows[pivotRow]
                    rows[pivotRow] = rows[sel]
                    rows[sel] = tmpMask
                    val tmpRhs = rhs[pivotRow]
                    rhs[pivotRow] = rhs[sel]
                    rhs[sel] = tmpRhs
                }
                for (r in rows.indices) {
                    if (r != pivotRow && PackedBits.has(rows[r], col)) {
                        PackedBits.xorInto(rows[r], rows[pivotRow])
                        rhs[r] = rhs[r] xor rhs[pivotRow]
                    }
                }
                pivotRow++
                if (pivotRow == rows.size) break
            }

            if (control()) return@use XorUnitsResult(changed = false, infeasible = false, interrupted = true)
            val forced = HashMap<Long, Boolean>()
            for (r in rows.indices) {
                when (PackedBits.popcount(rows[r])) {
                    0 -> if (rhs[r] == 1) {
                        matrix.markInfeasible()
                        matrix.syncCursor(cursor)
                        return@use XorUnitsResult(changed = true, infeasible = true, interrupted = false)
                    }
                    1 -> {
                        val column = vars[PackedBits.firstSet(rows[r])]
                        val value = rhs[r] == 1
                        if ((forced.put(column, value) ?: value) != value) {
                            matrix.markInfeasible()
                            matrix.syncCursor(cursor)
                            return@use XorUnitsResult(changed = true, infeasible = true, interrupted = false)
                        }
                    }
                    else -> {}
                }
            }
            var changed = false
            for ((column, value) in forced.entries.sortedBy { it.key }) {
                val v = (column ushr 1).toInt()
                if (column and 1L == 0L) {
                    if (matrix.pinBool(v, value, control)) changed = true
                } else {
                    val fixed = if (value) 1L else 0L
                    if (matrix.tightenIntLower(v, fixed, control)) changed = true
                    if (matrix.tightenIntUpper(v, fixed, control)) changed = true
                }
                if (matrix.infeasible) {
                    matrix.syncCursor(cursor)
                    return@use XorUnitsResult(changed = true, infeasible = true, interrupted = false)
                }
            }
            matrix.syncCursor(cursor)
            XorUnitsResult(changed = changed, infeasible = false, interrupted = false)
        }
    }

    private class MatrixParitySystem(
        private val matrix: PresolveMatrix,
        private val work: ScanMeter,
        private val control: ExecutionControl,
    ) {
        val columns = LinkedHashSet<Long>()
        val rows = ArrayList<LongHashSet>()
        val rhs = IntArrayList()
        private val cols = matrix.columns
        private val skipIntegralEqualities =
            cols.semantics.relaxesRows(0) && (cols.absTolerance >= 0.5 || cols.relTolerance > 0.0)
        var infeasible = false
            private set

        fun collect(): Boolean {
            for (slot in 0 until matrix.slotCount) {
                if (!matrix.isLive(slot)) continue
                if (!work.visit(1L)) return false
                if (matrix.isNonLinear(slot)) {
                    val f = matrix.factorOrNull(slot)
                    if (f is Xor && !addXor(f)) return false
                } else if (!skipIntegralEqualities) {
                    val row = matrix.rowOrNull(slot) ?: continue
                    if (!addEqualityRow(row)) return false
                }
            }
            return true
        }

        private fun addXor(x: Xor): Boolean {
            val row = LongHashSet()
            var parity = x.targetParity
            for (lit in x.literals) {
                if (!work.visit(1L)) return false
                val v = Lit.variable(lit)
                val fixed = cols.boolValueOrNull(v)
                if (fixed == null) {
                    toggle(row, boolColumn(v))
                } else if (fixed) {
                    parity = parity xor 1
                }
                if (!Lit.isPositive(lit)) parity = parity xor 1
            }
            add(row, parity)
            return true
        }

        private fun addEqualityRow(row: MatrixRow): Boolean {
            if (!row.isUnconditional || row.excluded || row.hasReals || row.hasBools) return true
            if (row.lowerDivisor != BIG_ONE || row.upperDivisor != BIG_ONE) return true
            when (row) {
                is MatrixRow.LongRow -> {
                    if (!row.hasLower || !row.hasUpper || row.lower != row.upper) return true
                    PresolveMatrix.recordRowVisit(control, 1L)
                    val support = LongHashSet()
                    var parity = if (row.lower.isOdd()) 1 else 0
                    for (k in 0 until row.size) {
                        if (!work.visit(1L)) return false
                        if (!row.coeffs[k].isOdd()) continue
                        val v = Term.intVar(row.refs[k])
                        if (!cols.isIntClosed(v)) return true
                        val lo = cols.intLower(v)
                        val hi = cols.intUpper(v)
                        when {
                            lo == hi -> parity = parity xor (lo and 1L).toInt()
                            lo == 0L && hi == 1L -> toggle(support, intColumn(v))
                            else -> return true
                        }
                    }
                    add(support, parity)
                    return true
                }
                is MatrixRow.WideRow -> {
                    val loBound = row.lower ?: return true
                    val hiBound = row.upper ?: return true
                    if (loBound != hiBound) return true
                    PresolveMatrix.recordRowVisit(control, 1L)
                    val support = LongHashSet()
                    var parity = if (loBound.isOdd()) 1 else 0
                    for (k in 0 until row.size) {
                        if (!work.visit(1L)) return false
                        if (!row.coeffs[k].isOdd()) continue
                        val v = Term.intVar(row.refs[k])
                        if (!cols.isIntClosed(v)) return true
                        val lo = cols.intLower(v)
                        val hi = cols.intUpper(v)
                        when {
                            lo == hi -> parity = parity xor (lo and 1L).toInt()
                            lo == 0L && hi == 1L -> toggle(support, intColumn(v))
                            else -> return true
                        }
                    }
                    add(support, parity)
                    return true
                }
                is MatrixRow.DoubleRow -> return true
            }
        }

        private fun add(row: LongHashSet, parity: Int) {
            if (row.isEmpty()) {
                if (parity == 1) infeasible = true
                return
            }
            row.forEach { columns.add(it) }
            rows.add(row)
            rhs.add(parity)
        }

        private fun toggle(row: LongHashSet, column: Long) {
            if (!row.remove(column)) row.add(column)
        }

        private fun boolColumn(v: Int): Long = v.toLong() shl 1

        private fun intColumn(v: Int): Long = (v.toLong() shl 1) or 1L
    }

    // One-shot GF(2) elimination over the root parity system delegating to the matrix pass.
    fun deriveXorUnits(problem: Problem, cancellation: ExecutionControl = ExecutionControl.Never): SourceDelta {
        if (cancellation()) return SourceDelta()
        val matrix = if (problem is BakedProblem) {
            PresolveMatrixCodec.loadFinite(problem, control = cancellation, foldSingleVar = false)
        } else {
            PresolveMatrixCodec.load(problem, control = cancellation, foldSingleVar = false)
        } ?: return SourceDelta()
        val result = deriveOnMatrix(matrix, matrix.newCursor(), cancellation)
        if (result.infeasible) return SourceDelta(infeasible = true)
        if (!result.changed) return SourceDelta()
        return PresolveMatrixCodec.extractSourceDelta(problem, matrix)
    }
}

private fun BigInt.isOdd(): Boolean = !rem(TWO).isZero()

private fun Long.isOdd(): Boolean = this and 1L != 0L

private val TWO = bigIntOf(2)
