package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.basis.RationalBasisBuild
import com.eignex.klause.simplex.basis.RationalBasisFactors
import com.eignex.klause.simplex.basis.RationalBasisOrder
import com.eignex.klause.simplex.basis.RationalBasisSolve
import com.eignex.klause.simplex.basis.denseRationalBasis
import com.eignex.klause.simplex.basis.factorRationalColumns
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
enum class LogicalBasisLayoutDecline { INVALID_BASIS, SINGULAR }

// Core columns address structural basis slots; core rows retain their original equation addresses.
@InternalKlauseApi
class LogicalBasisLayout private constructor(
    val structuralSlots: IntArray,
    val retainedRows: IntArray,
    val logicalSlots: IntArray,
) {
    @InternalKlauseApi
    companion object {
        fun prepare(
            structuralColumns: Int,
            rows: Int,
            headings: IntArray,
            column: (Int) -> List<Pair<Int, BigFraction>>,
            charge: (Long, Long) -> Unit,
            decline: (LogicalBasisLayoutDecline) -> Nothing,
        ): LogicalBasisLayout {
            if (structuralColumns < 0 || rows < 0 || headings.size != rows ||
                structuralColumns.toLong() + rows > Int.MAX_VALUE) {
                decline(LogicalBasisLayoutDecline.INVALID_BASIS)
            }
            charge(rows.toLong() * 4L, 256L + rows * 128L)
            val logical = IntArray(rows) { -1 }
            val structural = IntArrayList()
            for (slot in headings.indices) {
                charge(1L, 0L)
                val id = headings[slot]
                if (id !in 0 until structuralColumns + rows) decline(LogicalBasisLayoutDecline.INVALID_BASIS)
                if (id < structuralColumns) {
                    structural.add(slot)
                } else {
                    val support = column(id)
                    if (support.size != 1 || support.single().second != BigFraction.ONE) {
                        decline(LogicalBasisLayoutDecline.INVALID_BASIS)
                    }
                    val row = support.single().first
                    if (row !in logical.indices) decline(LogicalBasisLayoutDecline.INVALID_BASIS)
                    if (logical[row] >= 0) decline(LogicalBasisLayoutDecline.SINGULAR)
                    logical[row] = slot
                }
            }
            val retained = IntArrayList(structural.size)
            for (row in logical.indices) if (logical[row] < 0) retained.add(row)
            if (retained.size != structural.size) decline(LogicalBasisLayoutDecline.INVALID_BASIS)
            return LogicalBasisLayout(structural.toIntArray(), retained.toIntArray(), logical)
        }
    }
}

// Unit basic columns make the basis block triangular after grouping logical rows and slots.
@InternalKlauseApi
class LogicalBasisCore private constructor(
    private val layout: LogicalBasisLayout?,
    private val factors: RationalBasisFactors?,
) {
    fun solve(
        authority: ExactBasisAuthority,
        rhs: List<BigFraction>,
        transpose: Boolean,
        meter: ExactBasisMeter,
    ): List<BigFraction> {
        val reduced = layout
        if (reduced == null || reduced.retainedRows.size == rhs.size) return solveCore(rhs, transpose, meter)
        meter.charge(rhs.size.toLong(), 64L + rhs.size * 8L)
        val result = MutableList(rhs.size) { BigFraction.ZERO }
        if (transpose) solveTranspose(reduced, authority, rhs, result, meter)
        else solvePrimal(reduced, authority, rhs, result, meter)
        meter.poll()
        return result
    }

    private fun solvePrimal(
        layout: LogicalBasisLayout,
        authority: ExactBasisAuthority,
        rhs: List<BigFraction>,
        result: MutableList<BigFraction>,
        meter: ExactBasisMeter,
    ) {
        meter.charge(layout.retainedRows.size.toLong(), 64L + layout.retainedRows.size * 8L)
        val core = solveCore(layout.retainedRows.map { rhs[it] }, false, meter)
        for (i in layout.structuralSlots.indices) {
            meter.charge()
            result[layout.structuralSlots[i]] = core[i]
        }
        for (row in layout.logicalSlots.indices) {
            meter.charge()
            val slot = layout.logicalSlots[row]
            if (slot >= 0) result[slot] = rhs[row]
        }
        for (slot in layout.structuralSlots) {
            val basic = result[slot]
            if (basic.isZero) continue
            for ((row, value) in authority.matrix[authority.headings[slot]]) {
                meter.charge()
                val logical = layout.logicalSlots[row]
                if (logical >= 0) result[logical] = meter.subtractProduct(result[logical], value, basic)
            }
        }
    }

    private fun solveTranspose(
        layout: LogicalBasisLayout,
        authority: ExactBasisAuthority,
        rhs: List<BigFraction>,
        result: MutableList<BigFraction>,
        meter: ExactBasisMeter,
    ) {
        for (row in layout.logicalSlots.indices) {
            meter.charge()
            val slot = layout.logicalSlots[row]
            if (slot >= 0) result[row] = rhs[slot]
        }
        meter.charge(layout.structuralSlots.size.toLong(), 64L + layout.structuralSlots.size * 8L)
        val target = layout.structuralSlots.map { slot ->
            var residual = rhs[slot]
            for ((row, value) in authority.matrix[authority.headings[slot]]) {
                meter.charge()
                val logical = layout.logicalSlots[row]
                if (logical >= 0 && !rhs[logical].isZero) {
                    residual = meter.subtractProduct(residual, value, rhs[logical])
                }
            }
            residual
        }
        val core = solveCore(target, true, meter)
        for (i in layout.retainedRows.indices) {
            meter.charge()
            result[layout.retainedRows[i]] = core[i]
        }
    }

    private fun solveCore(rhs: List<BigFraction>, transpose: Boolean, meter: ExactBasisMeter): List<BigFraction> {
        if (factors == null) return emptyList()
        val allowance = meter.factorLimits()
        meter.solves++
        val solved = factors.solve(rhs, transpose, allowance, meter.token)
        meter.record(solved.stats)
        return when (solved) {
            is RationalBasisSolve.Solved -> solved.values
            is RationalBasisSolve.Declined -> meter.stopFactor(solved.reason)
        }
    }

    @InternalKlauseApi
    companion object {
        fun build(
            authority: ExactBasisAuthority,
            primalOnly: Boolean,
            propose: () -> RationalBasisOrder?,
        ): LogicalBasisCore {
            val meter = authority.meter
            meter.phase = ExactBasisPhase.ASSEMBLY
            val layout = LogicalBasisLayout.prepare(
                authority.model.n, authority.model.m, authority.headings, { authority.matrix[it] }, meter::charge,
            ) { reason ->
                meter.stop(when (reason) {
                    LogicalBasisLayoutDecline.INVALID_BASIS -> ExactBasisDecline.INVALID_BASIS
                    LogicalBasisLayoutDecline.SINGULAR -> ExactBasisDecline.SINGULAR
                })
            }
            val size = layout.retainedRows.size
            if (primalOnly && size == 0) return LogicalBasisCore(layout, null)
            meter.charge(authority.model.m.toLong() + size, 128L + authority.model.m * 4L + size * 72L)
            val localRows = IntArray(authority.model.m) { -1 }
            for (id in layout.retainedRows.indices) localRows[layout.retainedRows[id]] = id
            var entries = 0L
            val columns = layout.structuralSlots.map { slot ->
                val core = ArrayList<Pair<Int, BigFraction>>()
                for ((row, value) in authority.matrix[authority.headings[slot]]) {
                    meter.charge()
                    val local = localRows[row]
                    if (local >= 0 && !value.isZero) {
                        meter.charge(0L, 48L)
                        core += local to value
                        entries++
                    }
                }
                core
            }
            // Logical pivots in a dense rational LU can change the elimination order and its scalar growth.
            val fullDense = !primalOnly && size in 1 until authority.model.m &&
                denseRationalBasis(size, entries) && authority.model.m.toLong() * authority.model.m <= Int.MAX_VALUE
            val full = if (fullDense) fullBasisMatrix(authority, meter) else null
            meter.phase = ExactBasisPhase.FACTOR
            val order = propose()?.let { if (fullDense) it else projectOrder(it, layout, localRows, meter) }
            val allowance = meter.factorLimits()
            meter.factoryCalls++
            val build = if (full == null) factorRationalColumns(columns, order, allowance, meter.token)
            else RationalBasisFactors.factor(full, order, allowance, meter.token)
            meter.record(build.stats)
            return when (build) {
                is RationalBasisBuild.Ready -> LogicalBasisCore(layout.takeUnless { fullDense }, build.factors)
                is RationalBasisBuild.Singular -> {
                    if (!primalOnly) {
                        meter.singularRank = if (fullDense) build.rank else build.rank + authority.model.m - size
                    }
                    meter.stop(ExactBasisDecline.SINGULAR)
                }
                is RationalBasisBuild.Declined -> meter.stopFactor(build.reason)
            }
        }

        private fun fullBasisMatrix(authority: ExactBasisAuthority, meter: ExactBasisMeter): List<List<BigFraction>> {
            val size = authority.model.m
            val cells = size.toLong() * size
            meter.charge(cells, cells * 8L + size * 64L)
            val matrix = List(size) { MutableList(size) { BigFraction.ZERO } }
            for (slot in authority.headings.indices) {
                for ((row, value) in authority.matrix[authority.headings[slot]]) {
                    meter.charge()
                    matrix[row][slot] = value
                }
            }
            return matrix
        }

        private fun projectOrder(
            order: RationalBasisOrder,
            layout: LogicalBasisLayout,
            localRows: IntArray,
            meter: ExactBasisMeter,
        ): RationalBasisOrder {
            val size = layout.structuralSlots.size
            if (size == localRows.size) return order
            meter.phase = ExactBasisPhase.ORDER_VALIDATION
            meter.charge(localRows.size.toLong() * 3L + size, 128L + localRows.size * 4L + size * 8L)
            val localSlots = IntArray(localRows.size) { -1 }
            for (i in layout.structuralSlots.indices) localSlots[layout.structuralSlots[i]] = i
            val rows = IntArray(size)
            val columns = IntArray(size)
            var rowCount = 0
            var columnCount = 0
            for (i in order.rows.indices) {
                val row = localRows[order.rows[i]]
                if (row >= 0) rows[rowCount++] = row
                val column = localSlots[order.columns[i]]
                if (column >= 0) columns[columnCount++] = column
            }
            meter.phase = ExactBasisPhase.FACTOR
            return RationalBasisOrder(rows, columns)
        }
    }
}
