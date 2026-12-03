package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cancelledWhen
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

internal class LpColdPointProjection(
    val model: ExactLpModel,
    private val source: ExactLpModel,
    private val keptRows: IntArray,
) {
    fun lift(basis: Basis, meter: LpProjectionMeter): Basis? = try {
        meter.reserve(6L * source.numVars + 2L * source.m, 16L * source.numVars + 8L * source.m, matrix = false)
        if (!basis.validFor(model)) null else {
            fun sourceColumn(column: Int) = if (column < model.n) column else model.n + keptRows[column - model.n]
            // The omitted unit columns restore an identity block under the compact basis.
            val headings = IntArray(source.m) { source.n + it }
            val seats = Array(source.numVars) { VarStatus.BASIC }
            for (row in keptRows.indices) {
                meter.poll()
                headings[keptRows[row]] = sourceColumn(basis.basicVars[row])
            }
            for (column in basis.status.indices) {
                meter.poll()
                seats[sourceColumn(column)] = basis.status[column]
            }
            Basis(headings, seats, captureEligible = false).takeIf { it.validFor(source) }
        }
    } catch (_: LpProjectionStop) {
        null
    }
}

internal fun ExactLpModel.projectFreeLogicalRows(meter: LpProjectionMeter): LpColdPointProjection? = try {
    meter.reserve(m.toLong(), m * 12L, matrix = false)
    val projectedRow = IntArray(m) { -1 }
    val keptRows = IntArray(m)
    var keptCount = 0
    for (row in 0 until m) {
        meter.poll()
        val logical = column(n + row)
        val free = logical.bounds.lower == null && logical.bounds.upper == null
        // A free continuous unit absorbs its equation when its value is unrestricted and unpriced.
        if (free && !logical.integral && !this.row(row).strict && objective.cost(n + row).value.isZero) continue
        projectedRow[row] = keptCount
        keptRows[keptCount++] = row
    }
    if (keptCount == m) null else {
        meter.reserve(saturatedAdd(n.toLong() + m, keySize),
            saturatedAdd(n * 48L + m * 32L, saturatedMul(keySize, 40L)), matrix = true)
        val matrix = List(n) { column ->
            columnEntries(column).mapNotNull { entry ->
                meter.poll()
                val mapped = projectedRow[entry.row]
                if (mapped < 0) null else if (mapped == entry.row) entry else entry.copy(row = mapped)
            }
        }
        val kept = keptRows.copyOf(keptCount)
        val compact = ExactLpModel(
            matrix,
            kept.map(::rhs),
            List(n, ::column) + kept.map { column(n + it) },
            kept.map(::row),
            objective.withCosts(List(n, objective::cost) + kept.map { objective.cost(n + it) }),
        )
        meter.poll()
        LpColdPointProjection(compact, this, kept)
    }
} catch (_: LpProjectionStop) {
    null
}

internal class LpColdPointWork(parent: ExecutionControl, private val workLimit: Long, allocationLimit: Long) {
    var work = 0L
        private set
    private var allocation = allocationLimit
    private val remaining get() = (workLimit - work).coerceAtLeast(0L)
    val grant get() = LpCertificationGrant(remaining, allocation)
    val stop = cancelledWhen(parent::deadline) { remaining == 0L || allocation == 0L || parent() }

    fun record(work: Long, allocation: Long = 0L) {
        this.work = saturatedAdd(this.work, work)
        this.allocation -= minOf(allocation, this.allocation)
    }

    inline fun <T> project(block: (LpProjectionMeter) -> T): T {
        val meter = LpProjectionMeter(grant.work, grant.allocation, stop)
        return try {
            block(meter)
        } finally {
            record(meter.work, meter.allocation)
        }
    }
}
