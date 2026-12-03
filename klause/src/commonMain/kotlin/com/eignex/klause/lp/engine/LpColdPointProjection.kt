package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal fun ExactLpModel.projectFreeLogicalRows(meter: LpProjectionMeter): ExactLpModel? = try {
    meter.reserve(m.toLong(), m * 8L, matrix = false)
    val projectedRow = IntArray(m) { -1 }
    val keptRows = IntArray(m)
    var keptCount = 0
    for (row in 0 until m) {
        meter.poll()
        val logical = column(n + row)
        val free = logical.bounds.lower == null && logical.bounds.upper == null
        if (free && !logical.integral && !this.row(row).strict && objective.cost(n + row).value.isZero) continue
        projectedRow[row] = keptCount
        keptRows[keptCount++] = row
    }
    if (keptCount == m) null else {
        meter.reserve(n.toLong() + m + keySize, n * 48L + m * 32L + keySize * 40L, matrix = true)
        val matrix = List(n) { column ->
            this.columnEntries(column).mapNotNull { entry ->
                meter.poll()
                val mapped = projectedRow[entry.row]
                if (mapped < 0) null else if (mapped == entry.row) entry else entry.copy(row = mapped)
            }
        }
        val kept = keptRows.asList().subList(0, keptCount)
        ExactLpModel(
            matrix,
            kept.map(::rhs),
            List(n, ::column) + kept.map { column(n + it) },
            kept.map(::row),
            objective.withCosts(List(n, objective::cost) + kept.map { objective.cost(n + it) }),
        ).also { meter.poll() }
    }
} catch (_: LpProjectionStop) {
    null
}

internal fun observeColdPointProjection(
    source: ExactLpModel,
    ordinaryWork: Long,
    acceptsPoint: (List<BigFraction>) -> Boolean,
    stop: ExecutionControl,
    observe: (String, Long) -> Unit,
) {
    if (ordinaryWork <= 0L || stop()) return
    val constructionStarted = TimeSource.Monotonic.markNow()
    val meter = LpProjectionMeter(ordinaryWork, LpRefinementLimits().maxAllocation, stop)
    val compact = source.projectFreeLogicalRows(meter)
    observe("PROJECTION_NS", constructionStarted.elapsedNow().inWholeNanoseconds)
    observe("ORIGINAL_ROWS", source.m.toLong())
    if (compact == null) {
        observe("PROJECTION_${meter.decline?.name ?: "UNCHANGED"}", 1L)
        return
    }
    observe("PROJECTED_ROWS", compact.m.toLong())
    val solveStarted = TimeSource.Monotonic.markNow()
    LpScopedSolver(LpExactState(compact), stop, workLimit = ordinaryWork).use { solver ->
        val result = solver.solve(token = stop, sparsePointRecovery = true, claim = LpClaim.FEASIBLE_COMPLETION)
        observe("SOLVE_NS", solveStarted.elapsedNow().inWholeNanoseconds)
        observe("SOLVE_WORK", solver.lastMetrics.workOps)
        observe("SOLVE_PIVOTS", solver.lastMetrics.pivots.toLong())
        observe("TERMINATION_${solver.lastFloatTermination?.name ?: "NONE"}", 1L)
        val witness = result?.witness
        if (witness == null || !acceptsPoint(witness.primal) || stop()) {
            observe("NO_POSITIVE_POINT", 1L)
            return
        }
        val fullStarted = TimeSource.Monotonic.markNow()
        val checker = RefinementMeter(LpRefinementLimits(), LpRefinementCache(), stop)
        val checked = try {
            LpExactState(source).ownerWorkingModel(meter)?.let { checkedLpWitness(it, witness.primal, checker) }
        } catch (_: RefinementStop) {
            null
        }
        observe("FULL_CHECK_NS", fullStarted.elapsedNow().inWholeNanoseconds)
        val disposition = if (checked != null && !stop() && checked.objective == witness.objective)
            "FULL_POINT" else "FULL_CHECK_DECLINED"
        observe(disposition, 1L)
    }
}
