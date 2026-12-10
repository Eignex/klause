package com.eignex.klause.lp.cut

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.FloatNodeView
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.extended
import com.eignex.klause.lp.engine.newLpSolver
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter

// Original source coordinates and declarations are the only premises at the global root.
@Suppress("ReturnCount")
internal fun numericalMpsRootBound(
    source: NumericalMpsCutSource,
    cuts: Boolean,
    factory: LpEngineFactory,
    cancellation: ExecutionControl,
): Double? {
    var work = 0L
    val meter = WorkMeter { amount ->
        work += amount
        cancellation.charge(amount)
    }
    val stop = (cancellation or ExecutionControl({ work >= ROOT_WORK })).withAccounting(ExecutionControl(accounting = meter))
    fun remaining() = (ROOT_WORK - work).coerceAtLeast(0L)
    fun project(state: LpExactState): LpModel? =
        state.ownerWorkingModel(LpProjectionMeter(remaining(), ROOT_ALLOCATION, stop))
    fun solve(model: LpModel, warm: Basis? = null, work: Long = remaining()): FloatLpResult? {
        if (work <= 0L || stop()) return null
        return newLpSolver(model, stop, workLimit = work, factory = factory).use { it.solve(warm) }
    }
    fun bound(model: LpModel, result: FloatLpResult): FloatDeductionCertificate? {
        val charge = model.numVars.toLong() + model.m + (model.doubleView?.colVal?.size ?: model.csc.rowIdx.size)
        if (charge > remaining() || stop()) return null
        stop.charge(charge)
        return FloatDeductionCertificate.of(model, result.duals,
            node = FloatNodeView(model, null, requireBoundedRounding = true))
    }
    val separator = NumericalMpsCuts(source)
    val root = separator.sourceNode(null, stop) ?: return null
    val uncut = LpExactState(root.model)
    val uncutModel = project(uncut) ?: return null
    val point = solve(uncutModel, work = remaining() * 2L / 3L) ?: return null
    val ordinary = bound(uncutModel, point)?.lowerBound ?: return null
    if (!cuts || !point.optimal || stop()) return ordinary

    val endScan = work + minOf(remaining() / 4L, ROOT_SCAN_WORK)
    val scan = stop or ExecutionControl({ work >= endScan })
    val chosen = separator.selectInSourceCoordinates(point.primal, root.lower, root.upper, scan) { _, _ -> }
    if (chosen.isEmpty() || stop()) return ordinary
    val rows = chosen.mapIndexed { i, cut -> cut.scopedRow(uncut.rows.lastId + i + 1L, global = true) }
    stop.charge(chosen.sumOf { it.columns.size.toLong() })
    val selected = LpExactState(uncut.baseModel.appendScopedRows(emptyList(), rows))
    val selectedModel = project(selected) ?: return ordinary
    val result = solve(selectedModel, point.basis.extended(uncut.model, selected.model)) ?: return ordinary
    val proof = bound(selectedModel, result) ?: return ordinary
    val usesSelected = chosen.indices.any { proof.multiplier(uncutModel.m + it) < 0.0 }
    return if (usesSelected) maxOf(ordinary, proof.lowerBound) else ordinary
}

private const val ROOT_WORK = 3_000_000L
private const val ROOT_SCAN_WORK = 200_000L
private const val ROOT_ALLOCATION = 16L * 1024 * 1024
