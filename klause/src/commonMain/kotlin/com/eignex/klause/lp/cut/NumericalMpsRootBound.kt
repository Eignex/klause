package com.eignex.klause.lp.cut

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.FloatNodeView
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.extended
import com.eignex.klause.lp.engine.newLpSolver
import com.eignex.klause.solver.result.LpPhaseStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.math.abs

// Original source coordinates and declarations are the only premises at the global root.
@Suppress("ReturnCount", "LongMethod")
internal fun numericalMpsRootBound(
    source: NumericalMpsCutSource,
    cuts: Boolean,
    factory: LpEngineFactory,
    cancellation: ExecutionControl,
    onWork: (LpPhaseStats) -> Unit = {},
): Double? {
    var work = 0L
    val phases = LinkedHashMap<String, Long>()
    fun observe(stage: String) {
        phases[stage] = (phases[stage] ?: 0L) + 1L
    }
    val meter = WorkMeter { amount ->
        work += amount
        cancellation.charge(amount)
    }
    val stop = (cancellation or ExecutionControl({ work >= ROOT_WORK })).withAccounting(ExecutionControl(accounting = meter))
    fun remaining() = (ROOT_WORK - work).coerceAtLeast(0L)
    fun project(state: LpExactState): LpModel? =
        state.ownerWorkingModel(LpProjectionMeter(remaining(), ROOT_ALLOCATION, stop)).also {
            if (it == null) observe("PROJECTION_DECLINED")
        }
    fun solve(model: LpModel, stage: String, warm: Basis? = null, work: Long = remaining()): FloatLpResult? {
        if (work <= 0L || stop()) return null
        return newLpSolver(model, stop, workLimit = work, factory = factory).use { solver ->
            solver.solve(warm).also { result ->
                observe("${stage}_${solver.lastTermination?.name ?: if (result == null) "NO_POINT" else "RETURNED"}")
            }
        }
    }
    fun certify(model: LpModel, y: DoubleArray, openSide: ((Int, Boolean) -> Unit)? = null): FloatDeductionCertificate? {
        val charge = model.numVars.toLong() + model.m + (model.doubleView?.colVal?.size ?: model.csc.rowIdx.size)
        if (charge > remaining() || stop()) return null
        stop.charge(charge)
        return FloatDeductionCertificate.of(model, y, node = FloatNodeView(model, null, openSide, true))
    }
    fun price(state: LpExactState, model: LpModel, point: FloatLpResult, stage: String): FloatDeductionCertificate? {
        var openSide = false
        val proof = certify(model, point.duals) { _, _ -> openSide = true }
        if (proof != null) {
            observe("${stage}_CHECKED")
            return proof
        }
        observe(if (openSide) "${stage}_OPEN_SIDE" else "${stage}_BOUND_DECLINED")
        if (!openSide || stop()) return null
        val perturbed = state.baseModel.openPriceGuide() ?: return null
        val guide = LpExactState(perturbed, rows = state.rows, objectiveRevision = 1L, previous = state)
        guide.inheritProjection(state)
        val projected = project(guide) ?: return null
        val result = solve(projected, "${stage}_PRICE_GUIDE", point.basis, remaining() / 2L) ?: return null
        return certify(model, result.duals)?.also { observe("${stage}_GUIDED_CHECKED") }
    }
    return try {
        val separator = NumericalMpsCuts(source)
        val root = separator.sourceNode(null, stop) ?: return null
        val uncut = LpExactState(root.model)
        val uncutModel = project(uncut) ?: return null
        val box = certify(uncutModel, DoubleArray(uncutModel.m))?.lowerBound?.also { observe("BOX_CHECKED") }
        val point = solve(uncutModel, "UNCUT_SOLVE", work = remaining() / 2L) ?: return box
        val priced = price(uncut, uncutModel, point, "UNCUT")?.lowerBound
        val ordinary = if (box == null) priced else maxOf(box, priced ?: box)
        if (!cuts || !point.optimal || stop()) return ordinary
        val endScan = work + minOf(remaining() / 4L, ROOT_SCAN_WORK)
        val scan = stop or ExecutionControl({ work >= endScan })
        val chosen = separator.selectInSourceCoordinates(point.primal, root.lower, root.upper, scan) { _, _ -> }
        if (chosen.isEmpty() || stop()) return ordinary
        val rows = chosen.mapIndexed { i, cut -> cut.scopedRow(uncut.rows.lastId + i + 1L, global = true) }
        stop.charge(chosen.sumOf { it.columns.size.toLong() })
        val selected = LpExactState(uncut.baseModel.appendScopedRows(emptyList(), rows))
        val selectedModel = project(selected) ?: return ordinary
        observe("INSTALLED")
        val result = solve(selectedModel, "SELECTED_SOLVE", point.basis.extended(uncut.model, selected.model),
            remaining() * 2L / 3L) ?: return ordinary
        val proof = price(selected, selectedModel, result, "SELECTED") ?: return ordinary
        val usesSelected = chosen.indices.any { proof.multiplier(uncutModel.m + it) < 0.0 }
        if (usesSelected) observe("SELECTED_CITED")
        if (usesSelected && (ordinary == null || proof.lowerBound > ordinary)) proof.lowerBound else ordinary
    } finally {
        onWork(LpPhaseStats(calls = 1L, work = work, outcomes = phases))
    }
}

// Perturb one-sided objective prices toward their missing endpoints, and certify the original
// objective with the returned multipliers. This can price an open side without inventing an endpoint.
private fun ExactLpModel.openPriceGuide(): ExactLpModel? {
    var changed = false
    val costs = List(numVars) { j ->
        val old = objective.cost(j)
        if (j >= n) return@List old
        val bounds = column(j).bounds
        val direction = when {
            bounds.lower == null && bounds.upper != null -> 1.0
            bounds.upper == null && bounds.lower != null -> -1.0
            else -> return@List old
        }
        val cost = old.approximation
        val candidate = cost + direction * OPEN_PRICE_MARGIN * maxOf(1.0, abs(cost))
        if (!candidate.isFinite() || candidate == cost) return@List old
        changed = true
        ExactLpNumber.ofIeee(candidate)
    }
    return if (changed) withObjective(objective.withCosts(costs)) else null
}

private const val ROOT_WORK = 12_000_000L
private const val ROOT_SCAN_WORK = 200_000L
private const val ROOT_ALLOCATION = 16L * 1024 * 1024
private const val OPEN_PRICE_MARGIN = 2e-6
