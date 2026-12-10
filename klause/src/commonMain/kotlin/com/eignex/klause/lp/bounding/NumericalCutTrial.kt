package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.cut.NumericalMpsCutSource
import com.eignex.klause.lp.cut.NumericalMpsCuts
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FLOAT_EVIDENCE_TOLERANCE
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.FloatNodeView
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.appendScopedRow
import com.eignex.klause.lp.engine.extended
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.floorDouble
import com.eignex.klause.solver.result.LpPhaseStats
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

internal class NumericalCutTrial(source: NumericalMpsCutSource) {
    private class OpenReceipt(val shortfall: Double, val family: CutFamily, val fields: String)

    private val separator = NumericalMpsCuts(source)
    private var consultations = 0
    private var recorded = 0
    private var closestOpen: OpenReceipt? = null

    fun recordClosestOpen(engine: LpEngine) {
        val receipt = closestOpen ?: return
        engine.sink.lp.cutLifecycle.event(receipt.family, "FLOAT_OPEN_RECEIPT", receipt.fields)
        closestOpen = null
    }

    @Suppress("ReturnCount", "LongMethod", "LongParameterList")
    fun prune(
        engine: LpEngine,
        session: PropagationSession,
        base: LpRelaxation,
        baseline: FloatLpResult,
        ordinaryBound: BigFraction?,
        cutoff: BigFraction,
        searchCutoff: Double,
        cancellation: ExecutionControl,
    ): Boolean = with(engine) {
        if (consultations >= MAX_CONSULTATIONS || !baseline.optimal || session.decisionLevel == 0 ||
            lpWorkAllowanceSpent() || cancellation()
        ) return false
        val state = base.model.exactState ?: return false
        val grant = minOf(nodeQueryWorkBudget() ?: Long.MAX_VALUE, nodeWorkBudget().takeIf { it > 0L }
            ?: Long.MAX_VALUE, MAX_WORK)
        if (grant <= 0L) return false
        val value = baseline.objective + base.objectiveConstant.toDouble()
        val primalCeiling = (value + FLOAT_EVIDENCE_TOLERANCE * maxOf(1.0, abs(value))).nextUp()
        if (ordinaryBound == null && !(primalCeiling < cutoff.toDouble().nextDown())) return false
        consultations++
        val stats = sink.lp.cutLifecycle
        var family = CutFamily.SOURCE_AGGREGATION
        fun event(stage: String, outcome: String) = stats.event(family, stage, outcome)
        event("FLOAT_RECEIVER", "OPEN_NODE")
        if (ordinaryBound == null) event("FLOAT_RECEIVER", "ORDINARY_BOUND_UNAVAILABLE")
        var scanWork = 0L
        val meter = WorkMeter { work ->
            scanWork += work
            cancellation.charge(work)
        }
        val stop = ExecutionControl({ cancellation() || scanWork >= minOf(grant / 4, MAX_SCAN_WORK) }, meter)
        var representativeUpper: DoubleArray? = null
        val cut = try {
            stats.measure(family, "CONSTRUCTION") {
                separator.select(base, baseline.primal, stop) { outcome, count ->
                    if (count > 0L) stats.event(family, "FLOAT_RECEIVER", outcome, count)
                }
                    ?.also {
                        val selectionWork = scanWork
                        val geometryStop = ExecutionControl({ cancellation() ||
                            scanWork - selectionWork >= minOf(grant / 12, MAX_GEOMETRY_WORK) }, meter)
                        representativeUpper = separator.representativeUpper(base, state.model, geometryStop)
                    }
            }
        } finally {
            noteNodeOverhead(scanWork)
            stats.observe(family, "FLOAT_SCAN", LpPhaseStats(calls = 1L, work = scanWork))
        }
        if (cut == null) {
            if (stop()) event("FLOAT_RECEIVER", "SCAN_LIMIT")
            return false
        }
        if (cancellation() || lpWorkAllowanceSpent()) return false
        if (cut.sources.size == 1) family = CutFamily.SOURCE_MIXED_ROUNDING
        var proofWork = base.model.extent()
        val ordinary = if (representativeUpper != null) {
            fun unavailable(column: Int, lower: Boolean) {
                event("FLOAT_ORDINARY_OPEN_SIDE", "C${column}_${if (lower) "LOWER" else "UPPER"}")
            }
            val caps = requireNotNull(representativeUpper)
            stats.observe(family, "FLOAT_REPRESENTATIVE", LpPhaseStats(calls = 1L,
                outcomes = mapOf("FINITE_SIDES" to caps.count(Double::isFinite).toLong())))
            proofWork += base.model.extent()
            val recovered = FloatDeductionCertificate.of(base.model, baseline.duals, node =
                FloatNodeView(base.model, caps, ::unavailable))?.lowerBound?.let { fullBound(base, it) }
            if (recovered != null && ordinaryBound == null) event("FLOAT_RECEIVER", "ORDINARY_BOX_RECOVERED")
            if (ordinaryBound != null && (recovered == null || ordinaryBound >= recovered)) ordinaryBound else recovered
        } else ordinaryBound
        if (ordinary != null && ordinary >= cutoff) {
            noteNodeOverhead(proofWork - base.model.extent())
            event("FLOAT_RECEIVER", "ORDINARY_BOX_ALREADY_PRUNES")
            return false
        }
        noteNodeOverhead(proofWork)
        if (proofWork >= grant - scanWork || cancellation() || lpWorkAllowanceSpent()) return false
        event("SELECTION", "SELECTED")
        val projection = LpProjectionMeter(grant - scanWork - proofWork, ALLOCATION, cancellation)
        val projected = stats.measure(family, "ASSEMBLY") {
            sibling(state, cut, projection)
        }
        noteNodeOverhead(projection.work)
        stats.observe(family, "FLOAT_PROJECTION", LpPhaseStats(calls = 1L, work = projection.work,
            outcomes = mapOf("MODELED_BYTES" to projection.allocation)))
        if (projected == null || cancellation() || lpWorkAllowanceSpent()) {
            event("FLOAT_RECEIVER", "PROJECTION_DECLINED")
            projection.decline?.let { event("FLOAT_PROJECTION", it.name) }
            return false
        }
        val budget = grant - scanWork - proofWork - projection.work
        if (budget <= 0L) return false
        val oldFamilies = stats.families
        stats.families = oldFamilies + family
        val row = state.model.m
        val installed = requireNotNull(projected.exactState)
        check(installed.rows.size == row + 1 && installed.rows.row(row).active)
        val rowId = installed.rows.row(row).id
        event("OWNER_EDIT", "INSTALLED")
        val result = try {
            dualSimplex(projected, cancellation, workLimit = budget).use { solver ->
                try {
                    solver.solve(baseline.basis.extended(state.model, installed.model))?.also {
                        observeCutFill(it.luMaxFill, projected.m)
                    }
                } finally {
                    sink.lp.observeSolve()
                    observeSolveCost(sink, solver)
                }
            }
        } finally {
            event("RETIREMENT", "QUERY_COMPLETE")
            stats.families = oldFamilies
        }
        if (result == null || cancellation()) {
            event("FLOAT_RECEIVER", "NO_POINT")
            return false
        }
        val view = FloatNodeView(projected, representativeUpper) { column, lower ->
            event("FLOAT_SELECTED_OPEN_SIDE", "C${column}_${if (lower) "LOWER" else "UPPER"}")
        }
        val certificate = FloatDeductionCertificate.of(projected, result.duals,
            sink.lp.certificationObserver(LpRoute.NODE), view) ?: run {
            event("FLOAT_RECEIVER", "BOUND_DECLINED")
            return false
        }
        val full = fullBound(base, certificate.lowerBound)
        if (cancellation() || (ordinary != null && full <= ordinary)) {
            event("FLOAT_RECEIVER", "BOUND_NOT_STRONGER")
            return false
        }
        val multiplier = certificate.multiplier(row)
        if (!(multiplier < 0.0)) {
            event("FLOAT_RECEIVER", "CUT_UNSUPPORTED")
            return false
        }
        fun receipt(): String {
            val incumbent = fixingCutoff.takeIf { it.isFinite() } ?: searchCutoff
            noteNodeOverhead(problem.numIntVars.toLong() + cut.columns.size + cut.sources.size + projected.extent())
            val gap = certificate.pricingGap(view, result.primal)
            val scope = (0 until problem.numIntVars).joinToString("_") { index ->
                val domain = session.intDomain(index)
                "${domain.min}-${domain.max}"
            }
            val ids = cut.sources.joinToString("-")
            val weights = cut.weights.joinToString("-") { it.toBits().toString(16) }
            val terms = cut.columns.indices.joinToString("_") { index ->
                "${cut.columns[index]}-${cut.coefficients[index].toBits().toString(16)}"
            }
            val oldBound = ordinary?.toDouble()?.toBits()?.toString(16) ?: "NA"
            val pricing = listOf(result.objective, gap.pointObjective, gap.reduced, gap.point,
                gap.endpoint, gap.loss, gap.total).joinToString("_") { it.toBits().toString(16) }
            return "D${session.decisionLevel}_I${incumbent.toBits().toString(16)}" +
                "_T${cutoff.toDouble().toBits().toString(16)}_B${oldBound}_U${primalCeiling.toBits().toString(16)}" +
                "_N${full.toDouble().toBits().toString(16)}_R${row}-${rowId}" +
                "_M${multiplier.toBits().toString(16)}_S${ids}_W${weights}" +
                "_H${cut.rhs.toBits().toString(16)}_G${if (result.optimal) 1 else 0}-${gap.column}_X${pricing}" +
                "_C${terms}_P$scope"
        }
        if (full < cutoff) {
            val shortfall = (cutoff - full).toDouble() / maxOf(1.0, abs(cutoff.toDouble()))
            if (shortfall < (closestOpen?.shortfall ?: Double.POSITIVE_INFINITY)) {
                closestOpen = OpenReceipt(shortfall, family, receipt())
            }
            event("FLOAT_RECEIVER", "STRONGER_NODE_OPEN")
            return false
        }
        if (recorded < MAX_RECEIPTS) {
            recorded++
            event("FLOAT_RECEIPT", receipt())
        }
        recordPruneBound(full.floorDouble())
        sink.lp.observePrune()
        event("CHECKED_USE", "BOUND_PRUNE")
        LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
        true
    }

    private fun sibling(
        before: LpExactState,
        cut: NumericalMpsCuts.Selected,
        meter: LpProjectionMeter,
    ): LpModel? {
        if (before.rows.lastId == Long.MAX_VALUE) return null
        var rhs = cut.rhs
        val terms = cut.columns.indices.sortedBy { cut.columns[it] }.map { index ->
            val col = cut.columns[index]
            val coefficient = cut.coefficients[index]
            val origin = before.model.column(col).origin.value
            if (!origin.isZero) {
                val projected = origin.toDouble()
                val endpoint = if (coefficient < 0.0) projected.nextUp() else projected.nextDown()
                rhs = (rhs - (coefficient * endpoint).nextDown()).nextUp()
            }
            col to number(coefficient)
        }
        if (!rhs.isFinite()) return null
        val zero = ExactLpSide(ExactLpNumber.of(0L))
        val row = LpScopedRow(before.rows.lastId + 1L, terms, number(rhs),
            ExactLpColumn(ExactLpBounds(lower = zero), integral = false), ExactLpRow(global = false))
        return LpExactState(before.baseModel.appendScopedRow(row), assertions = before.assertionView,
            scopes = before.scopes, rows = before.rows.append(row.id, before.depth)).ownerWorkingModel(meter)
    }

    private fun number(value: Double): ExactLpNumber = ExactLpNumber.of(checkNotNull(BigFraction.ofDouble(value)))

    private fun fullBound(base: LpRelaxation, value: Double): BigFraction =
        checkNotNull(BigFraction.ofDouble(value)) + BigFraction.ofLong(base.objectiveConstant)

    companion object {
        private const val MAX_CONSULTATIONS = 64
        private const val MAX_RECEIPTS = 4
        private const val MAX_WORK = 500_000L
        private const val MAX_SCAN_WORK = 60_000L
        private const val MAX_GEOMETRY_WORK = 20_000L
        private const val ALLOCATION = 8L * 1024 * 1024
    }
}
