package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.cut.NumericalMpsCutSource
import com.eignex.klause.lp.cut.NumericalMpsCuts
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.DEFAULT_REFACTOR_UPDATE_LIMIT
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
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.PersistentLpSolver
import com.eignex.klause.lp.engine.extended
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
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
    private var recordedProjectionDeclines = 0
    private var uncutBasis: Basis? = null
    private var uncutOptimal = false
    private var uncutOwner: PersistentLpSolver? = null
    private var closestOpen: OpenReceipt? = null

    fun recordClosestOpen(engine: LpEngine) {
        val receipt = closestOpen ?: return
        engine.sink.lp.cutLifecycle.event(receipt.family, "FLOAT_OPEN_RECEIPT", receipt.fields)
        closestOpen = null
    }

    fun releaseOwner(): PersistentLpSolver? = uncutOwner.also { uncutOwner = null }

    @Suppress("ReturnCount", "LongMethod", "LongParameterList")
    fun prune(
        engine: LpEngine,
        session: PropagationSession,
        base: LpRelaxation,
        baseline: FloatLpResult?,
        ordinaryBound: BigFraction?,
        cutoff: BigFraction,
        searchCutoff: Double,
        cancellation: ExecutionControl,
    ): Boolean = with(engine) {
        if (consultations >= MAX_CONSULTATIONS || session.decisionLevel == 0 ||
            lpWorkAllowanceSpent() || cancellation()
        ) return false
        val grant = minOf(nodeQueryWorkBudget() ?: Long.MAX_VALUE, nodeWorkBudget().takeIf { it > 0L }
            ?: Long.MAX_VALUE, MAX_WORK)
        val threshold = cutoff.toDouble().nextDown()
        if (grant <= 0L) return false
        if (ordinaryBound == null && baseline?.optimal == true &&
            upperObjective(baseline.objective + base.objectiveConstant.toDouble()) >= threshold
        ) return false
        consultations++
        val stats = sink.lp.cutLifecycle
        var family = FAMILY
        fun event(stage: String, outcome: String, count: Long = 1L) = stats.event(family, stage, outcome, count)
        val incumbent = fixingCutoff.takeIf { it.isFinite() } ?: searchCutoff
        event("FLOAT_RECEIVER", "OPEN_NODE")
        if (ordinaryBound == null) event("FLOAT_RECEIVER", "ORDINARY_BOUND_UNAVAILABLE")
        if (baseline == null) event("FLOAT_RECEIVER", "ORDINARY_NO_POINT")
        if (baseline?.optimal == false) event("FLOAT_RECEIVER", "ORDINARY_TRUNCATED")
        var overhead = 0L
        var solveWork = 0L
        fun available(): Long = (grant - overhead - solveWork).coerceAtLeast(0L)
        fun charge(work: Long) {
            overhead += work
            noteNodeOverhead(work)
        }
        fun scope(): String {
            charge(problem.numIntVars.toLong())
            return (0 until problem.numIntVars).joinToString("_") { i ->
                val domain = session.intDomain(i)
                "${domain.min}-${domain.max}"
            }
        }
        fun projectionDeclined(stage: String, cuts: List<NumericalMpsCuts.Selected> = emptyList()) {
            event("FLOAT_RECEIVER", stage)
            if (recordedProjectionDeclines >= MAX_RECEIPTS) return
            recordedProjectionDeclines++
            val premises = cuts.joinToString("_") { it.sources.joinToString("-") }
            event("FLOAT_PROJECTION_FAILURE", "${stage}_D${session.decisionLevel}_I${bits(incumbent)}" +
                "_T${bits(cutoff.toDouble())}_S${premises}_P${scope()}")
        }
        fun scan(limit: Long): ExecutionControl {
            val end = overhead + minOf(available(), limit)
            return ExecutionControl({ cancellation() || overhead >= end }, WorkMeter { work ->
                charge(work)
                cancellation.charge(work)
            })
        }
        fun project(state: LpExactState, stage: String): LpModel? {
            val meter = LpProjectionMeter(available(), ALLOCATION, cancellation)
            val model = state.ownerWorkingModel(meter)
            charge(meter.work)
            stats.observe(FAMILY, stage, LpPhaseStats(calls = 1L, work = meter.work,
                outcomes = mapOf("MODELED_BYTES" to meter.allocation)))
            meter.decline?.let { event(stage, it.name) }
            return model
        }
        fun solveObserved(solver: LpSolver, model: LpModel, stage: String, solve: () -> FloatLpResult?): FloatLpResult? {
            try {
                return solve()?.also { observeCutFill(it.luMaxFill, model.m) }.also {
                    solver.lastTermination?.let { outcome -> event(stage, outcome.name) }
                }
            } finally {
                solveWork += solver.lastWorkOps
                sink.lp.observeSolve()
                observeSolveCost(sink, solver)
                stats.observe(family, stage, LpPhaseStats(work = solver.lastWorkOps))
            }
        }
        val source = separator.sourceNode(session, scan(MAX_SCAN_WORK)) ?: run {
            event("FLOAT_RECEIVER", "SOURCE_DECLINED")
            return false
        }
        val uncut = source.state
        val uncutModel = project(uncut, "FLOAT_UNCUT_PROJECTION") ?: run {
            projectionDeclined("UNCUT_PROJECTION_DECLINED")
            return false
        }
        if (cancellation() || lpWorkAllowanceSpent() || available() <= 0L) return false
        val previousOwner = uncutOwner?.takeIf { it.adopt(uncut, cancellation) }
        if (previousOwner == null) releaseOwner()?.close()
        val owner = previousOwner ?: solveContext.engineFactory.newPersistentSolver(uncutModel, cancellation,
            DEFAULT_REFACTOR_UPDATE_LIMIT, nodePivotBudget(), 0L, adaptiveWork, pricingOptions).also { uncutOwner = it }
        event("FLOAT_UNCUT_OWNER", if (previousOwner == null) "CREATED" else "RETAINED")
        val uncutWork = if (uncutOptimal) available() / 2L else available() * 2L / 3L
        if (uncutWork <= 0L || cancellation() || lpWorkAllowanceSpent()) return false
        val allowance = LpFloatAllowance(uncutWork, nodePivotBudget())
        val point = solveObserved(owner, uncutModel, "FLOAT_UNCUT_SOLVE") {
            if (previousOwner == null) owner.withFloatAllowance(allowance) { owner.solve(uncutBasis) }
            else owner.resolveBounds(allowance)
        } ?: run {
            event("FLOAT_RECEIVER", "UNCUT_NO_POINT")
            return false
        }
        if (point.exactState !== uncut) {
            event("FLOAT_RECEIVER", "UNCUT_STATE_MISMATCH")
            return false
        }
        uncutBasis = point.basis
        uncutOptimal = point.optimal
        val sourcePoint = if (point.optimal) upperObjective(point.objective) else {
            event("FLOAT_RECEIVER", "UNCUT_TRUNCATED")
            separator.checkedPointCeiling(source, point.primal, scan(minOf(available() / 8L, MAX_SCAN_WORK)))?.also {
                event("FLOAT_RECEIVER", "UNCUT_TRUNCATED_POINT_CHECKED")
            } ?: run {
                event("FLOAT_RECEIVER", "UNCUT_TRUNCATED_POINT_DECLINED")
                return false
            }
        }
        if (!(sourcePoint < threshold) || cancellation() || lpWorkAllowanceSpent()) {
            event("FLOAT_RECEIVER", "UNCUT_POINT_AT_CUTOFF")
            return false
        }
        charge(uncutModel.extent())
        fun openSide(stage: String): (Int, Boolean) -> Unit = { column, lower ->
            event(stage, "C${column}_${if (lower) "LOWER" else "UPPER"}")
        }
        val uncutView = FloatNodeView(uncutModel, null, openSide("FLOAT_UNCUT_OPEN_SIDE"), true)
        fun boxBound(): Double? {
            val work = uncutModel.extent()
            if (work > available() || cancellation()) return null
            charge(work)
            return FloatDeductionCertificate.of(uncutModel, DoubleArray(uncutModel.m), node = uncutView)?.lowerBound
        }
        val uncutBound = FloatDeductionCertificate.of(uncutModel, point.duals, node = uncutView)?.lowerBound
            ?: boxBound()?.also {
                event("FLOAT_RECEIVER", "UNCUT_BOX_BOUND")
            } ?: run {
                event("FLOAT_RECEIVER", "UNCUT_BOUND_DECLINED")
                return false
            }
        if (uncutBound >= threshold) {
            event("FLOAT_RECEIVER", "UNCUT_BOUND_AT_CUTOFF")
            return false
        }
        val start = overhead
        val cuts = separator.selectInSourceCoordinates(point.primal, source.lower, source.upper,
            scan(minOf(MAX_SCAN_WORK, available() / 3))) { outcome, count ->
            if (count > 0L) event("FLOAT_RECEIVER", outcome, count)
        }
        stats.observe(FAMILY, "FLOAT_SCAN", LpPhaseStats(calls = 1L, work = overhead - start))
        if (cuts.isEmpty() || cancellation() || lpWorkAllowanceSpent()) return false
        if (cuts.all { it.sources.size == 1 }) family = CutFamily.SOURCE_MIXED_ROUNDING
        val rows = cuts.mapIndexed { i, cut -> cut.scopedRow(uncut.rows.lastId + i + 1L) }
        charge(cuts.sumOf { it.columns.size.toLong() })
        val ids = uncut.rows.append(rows.map { it.id }, 0)
        val installed = LpExactState(uncut.baseModel.appendScopedRows(emptyList(), rows),
            assertions = uncut.assertionView, rows = ids)
        val projected = project(installed, "FLOAT_PROJECTION") ?: run {
            projectionDeclined("PROJECTION_DECLINED", cuts)
            return false
        }
        if (cancellation() || lpWorkAllowanceSpent() || available() <= 0L) return false
        val first = uncutModel.m
        event("OWNER_EDIT", "INSTALLED", cuts.size.toLong())
        cuts.count { it.usesMir }.takeIf { it > 0 }?.let { event("OWNER_EDIT", "MIR_INSTALLED", it.toLong()) }
        val oldFamilies = stats.families
        stats.families = oldFamilies + family
        val result = try {
            dualSimplex(projected, cancellation, workLimit = available()).use { solver ->
                solveObserved(solver, projected, "FLOAT_SELECTED_SOLVE") {
                    solver.solve(point.basis.extended(uncut.model, installed.model))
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
        if (result.exactState !== installed) {
            event("FLOAT_RECEIVER", "SELECTED_STATE_MISMATCH")
            return false
        }
        charge(projected.extent())
        val view = FloatNodeView(projected, null, openSide("FLOAT_SELECTED_OPEN_SIDE"), true)
        val certificate = FloatDeductionCertificate.of(projected, result.duals,
            sink.lp.certificationObserver(LpRoute.NODE), view) ?: run {
            event("FLOAT_RECEIVER", "BOUND_DECLINED")
            return false
        }
        val full = certificate.lowerBound
        if (cancellation() || full <= uncutBound || ordinaryBound?.let { it >= exact(full) } == true) {
            event("FLOAT_RECEIVER", "BOUND_NOT_STRONGER")
            return false
        }
        val cited = cuts.indices.filter { certificate.multiplier(first + it) < 0.0 }
        if (cited.isEmpty()) {
            event("FLOAT_RECEIVER", "CUT_UNSUPPORTED")
            return false
        }
        cited.count { cuts[it].usesMir }.takeIf { it > 0 }?.let { event("FLOAT_RECEIVER", "MIR_CITED", it.toLong()) }
        if (cited.all { cuts[it].sources.size == 1 }) family = CutFamily.SOURCE_MIXED_ROUNDING
        fun receipt(): String {
            charge(cuts.sumOf { it.columns.size.toLong() } + projected.extent())
            val gap = certificate.pricingGap(view, result.primal)
            val operands = listOf(incumbent, cutoff.toDouble(), uncutBound, sourcePoint, full).joinToString("_", transform = ::bits)
            val ordinary = ordinaryBound?.toDouble()?.let(::bits) ?: "NA"
            val pricing = listOf(result.objective, gap.pointObjective, gap.reduced, gap.point, gap.endpoint, gap.loss,
                gap.total).joinToString("_", transform = ::bits)
            val batch = cuts.indices.joinToString("_Q") { i ->
                val cut = cuts[i]
                val row = first + i
                val weights = cut.weights.joinToString("-", transform = ::bits)
                val terms = cut.columns.indices.joinToString("_") { j -> "${cut.columns[j]}-${bits(cut.coefficients[j])}" }
                "${row}-${ids.row(row).id}_M${bits(certificate.multiplier(row))}_F${if (cut.usesMir) 1 else 0}" +
                    "_S${cut.sources.joinToString("-")}" +
                    "_W${weights}_H${bits(cut.rhs)}_C$terms"
            }
            return "D${session.decisionLevel}_A${operands}_B${ordinary}_G${if (result.optimal) 1 else 0}-${gap.column}" +
                "_X${pricing}_Q${batch}_P${scope()}"
        }
        val prune = exact(full) >= cutoff
        if (!prune) {
            val shortfall = (cutoff.toDouble() - full) / maxOf(1.0, abs(cutoff.toDouble()))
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
        recordPruneBound(full)
        sink.lp.observePrune()
        event("CHECKED_USE", "BOUND_PRUNE")
        LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
        true
    }

    private fun NumericalMpsCuts.Selected.scopedRow(id: Long): LpScopedRow {
        val terms = columns.indices.map { i -> columns[i] to ExactLpNumber.ofIeee(coefficients[i]) }
        val slack = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false)
        return LpScopedRow(id, terms, ExactLpNumber.ofIeee(rhs), slack, ExactLpRow(global = false))
    }

    private fun upperObjective(value: Double): Double =
        (value + FLOAT_EVIDENCE_TOLERANCE * maxOf(1.0, abs(value))).nextUp()

    private fun exact(value: Double): BigFraction = checkNotNull(BigFraction.ofDouble(value))
    private fun bits(value: Double): String = value.toBits().toString(16)

    companion object {
        private val FAMILY = CutFamily.SOURCE_AGGREGATION
        private const val MAX_CONSULTATIONS = 64
        private const val MAX_RECEIPTS = 4
        private const val MAX_WORK = 750_000L
        private const val MAX_SCAN_WORK = 60_000L
        private const val ALLOCATION = 8L * 1024 * 1024
    }
}
