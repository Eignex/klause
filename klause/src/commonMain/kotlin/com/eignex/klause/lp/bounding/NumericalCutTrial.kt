package com.eignex.klause.lp.bounding

import com.eignex.klause.ir.Term
import com.eignex.klause.lp.cut.NumericalMpsCutSource
import com.eignex.klause.lp.cut.NumericalMpsCuts
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.FLOAT_EVIDENCE_TOLERANCE
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.FloatNodeView
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.extended
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.result.LpPhaseStats
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

internal class NumericalCutTrial(private val source: NumericalMpsCutSource) {
    private class OpenReceipt(val shortfall: Double, val family: CutFamily, val fields: String)

    private class ScopedBound(
        val bound: Double,
        val cutFreeUpper: Double,
        val scope: LongArray,
        val family: CutFamily,
        val receipt: String,
    )

    private val separator = NumericalMpsCuts(source)
    private val sourceIntColumns = source.columns.indices.filter { j ->
        val term = source.columns[j]
        term != NumericalMpsCuts.UNMAPPED_TERM && Term.isInt(term)
    }.toIntArray()
    private val retained = ArrayList<ScopedBound>()
    private var consultations = 0
    private var recorded = 0
    private var recordedProjectionDeclines = 0
    private var recordedInherited = 0
    private var uncutBasis: Basis? = null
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
        if (session.decisionLevel == 0 || lpWorkAllowanceSpent() || cancellation()) return false
        val threshold = cutoff.toDouble().nextDown()
        val inherited = retained.firstOrNull {
            it.bound >= threshold && it.cutFreeUpper < threshold && exact(it.bound) >= cutoff &&
                covers(this, session, it, cancellation)
        }
        if (inherited != null && !cancellation() && !lpWorkAllowanceSpent()) {
            val incumbent = fixingCutoff.takeIf { it.isFinite() } ?: searchCutoff
            val stats = sink.lp.cutLifecycle
            if (recordedInherited < MAX_RECEIPTS) {
                recordedInherited++
                val current = sourceIntColumns.joinToString("_") { j ->
                    val d = session.intDomain(Term.intVar(source.columns[j]))
                    "${d.min}-${d.max}"
                }
                noteNodeOverhead(sourceIntColumns.size.toLong() + inherited.receipt.length)
                stats.event(inherited.family, "FLOAT_INHERITED_RECEIPT",
                    "D${session.decisionLevel}_A${bits(incumbent)}_${bits(cutoff.toDouble())}" +
                        "_P${current}_FROM${inherited.receipt}")
            }
            if (source.inheritedCutReceiptOnly) {
                stats.event(inherited.family, "FLOAT_RECEIVER", "INHERITED_WITHHELD")
                return false
            }
            if (cancellation() || lpWorkAllowanceSpent()) return false
            recordPruneBound(inherited.bound)
            sink.lp.observePrune()
            stats.event(inherited.family, "CHECKED_USE", "INHERITED_BOUND_PRUNE")
            LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
            return true
        }
        if (consultations >= MAX_CONSULTATIONS || !baseline.optimal) return false
        val grant = minOf(nodeQueryWorkBudget() ?: Long.MAX_VALUE, nodeWorkBudget().takeIf { it > 0L }
            ?: Long.MAX_VALUE, MAX_WORK)
        val baselinePoint = upperObjective(baseline.objective + base.objectiveConstant.toDouble())
        if (grant <= 0L || (ordinaryBound == null && !(baselinePoint < threshold))) return false
        consultations++
        val stats = sink.lp.cutLifecycle
        var family = FAMILY
        fun event(stage: String, outcome: String, count: Long = 1L) = stats.event(family, stage, outcome, count)
        val incumbent = fixingCutoff.takeIf { it.isFinite() } ?: searchCutoff
        event("FLOAT_RECEIVER", "OPEN_NODE")
        if (ordinaryBound == null) event("FLOAT_RECEIVER", "ORDINARY_BOUND_UNAVAILABLE")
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
        fun solve(model: LpModel, warm: Basis?, work: Long, stage: String): FloatLpResult? {
            if (work <= 0L || cancellation() || lpWorkAllowanceSpent()) return null
            return dualSimplex(model, cancellation, workLimit = work).use { solver ->
                try {
                    solver.solve(warm)?.also { observeCutFill(it.luMaxFill, model.m) }.also {
                        solver.lastTermination?.let { outcome -> event(stage, outcome.name) }
                    }
                } finally {
                    solveWork += solver.lastWorkOps
                    sink.lp.observeSolve()
                    observeSolveCost(sink, solver)
                }
            }
        }
        val source = separator.sourceNode(session, scan(MAX_SCAN_WORK)) ?: run {
            event("FLOAT_RECEIVER", "SOURCE_DECLINED")
            return false
        }
        val uncut = LpExactState(source.model)
        val uncutModel = project(uncut, "FLOAT_UNCUT_PROJECTION") ?: run {
            projectionDeclined("UNCUT_PROJECTION_DECLINED")
            return false
        }
        val point = solve(uncutModel, uncutBasis, available() / 2L, "FLOAT_UNCUT_SOLVE") ?: run {
            event("FLOAT_RECEIVER", "UNCUT_NO_POINT")
            return false
        }
        if (point.optimal) uncutBasis = point.basis
        val sourcePoint = upperObjective(point.objective)
        if (!point.optimal || !(sourcePoint < threshold) || cancellation() || lpWorkAllowanceSpent()) {
            event("FLOAT_RECEIVER", if (point.optimal) "UNCUT_POINT_AT_CUTOFF" else "UNCUT_TRUNCATED")
            return false
        }
        charge(uncutModel.extent())
        fun openSide(stage: String): (Int, Boolean) -> Unit = { column, lower ->
            event(stage, "C${column}_${if (lower) "LOWER" else "UPPER"}")
        }
        val uncutBound = FloatDeductionCertificate.of(
            uncutModel, point.duals,
            node = FloatNodeView(uncutModel, openSide("FLOAT_UNCUT_OPEN_SIDE")), requireOpenSideSupport = true,
        )?.lowerBound
            ?: run {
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
        val rows = cuts.mapIndexed { i, cut -> cut.scopedRow(uncut.rows.lastId + i + 1L, global = false) }
        charge(cuts.sumOf { it.columns.size.toLong() })
        val ids = uncut.rows.append(rows.map { it.id }, 0)
        val installed = LpExactState(uncut.baseModel.appendScopedRows(emptyList(), rows), rows = ids)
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
            solve(projected, point.basis.extended(uncut.model, installed.model), available(), "FLOAT_SELECTED_SOLVE")
        } finally {
            event("RETIREMENT", "QUERY_COMPLETE")
            stats.families = oldFamilies
        }
        if (result == null || cancellation()) {
            event("FLOAT_RECEIVER", "NO_POINT")
            return false
        }
        charge(projected.extent())
        val view = FloatNodeView(projected, openSide("FLOAT_SELECTED_OPEN_SIDE"))
        val certificate = FloatDeductionCertificate.of(projected, result.duals,
            sink.lp.certificationObserver(LpRoute.NODE), view, requireOpenSideSupport = true) ?: run {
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
            val keep = sourcePoint < full &&
                (retained.size < MAX_RETAINED || (retained.lastOrNull()?.bound ?: Double.POSITIVE_INFINITY) < full)
            var fields: String? = null
            if (shortfall < (closestOpen?.shortfall ?: Double.POSITIVE_INFINITY)) {
                fields = receipt()
                closestOpen = OpenReceipt(shortfall, family, fields)
            }
            if (keep && !cancellation() && !lpWorkAllowanceSpent()) {
                retain(this, session, point.primal, full, sourcePoint, family, fields ?: receipt())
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

    // Both the saved proof's interval box and a cut-free point must survive. A tighter
    // interval may invalidate the cut-free point even while preserving the proof.
    private fun covers(
        engine: LpEngine,
        session: PropagationSession,
        bound: ScopedBound,
        stop: ExecutionControl,
    ): Boolean {
        engine.noteNodeOverhead(sourceIntColumns.size.toLong())
        for (i in sourceIntColumns.indices) {
            if (stop()) return false
            val domain = session.intDomain(Term.intVar(source.columns[sourceIntColumns[i]]))
            val offset = 4 * i
            if (domain.min < bound.scope[offset] || domain.max > bound.scope[offset + 1] ||
                domain.min > bound.scope[offset + 2] || domain.max < bound.scope[offset + 3]
            ) return false
        }
        return true
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun retain(
        engine: LpEngine,
        session: PropagationSession,
        point: DoubleArray,
        lower: Double,
        cutFreeUpper: Double,
        family: CutFamily,
        receipt: String,
    ) {
        if (4L * Long.SIZE_BYTES * sourceIntColumns.size + 2L * receipt.length > MAX_RECEIPT_BYTES) return
        engine.noteNodeOverhead(4L * sourceIntColumns.size * (1L + retained.size))
        val scope = LongArray(4 * sourceIntColumns.size)
        for (i in sourceIntColumns.indices) {
            val j = sourceIntColumns[i]
            val domain = session.intDomain(Term.intVar(source.columns[j]))
            val value = point[j]
            if (!value.isFinite() || value < Long.MIN_VALUE.toDouble() || value >= Long.MAX_VALUE.toDouble()) return
            scope[4 * i] = domain.min
            scope[4 * i + 1] = domain.max
            scope[4 * i + 2] = floor(value).toLong()
            scope[4 * i + 3] = ceil(value).toLong()
        }
        val duplicate = retained.indexOfFirst { existing -> existing.scope.contentEquals(scope) }
        if (duplicate >= 0) {
            if (retained[duplicate].bound >= lower) return
            retained.removeAt(duplicate)
        }
        retained.add(ScopedBound(lower, cutFreeUpper, scope, family, receipt))
        retained.sortByDescending { it.bound }
        if (retained.size > MAX_RETAINED) retained.removeAt(retained.lastIndex)
        engine.sink.lp.cutLifecycle.event(family, "FLOAT_RECEIVER", "INHERITED_RETAINED")
    }

    private fun upperObjective(value: Double): Double =
        (value + FLOAT_EVIDENCE_TOLERANCE * maxOf(1.0, abs(value))).nextUp()

    private fun exact(value: Double): BigFraction = checkNotNull(BigFraction.ofDouble(value))
    private fun bits(value: Double): String = value.toBits().toString(16)

    companion object {
        private val FAMILY = CutFamily.SOURCE_AGGREGATION
        private const val MAX_CONSULTATIONS = 64
        private const val MAX_RECEIPTS = 4
        private const val MAX_RETAINED = 8
        private const val MAX_RECEIPT_BYTES = 16L * 1024L
        private const val MAX_WORK = 750_000L
        private const val MAX_SCAN_WORK = 60_000L
        private const val ALLOCATION = 8L * 1024 * 1024
    }
}
