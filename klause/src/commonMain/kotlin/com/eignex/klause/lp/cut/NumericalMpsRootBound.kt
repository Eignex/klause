package com.eignex.klause.lp.cut

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.FloatNodeView
import com.eignex.klause.lp.engine.LpEngineFactory
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.extended
import com.eignex.klause.lp.engine.newLpSolver
import com.eignex.klause.solver.result.LpPhaseStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

internal enum class SourceJointSplitMode { UNARY, FRACTIONAL, CAPACITY }

// Original source coordinates and declarations are the only premises at the global root.
@Suppress("ReturnCount", "LongMethod")
internal fun numericalMpsRootBound(
    source: NumericalMpsCutSource,
    cuts: Boolean,
    factory: LpEngineFactory,
    cancellation: ExecutionControl,
    jointMode: SourceJointSplitMode = SourceJointSplitMode.FRACTIONAL,
    captureSplits: Boolean = false,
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
        return FloatDeductionCertificate.of(
            model, y, node = FloatNodeView(model, openSide), requireOpenSideSupport = true,
        )
    }
    fun price(
        state: LpExactState,
        model: LpModel,
        point: FloatLpResult,
        stage: String,
        guideWork: Long = remaining() / 2L,
    ): FloatDeductionCertificate? {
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
        val result = solve(projected, "${stage}_PRICE_GUIDE", point.basis, minOf(guideWork, remaining() / 2L)) ?: return null
        return certify(model, result.duals)?.also { observe("${stage}_GUIDED_CHECKED") }
    }
    fun splitBound(
        uncut: LpExactState,
        point: FloatLpResult,
        first: Int,
        face: Int,
        second: Int = -1,
        stage: String = "SPLIT_FACE",
        workLimit: Long = SPLIT_WORK,
    ): Double? {
        stop.charge(uncut.model.numVars.toLong())
        val firstSide = ExactLpSide(ExactLpNumber.of((face and 1).toLong()))
        val secondSide = ExactLpSide(ExactLpNumber.of((face shr 1).toLong()))
        val columns = List(uncut.model.numVars) { j ->
            val original = uncut.model.column(j)
            when (j) {
                first -> original.copy(bounds = ExactLpBounds(firstSide, firstSide))
                second -> original.copy(bounds = ExactLpBounds(secondSide, secondSide))
                else -> original
            }
        }
        val region = LpExactState(uncut.model.withBoundColumns(columns), rows = uncut.rows, previous = uncut)
        region.inheritProjection(uncut)
        region.inheritScalars(uncut)
        val projected = project(region) ?: return null
        val pointOnFace = solve(projected, stage, point.basis, minOf(workLimit, remaining() / 4L)) ?: return null
        return price(region, projected, pointOnFace, stage, workLimit)?.lowerBound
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
        val lower = root.lower.copyOf()
        val upper = root.upper.copyOf()
        if (source.fullMir) {
            val charge = 2L * (uncutModel.numVars + uncutModel.m +
                (uncutModel.doubleView?.colVal?.size ?: uncutModel.csc.rowIdx.size))
            if (charge > remaining()) return ordinary
            stop.charge(charge)
            val rows = FloatNodeView(uncutModel).rows.value
            for (j in lower.indices) {
                if (stop()) return ordinary
                val (low, high) = rows.impliedBounds(j)
                val integral = uncut.model.column(j).integral
                val boundedLow = maxOf(lower[j], if (integral) ceil(low) else low)
                val boundedHigh = minOf(upper[j], if (integral) floor(high) else high)
                if (boundedLow > boundedHigh) continue
                if (boundedLow > lower[j]) observe("IMPLIED_LOWER")
                if (boundedHigh < upper[j]) observe("IMPLIED_UPPER")
                lower[j] = boundedLow
                upper[j] = boundedHigh
            }
        }
        val endScan = work + minOf(remaining() / 4L, ROOT_SCAN_WORK)
        val scan = stop or ExecutionControl({ work >= endScan })
        val chosen = separator.selectInSourceCoordinates(point.primal, lower, upper, scan) { name, count ->
            if (count > 0) phases["SEPARATION_$name"] = count
        }
        val aggregates = chosen.mapIndexed { i, cut -> cut.scopedRow(uncut.rows.lastId + i + 1L, global = true) }
        var strongestSplit = -1
        var splitFloor = Double.NEGATIVE_INFINITY
        var firstJointRow = -1
        val rows = if (aggregates.isEmpty() && source.fullMir && ordinary != null) {
            val candidates = (0 until uncut.model.n).filter { j ->
                uncut.model.column(j).integral && lower[j] == 0.0 && upper[j] == 1.0 &&
                    point.primal[j] > SPLIT_FRACTION && point.primal[j] < 1.0 - SPLIT_FRACTION
            }.sortedBy { j -> abs(point.primal[j] - 0.5) }
            if (captureSplits) {
                observe("CAPTURE_ROOT_${point.objective.splitBits()}_${ordinary.splitBits()}")
                val captureEnd = work + minOf(remaining() / 8L, ROOT_SCAN_WORK)
                separator.captureSplitRows(point.primal, candidates, stop or ExecutionControl({ work >= captureEnd }),
                    ::observe)
            }
            val splits = ArrayList<LpScopedRow>()
            fun retain(cut: LpScopedRow, floor: Double) {
                if (floor > splitFloor) {
                    strongestSplit = splits.size
                    splitFloor = floor
                }
                splits.add(cut)
            }
            for (column in candidates.take(SPLIT_COLUMNS)) {
                if (remaining() < 4L * SPLIT_WORK || stop()) break
                observe("SPLIT_ATTEMPTED")
                val lo = splitBound(uncut, point, column, 0)
                val hi = if (lo == null) null else splitBound(uncut, point, column, 1)
                if (captureSplits) observe("CAPTURE_UNARY_${column}_${lo?.splitBits() ?: "X"}_${hi?.splitBits() ?: "X"}")
                if (lo == null || hi == null) continue
                observe("SPLIT_BOTH_CHECKED")
                val atPoint = lo + (hi - lo) * point.primal[column]
                if (atPoint <= point.objective + SPLIT_MARGIN) continue
                val cut = sourceObjectiveSplitRow(uncut.model, uncut.rows.lastId + splits.size + 1L, column, lo, hi)
                    ?: continue
                retain(cut, minOf(lo, hi))
                observe("SPLIT_SEPARATING")
            }
            val pairs = when (jointMode) {
                SourceJointSplitMode.UNARY -> emptyList()
                SourceJointSplitMode.FRACTIONAL -> fractionalPairs(candidates, point.primal)
                SourceJointSplitMode.CAPACITY -> {
                    val capacityEnd = work + minOf(remaining() / 8L, ROOT_SCAN_WORK)
                    separator.capacitySplitPairs(point.primal, candidates, lower, JOINT_SPLITS,
                        stop or ExecutionControl({ work >= capacityEnd })).also {
                        phases["CAPACITY_PAIRS"] = it.size.toLong()
                    }
                }
            }
            val jointEnd = work + remaining() / 2L
            for ((first, second) in pairs.take(JOINT_SPLITS)) {
                if (jointEnd - work < SPLIT_WORK / 2L || stop()) break
                observe("JOINT_ATTEMPTED")
                val bounds = DoubleArray(4) { face ->
                    val available = jointEnd - work
                    if (available <= 0L) Double.NaN else splitBound(
                        uncut, point, first, face, second, stage = "JOINT_FACE", workLimit = minOf(SPLIT_WORK, available / 2L),
                    ) ?: Double.NaN
                }
                if (captureSplits) {
                    val faces = bounds.joinToString("_") { if (it.isFinite()) it.splitBits() else "X" }
                    observe("CAPTURE_PAIR_${first}_${second}_$faces")
                }
                if (bounds.any { !it.isFinite() }) continue
                observe("JOINT_ALL_CHECKED")
                val split = jointObjectiveSplit(bounds, point.primal[first], point.primal[second]) ?: continue
                if (split.valueAt(point.primal[first], point.primal[second]) <= point.objective + SPLIT_MARGIN) continue
                val cut = sourceObjectiveRow(uncut.model, uncut.rows.lastId + splits.size + 1L,
                    mapOf(first to split.first, second to split.second), split.constant) ?: continue
                if (firstJointRow < 0) firstJointRow = splits.size
                retain(cut, split.floor)
                observe("JOINT_SEPARATING")
            }
            splits
        } else aggregates
        if (rows.isEmpty() || stop()) return ordinary
        stop.charge(rows.sumOf { it.coefficientCount.toLong() })
        val selected = LpExactState(uncut.baseModel.appendScopedRows(emptyList(), rows))
        val selectedModel = project(selected) ?: return ordinary
        observe("INSTALLED")
        val result = solve(selectedModel, "SELECTED_SOLVE", point.basis.extended(uncut.model, selected.model),
            remaining() * 2L / 3L) ?: return ordinary
        val selectedProof = price(selected, selectedModel, result, "SELECTED")
        val directProof = if (strongestSplit >= 0 && splitFloor > (selectedProof?.lowerBound ?: ordinary
                ?: Double.NEGATIVE_INFINITY)
        ) {
            val multipliers = DoubleArray(selectedModel.m)
            multipliers[uncutModel.m + strongestSplit] = -1.0
            certify(selectedModel, multipliers)?.also { observe("SPLIT_DIRECT_CHECKED") }
        } else null
        val proof = if (directProof == null) selectedProof
        else if (selectedProof == null || directProof.lowerBound > selectedProof.lowerBound) directProof else selectedProof
        if (proof == null) return ordinary
        val usesSelected = rows.indices.any { proof.multiplier(uncutModel.m + it) < 0.0 }
        if (usesSelected) observe("SELECTED_CITED")
        if (usesSelected && aggregates.isEmpty()) observe("SPLIT_CITED")
        if (firstJointRow >= 0 &&
            (firstJointRow until rows.size).any { proof.multiplier(uncutModel.m + it) < 0.0 }
        ) observe("JOINT_CITED")
        if (usesSelected && (ordinary == null || proof.lowerBound > ordinary)) proof.lowerBound else ordinary
    } finally {
        onWork(LpPhaseStats(calls = 1L, work = work, outcomes = phases))
    }
}

private fun fractionalPairs(candidates: List<Int>, point: DoubleArray): List<Pair<Int, Int>> {
    val shortlist = candidates.take(SPLIT_COLUMNS)
    return shortlist.flatMapIndexed { i, first -> shortlist.drop(i + 1).map { first to it } }
        .sortedBy { (first, second) -> abs(point[first] - 0.5) + abs(point[second] - 0.5) }
        .take(JOINT_SPLITS)
}

// On each binary face the objective is at least its checked lower bound. Interpolate the two
// bounds and round the coefficient down since the original indicator is nonnegative.
internal fun sourceObjectiveSplitRow(
    model: ExactLpModel,
    id: Long,
    column: Int,
    lowFaceBound: Double,
    highFaceBound: Double,
): LpScopedRow? {
    val slope = if (highFaceBound == lowFaceBound) 0.0 else (highFaceBound - lowFaceBound).nextDown()
    return sourceObjectiveRow(model, id, mapOf(column to slope), lowFaceBound)
}

private fun sourceObjectiveRow(
    model: ExactLpModel,
    id: Long,
    slopes: Map<Int, Double>,
    lower: Double,
): LpScopedRow? {
    val rhs = (model.objective.externalConstant.approximation - lower).nextUp()
    if (!rhs.isFinite()) return null
    val terms = ArrayList<Pair<Int, ExactLpNumber>>()
    for (j in 0 until model.n) {
        val objective = model.objective.cost(j).approximation
        val slope = slopes[j]
        val coefficient = if (slope != null && slope != 0.0) (slope - objective).nextDown() else -objective
        if (!coefficient.isFinite()) return null
        if (coefficient != 0.0) terms.add(j to ExactLpNumber.ofIeee(coefficient))
    }
    val slack = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false)
    return LpScopedRow(id, terms, ExactLpNumber.ofIeee(rhs), slack, ExactLpRow(global = true))
}

internal class JointObjectiveSplit(val constant: Double, val first: Double, val second: Double) {
    val floor: Double get() = ((constant + minOf(0.0, first)).nextDown() + minOf(0.0, second)).nextDown()
    fun valueAt(a: Double, b: Double): Double = constant + first * a + second * b
}

// Each corner and its two neighbors determine a candidate slope. Lower the intercept until
// all four certified faces imply the same objective row.
internal fun jointObjectiveSplit(bounds: DoubleArray, pointFirst: Double, pointSecond: Double): JointObjectiveSplit? {
    var best: JointObjectiveSplit? = null
    var bestValue = Double.NEGATIVE_INFINITY
    for (corner in 0..3) {
        val first = if ((corner and 1) == 0) bounds[corner xor 1] - bounds[corner]
        else bounds[corner] - bounds[corner xor 1]
        val second = if ((corner and 2) == 0) bounds[corner xor 2] - bounds[corner]
        else bounds[corner] - bounds[corner xor 2]
        if (!first.isFinite() || !second.isFinite()) continue
        var intercept = Double.POSITIVE_INFINITY
        for (face in 0..3) {
            val a = if ((face and 1) == 0) 0.0 else first
            val b = if ((face and 2) == 0) 0.0 else second
            intercept = minOf(intercept, ((bounds[face] - a).nextDown() - b).nextDown())
        }
        if (!intercept.isFinite()) continue
        val cut = JointObjectiveSplit(intercept, first, second)
        val value = cut.valueAt(pointFirst, pointSecond)
        if (value.isFinite() && value > bestValue) {
            best = cut
            bestValue = value
        }
    }
    return best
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
private const val SPLIT_WORK = 650_000L
private const val SPLIT_COLUMNS = 8
private const val JOINT_SPLITS = 4
private const val SPLIT_FRACTION = 0.05
private const val SPLIT_MARGIN = 1e-7
