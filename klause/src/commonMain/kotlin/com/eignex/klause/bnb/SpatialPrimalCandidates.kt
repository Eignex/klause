package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.lp.bnb.lpBasis
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.primal.LpDiveStep
import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.toInwardLowerDouble
import com.eignex.klause.util.toInwardUpperDouble
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.round

internal sealed interface SpatialWitnessOutcome {
    data class Accepted(
        val objective: Double,
        val exactObjective: BigFraction?,
        val witness: Any,
    ) : SpatialWitnessOutcome {
        fun feasible(canCloseLeaf: Boolean) =
            BnbIncumbentCheck.Feasible(objective, exactObjective, witness, canCloseLeaf)
    }

    data object Rejected : SpatialWitnessOutcome

    // The checker decided every constraint, and the point violates one or improves nothing.
    data object Refuted : SpatialWitnessOutcome
}

internal fun interface SpatialWitnessChecker {
    fun check(
        point: DoubleArray,
        exactPoint: List<BigFraction>?,
        stop: ExecutionControl,
    ): SpatialWitnessOutcome
}

internal class SpatialPrimalCandidates(
    private val adapter: SpatialBnbAdapter,
    private val nodeBoxes: Array<RealBox>,
    private val witnessChecker: SpatialWitnessChecker,
    private val solveContext: LpSolveContext,
    private val sink: SolveStatsSink,
    private val extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)?,
    tryRootSplit: Boolean,
) {
    private val graph = adapter.graph
    private val driver = adapter.driver
    private val config = adapter.config
    private val numericalMode = config.numericalMode
    private var tryRootSplit = tryRootSplit
    private val pointPolish by lazy(LazyThreadSafetyMode.NONE) {
        SpatialPointPolish(graph, spatialStrictBoundaryMargin(config.feasibilityTolerance), config.tuning)
    }
    private var fractionalPrimalChecks = 0L
    private var integralMultistartChecks = 0L

    fun buildFeasibleOutcome(
        node: BnbNode,
        accepted: SpatialWitnessOutcome.Accepted,
        res: BnbNodeLpResult.Optimal,
        isExactPoint: Boolean,
    ): BnbIncumbentCheck.Feasible {
        val effectiveBound = maxOf(node.dualBound, res.certifiedBound)
        val nodeExact = node.exactDualBound
        val resExact = res.exactBound
        val effectiveExact = when {
            resExact == null -> nodeExact
            nodeExact == null -> resExact
            resExact > nodeExact -> resExact
            else -> nodeExact
        }
        val canClose = config.satisfactionOnly || (
            isExactPoint && effectiveExact != null && accepted.exactObjective != null &&
                effectiveExact >= accepted.exactObjective
            ) || (
            effectiveBound.isFinite() &&
                adapter.closesGap(accepted.objective, accepted.exactObjective, effectiveBound, effectiveExact)
            )
        return accepted.feasible(canClose)
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    fun tryIntegralPrimalCandidates(
        node: BnbNode,
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        lpResult: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        fun tryPoint(pt: DoubleArray, exact: List<BigFraction>? = null): BnbIncumbentCheck.Feasible? =
            tryWitness(pt, exact, stop)?.let { buildFeasibleOutcome(node, it, lpResult, isExactPoint = exact != null) }

        fun tryRepaired(base: DoubleArray, withBand: Boolean = true): BnbIncumbentCheck.Feasible? {
            val repaired = graph.repairForwardNumerical(base, stop)
            if (withBand && numericalMode) {
                pullOperatorsIntoResidualBand(base, repaired)?.let { tryPoint(it)?.let { ok -> return ok } }
            }
            return tryPoint(repaired)
        }

        // Prefer a centered point on narrow tolerance-band boxes when it matches the LP objective.
        val centered = buildNarrowBandCenteredPoint(primal)
        if (centered != null && centeredMatchesObjective(centered, primal)) {
            tryPoint(centered)?.let { return it }
        }
        tryPoint(primal, if (numericalMode) null else exactPrimal)?.let { return it }
        val inward = if (numericalMode) clampRealBounds(primal, nominal = false) else null
        val base = inward ?: primal
        if (inward != null) tryPoint(inward)?.let { return it }
        if (centered != null) tryPoint(centered)?.let { return it }
        val repairedBase = graph.repairForwardNumerical(base, stop)
        if (numericalMode) {
            pullOperatorsIntoResidualBand(base, repairedBase)?.let { tryPoint(it)?.let { ok -> return ok } }
        }
        tryPoint(repairedBase)?.let { return it }
        if (numericalMode) {
            repairInverseNumerical(base, stop)?.let { tryPoint(it)?.let { ok -> return ok } }
            for (slack in doubleArrayOf(0.0, 0.85)) {
                projectOntoRelaxedLinearRows(base, slack)?.let { tryRepaired(it)?.let { ok -> return ok } }
            }
            tryPolished(base, ::tryPoint, ::tryRepaired, stop)?.let { return it }
            tryPolished(repairedBase, ::tryPoint, ::tryRepaired, stop)?.let { return it }
            if (!adapter.bestLocalIncumbentObjective.isFinite() && !stop() &&
                (node.depth == 0 || integralMultistartChecks++ % config.tuning.spatialMultistartPolishCadence == 0L)
            ) {
                if (node.depth == 0 && tryRootSplit) {
                    tryRootSplit = false
                    val split = SpatialProductCompletion(graph, solveContext, sink, adapter.spatialNodeLpAllowance())
                    split.propose(base, config.feasibilityTolerance, stop) { point ->
                        tryPoint(point) ?: tryRepaired(point) ?: tryPolished(point, ::tryPoint, ::tryRepaired, stop)
                    }?.let { return it }
                }
                tryMultistartContinuousPolish(base, ::tryPoint, ::tryRepaired, stop)?.let { return it }
            }
        }
        nudgeOffStrictBoundaries(base)?.let { nudged ->
            tryPoint(nudged)?.let { return it }
            tryRepaired(nudged, withBand = false)?.let { return it }
        }
        if (numericalMode) {
            clampRealBounds(primal, nominal = true)?.let { nominal ->
                tryPoint(nominal)?.let { return it }
                tryRepaired(nominal, withBand = false)?.let { return it }
                nudgeOffStrictBoundaries(nominal)?.let { nudged ->
                    tryPoint(nudged)?.let { return it }
                    tryRepaired(nudged, withBand = false)?.let { return it }
                }
            }
        }
        extraPrimalProposals?.invoke(primal, stop)?.forEach { proposal ->
            tryPoint(proposal)?.let { return it }
        }
        return null
    }

    private fun tryPolished(
        start: DoubleArray,
        tryPoint: (DoubleArray, List<BigFraction>?) -> BnbIncumbentCheck.Feasible?,
        tryRepaired: (DoubleArray, Boolean) -> BnbIncumbentCheck.Feasible?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val polished = pointPolish.polish(start, stop) ?: return null
        return tryPoint(polished, null) ?: tryRepaired(polished, true)
    }

    @Suppress("ReturnCount")
    private fun tryMultistartContinuousPolish(
        base: DoubleArray,
        tryPoint: (DoubleArray, List<BigFraction>?) -> BnbIncumbentCheck.Feasible?,
        tryRepaired: (DoubleArray, Boolean) -> BnbIncumbentCheck.Feasible?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val mid = boxMidpointPrimal()
        for (c in 0 until graph.numColumns) {
            if (graph.columns[c].kind != BnbColumnKind.REAL) mid[c] = base[c]
        }
        val midRepaired = graph.repairForwardNumerical(mid, stop)
        tryPoint(midRepaired, null)?.let { return it }
        tryPolished(midRepaired, tryPoint, tryRepaired, stop)?.let { return it }
        if (stop()) return null
        val blend = DoubleArray(graph.numColumns) { c ->
            if (graph.columns[c].kind == BnbColumnKind.REAL && base[c].isFinite() && mid[c].isFinite()) {
                0.5 * (base[c] + mid[c])
            } else {
                base[c]
            }
        }
        val blendRepaired = graph.repairForwardNumerical(blend, stop)
        tryPoint(blendRepaired, null)?.let { return it }
        return tryPolished(blendRepaired, tryPoint, tryRepaired, stop)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun tryFractionalDiscretePrimalCandidates(
        node: BnbNode,
        primal: DoubleArray,
        lpResult: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val rounded = roundDiscreteAndRepair(primal, stop)
        if (rounded != null) {
            tryWitness(rounded, null, stop)?.let {
                return buildFeasibleOutcome(node, it, lpResult, isExactPoint = false)
            }
            if (numericalMode && !stop() &&
                (!adapter.bestLocalIncumbentObjective.isFinite() ||
                    node.depth <= config.tuning.roundingHeuristicFullDepth)
            ) {
                pointPolish.polish(rounded, stop)?.let { polished ->
                    tryWitness(polished, null, stop)?.let {
                        return buildFeasibleOutcome(node, it, lpResult, isExactPoint = false)
                    }
                    val repaired = graph.repairForwardNumerical(polished, stop)
                    tryWitness(repaired, null, stop)?.let {
                        return buildFeasibleOutcome(node, it, lpResult, isExactPoint = false)
                    }
                }
            }
        }
        if (!numericalMode || stop() || lpResult.isFallback) return null
        val checkIndex = fractionalPrimalChecks++
        val hasIncumbent = adapter.bestLocalIncumbentObjective.isFinite()
        val stepIters = config.tuning.spatialPrimalDiveStepIterations
        val maxDiveSteps = config.tuning.spatialPrimalDiveMaxSteps
        if (stepIters <= 0) return null

        val completionCadence = if (hasIncumbent) {
            config.tuning.spatialPrimalCompletionIncumbentCadence
        } else {
            config.tuning.spatialPrimalCompletionCadence
        }
        val runCompletion = node.depth == 0 ||
            node.depth <= config.tuning.roundingHeuristicFullDepth ||
            checkIndex % completionCadence == 0L
        if (runCompletion) {
            tryFixedDiscreteLpCompletion(node, primal, lpResult, stepIters, stop)?.let { return it }
        }
        if (stop() || maxDiveSteps <= 0) return null
        val diveCadence = if (hasIncumbent) {
            config.tuning.spatialPrimalDiveIncumbentCadence
        } else {
            config.tuning.spatialPrimalDiveCadence
        }
        if (node.depth == 0 || checkIndex % diveCadence == 0L) {
            trySpatialLpRoundingDive(node, primal, lpResult, maxDiveSteps, stepIters, stop)?.let { return it }
        }
        return null
    }

    @Suppress("ReturnCount")
    private fun tryFixedDiscreteLpCompletion(
        node: BnbNode,
        primal: DoubleArray,
        lpResult: BnbNodeLpResult.Optimal,
        stepIterations: Int,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val fixBounds = ArrayList<BnbBoundChange>()
        for (c in 0 until graph.numColumns) {
            if (graph.columns[c].kind == BnbColumnKind.REAL || nodeBoxes[c].isPoint) continue
            val target = roundedDiscreteTarget(c, primal[c]) ?: return null
            fixBounds.addAll(fixedAt(c, target))
        }
        if (fixBounds.isEmpty()) return null
        return driver.withPrimalScope(lpResult.lpBasis, stop) { lpScope ->
            val step = lpScope.assertBoundsAndSolve(fixBounds, 0L, stepIterations, stop)
            val completed = (step as? LpDiveStep.Optimal)?.result?.primal ?: return@withPrimalScope null
            if (completed.size < graph.numColumns) return@withPrimalScope null
            tryIntegralPrimalCandidates(node, completed, null, lpResult, stop)
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun trySpatialLpRoundingDive(
        node: BnbNode,
        initialPrimal: DoubleArray,
        lpResult: BnbNodeLpResult.Optimal,
        maxSteps: Int,
        stepIterations: Int,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? = driver.withPrimalScope(lpResult.lpBasis, stop) { lpScope ->
        var curPrimal = initialPrimal
        val fixed = BooleanArray(graph.numColumns) { c ->
            graph.columns[c].kind != BnbColumnKind.REAL && nodeBoxes[c].isPoint
        }
        val fracCols = IntArrayList()
        val fracDists = DoubleArray(graph.numColumns)
        for (step in 0 until maxSteps) {
            if (stop() || curPrimal.size < graph.numColumns) return@withPrimalScope null
            fracCols.clear()
            for (c in 0 until graph.numColumns) {
                if (graph.columns[c].kind == BnbColumnKind.REAL || fixed[c]) continue
                val v = curPrimal[c]
                if (!v.isFinite()) return@withPrimalScope null
                val dist = abs(v - round(v))
                if (dist > config.integralityTolerance) {
                    fracDists[c] = dist
                    fracCols.add(c)
                }
            }
            if (fracCols.size == 0) {
                return@withPrimalScope tryIntegralPrimalCandidates(node, curPrimal, null, lpResult, stop)
            }
            val order = argsortBy(fracCols.size) { a, b -> fracDists[fracCols[a]].compareTo(fracDists[fracCols[b]]) }
            val remaining = maxSteps - step
            val batchSize = if (fracCols.size <= remaining) {
                1
            } else {
                minOf(fracCols.size, (fracCols.size + remaining - 1) / remaining)
            }
            val batchBounds = ArrayList<BnbBoundChange>(batchSize * 2)
            val chosen = IntArray(batchSize)
            var chosenCount = 0
            for (k in 0 until batchSize) {
                val col = fracCols[order[k]]
                val target = roundedDiscreteTarget(col, curPrimal[col]) ?: return@withPrimalScope null
                batchBounds.addAll(fixedAt(col, target))
                chosen[chosenCount++] = col
            }
            val saved = lpScope.pushScope(stop)
            if (saved < 0) return@withPrimalScope null
            when (val res = lpScope.assertBoundsAndSolve(batchBounds, 0L, stepIterations, stop)) {
                is LpDiveStep.Optimal -> {
                    curPrimal = res.result.primal
                    for (k in 0 until chosenCount) fixed[chosen[k]] = true
                }
                LpDiveStep.Infeasible -> {
                    lpScope.popScope(saved)
                    val bestCol = chosen[0]
                    val pref = roundedDiscreteTarget(bestCol, curPrimal[bestCol]) ?: return@withPrimalScope null
                    if (chosenCount > 1) {
                        val singleSaved = lpScope.pushScope(stop)
                        if (singleSaved < 0) return@withPrimalScope null
                        val singleRes =
                            lpScope.assertBoundsAndSolve(fixedAt(bestCol, pref), 0L, stepIterations, stop)
                        if (singleRes is LpDiveStep.Optimal) {
                            curPrimal = singleRes.result.primal
                            fixed[bestCol] = true
                            continue
                        }
                        lpScope.popScope(singleSaved)
                    }
                    val alt = alternateDiscreteTarget(bestCol, curPrimal[bestCol], pref)
                        ?: return@withPrimalScope null
                    val altRes = lpScope.assertBoundsAndSolve(fixedAt(bestCol, alt), 0L, stepIterations, stop)
                    if (altRes is LpDiveStep.Optimal) {
                        curPrimal = altRes.result.primal
                        fixed[bestCol] = true
                    } else {
                        return@withPrimalScope null
                    }
                }
                LpDiveStep.Stopped -> return@withPrimalScope null
            }
        }
        if (curPrimal.size >= graph.numColumns && inspectDiscreteFractionality(curPrimal).allIntegral) {
            tryIntegralPrimalCandidates(node, curPrimal, null, lpResult, stop)
        } else {
            null
        }
    }

    private fun fixedAt(column: Int, value: Long): List<BnbBoundChange> =
        listOf(BnbBoundChange(column, upper = false, value), BnbBoundChange(column, upper = true, value))

    @Suppress("ReturnCount")
    private fun roundedDiscreteTarget(col: Int, rawValue: Double): Long? {
        if (!rawValue.isFinite() || abs(rawValue) >= MAX_EXACT_INTEGER_DOUBLE) return null
        val box = nodeBoxes[col]
        val lo = if (box.lower.isFinite()) ceil(box.lower - config.integralityTolerance) else Double.NEGATIVE_INFINITY
        val hi = if (box.upper.isFinite()) floor(box.upper + config.integralityTolerance) else Double.POSITIVE_INFINITY
        if (lo > hi) return null
        val rounded = round(rawValue).coerceIn(lo, hi)
        if (!rounded.isFinite() || abs(rounded) >= MAX_EXACT_INTEGER_DOUBLE) return null
        return rounded.toLong()
    }

    private fun alternateDiscreteTarget(col: Int, rawValue: Double, preferred: Long): Long? {
        val box = nodeBoxes[col]
        val lo = if (box.lower.isFinite()) ceil(box.lower - config.integralityTolerance) else Double.NEGATIVE_INFINITY
        val hi = if (box.upper.isFinite()) floor(box.upper + config.integralityTolerance) else Double.POSITIVE_INFINITY
        val alt = if (rawValue >= preferred.toDouble()) preferred + 1L else preferred - 1L
        val altD = alt.toDouble()
        return alt.takeIf { altD >= lo && altD <= hi && abs(altD) < MAX_EXACT_INTEGER_DOUBLE }
    }

    fun tryWitness(
        point: DoubleArray,
        exactPoint: List<BigFraction>?,
        stop: ExecutionControl,
    ): SpatialWitnessOutcome.Accepted? =
        witnessChecker.check(point, exactPoint, stop) as? SpatialWitnessOutcome.Accepted

    private fun nudgeOffStrictBoundaries(primal: DoubleArray): DoubleArray? {
        var changed = false
        val out = primal.copyOf()
        val tol = spatialStrictBoundaryMargin(config.feasibilityTolerance)
        for (col in 0 until graph.numColumns) {
            if (graph.columns[col].kind != BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            if (box.isEmpty || box.isPoint) continue
            val v = out[col]
            if (graph.columns[col].strictLower && box.lower.isFinite() && v <= box.lower + tol) {
                out[col] = if (box.upper.isFinite()) box.midpoint() else box.lower + 1.0
                changed = true
            } else if (graph.columns[col].strictUpper && box.upper.isFinite() && v >= box.upper - tol) {
                out[col] = if (box.lower.isFinite()) box.midpoint() else box.upper - 1.0
                changed = true
            }
        }
        fun nudgeStrictRow(row: SpatialLinearRow) {
            if (!row.strictLower && !row.strictUpper) return
            var act = 0.0
            for (k in row.columns.indices) act += row.coefficients[k] * out[row.columns[k]]
            val needUp = row.strictLower && row.lower.isFinite() && act <= row.lower + tol
            val needDown = row.strictUpper && row.upper.isFinite() && act >= row.upper - tol
            if (!needUp && !needDown) return
            for (k in row.columns.indices) {
                val col = row.columns[k]
                if (graph.columns[col].kind != BnbColumnKind.REAL) continue
                val a = row.coefficients[k]
                if (a == 0.0) continue
                val box = nodeBoxes[col]
                if (box.isEmpty || box.isPoint) continue
                val moveUp = (needUp && a > 0.0) || (needDown && a < 0.0)
                val target = if (moveUp) {
                    if (box.upper.isFinite()) 0.5 * (out[col] + box.upper) else out[col] + 1.0
                } else {
                    if (box.lower.isFinite()) 0.5 * (out[col] + box.lower) else out[col] - 1.0
                }
                if (target.isFinite() && target != out[col]) {
                    out[col] = target
                    changed = true
                }
            }
        }
        for (row in graph.linearRows) nudgeStrictRow(row)
        for (g in graph.guardedRows) {
            val box = nodeBoxes[g.activatorColumn]
            val p = out.getOrElse(g.activatorColumn) { 0.0 }
            if (g.activeIn(box) || g.activeAt(p)) {
                val beforeChanged = changed
                nudgeStrictRow(g.row)
                // If an unfixed guarded activator's chosen side is stuck on a strict boundary,
                // flip the activator to its complementary side so the paired guarded row can nudge.
                if (changed == beforeChanged && box.lower < 0.5 && box.upper > 0.5 && isStrictRowViolated(g.row, out)) {
                    out[g.activatorColumn] = if (p >= 0.5) 0.0 else 1.0
                    changed = true
                }
            }
        }
        // Second pass for any guarded rows newly activated by an activator flip above.
        if (changed) {
            for (g in graph.guardedRows) {
                val box = nodeBoxes[g.activatorColumn]
                val p = out.getOrElse(g.activatorColumn) { 0.0 }
                if (g.activeIn(box) || g.activeAt(p)) nudgeStrictRow(g.row)
            }
        }
        return if (changed) out else null
    }

    private fun isStrictRowViolated(row: SpatialLinearRow, point: DoubleArray): Boolean {
        if (!row.strictLower && !row.strictUpper) return false
        var act = 0.0
        for (k in row.columns.indices) act += row.coefficients[k] * point[row.columns[k]]
        return (row.strictLower && row.lower.isFinite() && act <= row.lower) ||
            (row.strictUpper && row.upper.isFinite() && act >= row.upper)
    }

    fun hasViolatedUnfixedGuardedRow(primal: DoubleArray): Boolean {
        for (g in graph.guardedRows) {
            val box = nodeBoxes[g.activatorColumn]
            if (box.lower >= 0.5 || box.upper <= 0.5) continue
            val p = primal.getOrElse(g.activatorColumn) { 0.0 }
            if (!g.activeAt(p)) continue
            var act = 0.0
            for (k in g.row.columns.indices) act += g.row.coefficients[k] * primal[g.row.columns[k]]
            val loViol = g.row.lower.isFinite() && (act < g.row.lower - config.feasibilityTolerance ||
                (g.row.strictLower && act <= g.row.lower))
            val hiViol = g.row.upper.isFinite() && (act > g.row.upper + config.feasibilityTolerance ||
                (g.row.strictUpper && act >= g.row.upper))
            if (loViol || hiViol) return true
        }
        return false
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun projectOntoRelaxedLinearRows(point: DoubleArray, slackFactor: Double): DoubleArray? {
        var copy: DoubleArray? = null
        var anyChanged = false
        for (row in graph.linearRows) {
            if (!row.readsSlack) continue
            val cur = copy ?: point
            var act = 0.0
            var mag = 0.0
            var normSq = 0.0
            for (k in row.columns.indices) {
                val col = row.columns[k]
                val a = row.coefficients[k]
                val v = cur[col]
                if (!v.isFinite()) {
                    normSq = 0.0
                    break
                }
                act += a * v
                mag += abs(a * v)
                if (graph.columns[col].kind == BnbColumnKind.REAL) normSq += a * a
            }
            if (normSq <= 0.0) continue
            val effAbs = row.effectiveRowAbsTolAt(cur)
            val target = when {
                row.upper.isFinite() && !row.strictUpper -> {
                    val slack = maxOf(effAbs, row.rowRelTol * maxOf(abs(row.upper), mag))
                    val allowed = row.upper + slackFactor * slack
                    if (act > allowed) allowed else null
                }
                else -> null
            } ?: when {
                row.lower.isFinite() && !row.strictLower -> {
                    val slack = maxOf(effAbs, row.rowRelTol * maxOf(abs(row.lower), mag))
                    val allowed = row.lower - slackFactor * slack
                    if (act < allowed) allowed else null
                }
                else -> null
            } ?: continue
            val step = (target - act) / normSq
            val out = copy ?: point.copyOf().also { copy = it }
            for (k in row.columns.indices) {
                val col = row.columns[k]
                if (graph.columns[col].kind != BnbColumnKind.REAL) continue
                val spec = graph.columns[col]
                val lo = maxOf(nodeBoxes[col].lower, spec.exactLower?.toInwardLowerDouble() ?: Double.NEGATIVE_INFINITY)
                val hi = minOf(nodeBoxes[col].upper, spec.exactUpper?.toInwardUpperDouble() ?: Double.POSITIVE_INFINITY)
                val next = (out[col] + step * row.coefficients[k]).coerceIn(lo, hi)
                if (next != out[col]) {
                    out[col] = next
                    anyChanged = true
                }
            }
        }
        return if (anyChanged) copy else null
    }

    private fun buildNarrowBandCenteredPoint(primal: DoubleArray): DoubleArray? {
        if (!numericalMode) return null
        val bandTol = spatialNarrowBandTolerance(config.feasibilityTolerance)
        var changed = false
        val out = primal.copyOf(graph.numColumns)
        for (c in 0 until graph.numColumns) {
            if (graph.columns[c].kind != BnbColumnKind.REAL) continue
            val box = nodeBoxes[c]
            if (!box.isBounded) continue
            val scale = maxOf(1.0, abs(box.lower), abs(box.upper))
            if (box.width > 0.0 && box.width <= bandTol * scale) {
                val mid = box.midpoint()
                if (mid.isFinite() && mid != out[c]) {
                    out[c] = mid
                    changed = true
                }
            }
        }
        return if (changed) out else null
    }

    private fun centeredMatchesObjective(centered: DoubleArray, primal: DoubleArray): Boolean {
        val obj = graph.objective ?: return true
        val cVal = obj.evaluateNumerical(centered)
        val pVal = obj.evaluateNumerical(primal)
        return cVal.isFinite() && pVal.isFinite() &&
            cVal <= pVal + SPATIAL_CENTERED_OBJECTIVE_TOL * maxOf(1.0, abs(pVal))
    }

    fun roundDiscreteAndRepair(primal: DoubleArray, stop: ExecutionControl): DoubleArray? {
        val rounded = primal.copyOf(graph.numColumns)
        for (c in 0 until graph.numColumns) {
            val spec = graph.columns[c]
            if (spec.kind == BnbColumnKind.REAL) continue
            val v = rounded[c]
            if (!v.isFinite()) return null
            val r = round(v).coerceIn(nodeBoxes[c].lower, nodeBoxes[c].upper)
            if (abs(r - round(r)) > config.integralityTolerance) return null
            rounded[c] = r
        }
        return graph.repairForwardNumerical(rounded, stop)
    }

    data class DiscreteFractionalInfo(val allIntegral: Boolean, val maxFractionality: Double)

    fun inspectDiscreteFractionality(primal: DoubleArray): DiscreteFractionalInfo {
        if (primal.size < graph.numColumns) {
            val hasUnfixedDiscrete = (0 until graph.numColumns).any { c ->
                graph.columns[c].kind != BnbColumnKind.REAL &&
                    (!nodeBoxes[c].isBounded || nodeBoxes[c].upper - nodeBoxes[c].lower > config.integralityTolerance)
            }
            return DiscreteFractionalInfo(!hasUnfixedDiscrete, if (hasUnfixedDiscrete) 0.5 else 0.0)
        }
        var maxFrac = 0.0
        for (c in 0 until graph.numColumns) {
            if (graph.columns[c].kind == BnbColumnKind.REAL) continue
            val v = primal[c]
            if (!v.isFinite()) return DiscreteFractionalInfo(false, 0.5)
            val dist = abs(v - round(v))
            if (dist > maxFrac) maxFrac = dist
        }
        return DiscreteFractionalInfo(maxFrac <= config.integralityTolerance, maxFrac)
    }

    fun boxMidpointPrimal(): DoubleArray = DoubleArray(graph.numColumns) { col ->
        val box = nodeBoxes[col]
        when {
            box.isBounded -> box.midpoint()
            box.lower.isFinite() -> box.lower
            box.upper.isFinite() -> box.upper
            else -> 0.0
        }
    }

    private fun clampRealBounds(point: DoubleArray, nominal: Boolean): DoubleArray? {
        var copy: DoubleArray? = null
        val limit = minOf(point.size, graph.numColumns)
        for (c in 0 until limit) {
            val col = graph.columns[c]
            if (col.kind != BnbColumnKind.REAL) continue
            val v = point[c]
            if (!v.isFinite()) continue
            val lo = if (nominal) col.lower
            else (col.exactLower?.toInwardLowerDouble() ?: Double.NEGATIVE_INFINITY)
            val hi = if (nominal) col.upper
            else (col.exactUpper?.toInwardUpperDouble() ?: Double.POSITIVE_INFINITY)
            val clamped = v.coerceIn(lo, hi)
            if (clamped != v) {
                if (copy == null) copy = point.copyOf()
                copy[c] = clamped
            }
        }
        return copy
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun repairInverseNumerical(point: DoubleArray, stop: ExecutionControl): DoubleArray? {
        if (graph.ops.isEmpty() || point.size < graph.numColumns) return null
        var copy: DoubleArray? = null
        val cur = point.copyOf(graph.numColumns)
        for (op in graph.ops) {
            if (stop()) break
            val y = cur[op.result]
            if (!y.isFinite()) continue
            val argPoints = List(op.arguments.size) { k ->
                val v = cur[op.arguments[k]]
                if (v.isFinite()) RealBox.point(v) else nodeBoxes[op.arguments[k]]
            }
            val fwd = NonlinearFunctionTable.forwardNumerical(op.operator, argPoints) { stop.charge(1L) }
            val viol = when {
                fwd.isEmpty -> Double.POSITIVE_INFINITY
                y < fwd.lower -> fwd.lower - y
                y > fwd.upper -> y - fwd.upper
                else -> 0.0
            }
            if (viol <= 0.0) continue
            val targetImg = RealBox.point(y)
            for (k in op.arguments.indices) {
                val argCol = op.arguments[k]
                if (graph.columns[argCol].kind != BnbColumnKind.REAL) continue
                val box = nodeBoxes[argCol]
                if (box.isPoint) continue
                val probeArgs = List(op.arguments.size) { j ->
                    if (j == k) box else argPoints[j]
                }
                val bwd = NonlinearFunctionTable.backwardNumerical(op.operator, probeArgs, targetImg) {
                    stop.charge(1L)
                } ?: continue
                val candBox = bwd[k].intersect(box)
                if (candBox.isEmpty) continue
                val v = cur[argCol]
                val next = when {
                    candBox.isBounded -> if (v.isFinite()) {
                        v.coerceIn(candBox.lower, candBox.upper)
                    } else {
                        candBox.midpoint()
                    }
                    candBox.lower.isFinite() -> maxOf(candBox.lower, if (v.isFinite()) v else candBox.lower)
                    candBox.upper.isFinite() -> minOf(candBox.upper, if (v.isFinite()) v else candBox.upper)
                    else -> continue
                }
                if (next.isFinite() && next != v) {
                    cur[argCol] = next
                    if (copy == null) copy = cur
                    break
                }
            }
        }
        return copy
    }

    private fun residualBandAbsTol(op: SpatialOpNode, point: DoubleArray): Double {
        if (op.quotientDivisorArg < 0) return config.operatorResidualAbsTol
        val divMag = abs(point.getOrElse(op.quotientDivisorColumn) { Double.NaN })
        return when {
            !divMag.isFinite() -> Double.NaN
            op.isQuotientProduct -> when {
                divMag == 0.0 -> Double.NaN
                divMag > 1.0 -> config.operatorResidualAbsTol / divMag
                else -> config.operatorResidualAbsTol
            }
            divMag < 1.0 -> config.operatorResidualAbsTol * divMag
            else -> config.operatorResidualAbsTol
        }
    }

    private fun pullOperatorsIntoResidualBand(point: DoubleArray, repaired: DoubleArray): DoubleArray? {
        if (config.operatorResidualAbsTol <= 0.0 && config.operatorResidualRelTol <= 0.0) return null
        var copy: DoubleArray? = null
        for (op in graph.ops) {
            if (!op.readsSlack) continue
            val targetCol = if (op.isQuotientProduct) op.quotientResultColumn else op.result
            val absTol = residualBandAbsTol(op, point)
            if (!absTol.isFinite() || targetCol >= point.size || targetCol >= repaired.size) continue
            val v = point[targetCol]
            val f = repaired[targetCol]
            if (!v.isFinite() || !f.isFinite()) continue
            val tol = maxOf(absTol, config.operatorResidualRelTol * (abs(v) + abs(f)))
            val safeTol = tol * 0.95
            val diff = v - f
            if (abs(diff) > safeTol) {
                val pulled = f + if (diff > 0.0) safeTol else -safeTol
                val col = graph.columns[targetCol]
                val lo = col.exactLower?.toInwardLowerDouble() ?: Double.NEGATIVE_INFINITY
                val hi = col.exactUpper?.toInwardUpperDouble() ?: Double.POSITIVE_INFINITY
                val bounded = pulled.coerceIn(lo, hi)
                if (bounded != v) {
                    if (copy == null) copy = point.copyOf()
                    copy[targetCol] = bounded
                }
            }
        }
        return copy
    }
}
