package com.eignex.klause.bnb.linear

import com.eignex.klause.bnb.BnbBoundChange
import com.eignex.klause.bnb.BnbBranch
import com.eignex.klause.bnb.BnbBranchChild
import com.eignex.klause.bnb.BnbBranchSource
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbIncumbentCheck
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.ReducedCostFixing
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.BnbProbeResult
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.exactRow
import com.eignex.klause.lp.optimization.NumericalLinearLp
import com.eignex.klause.lp.optimization.NumericalLinearLpResult
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.exactly
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.objective.gapAllowance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.round

internal sealed interface NumericalLinearStep {
    data object Closed : NumericalLinearStep
    data class Split(val coordinate: SourceCoordinate, val threshold: BigFraction) : NumericalLinearStep
    data class Stopped(val reason: TerminationReason) : NumericalLinearStep
}

internal enum class NumericalDiveDirection {
    NEAREST,
    UP,
    DOWN,
}

internal enum class NumericalRepairExit {
    PREPARE_DECLINED,
    LP_INFEASIBLE,
    LP_STOPPED,
    SPLIT_STOPPED,
    SAMPLE_DECLINED,
    CUTOFF_DOMINATED,
    BUDGET_PAUSED,
    BAND_FAILED,
}

internal sealed interface NumericalRepairStep {
    data object Paused : NumericalRepairStep
    data class Finished(val exit: NumericalRepairExit) : NumericalRepairStep
    data class RelaxedPoint(val point: DoubleArray) : NumericalRepairStep
    data class Branch(val coordinate: SourceCoordinate, val threshold: BigFraction,
        val upperFirst: Boolean) : NumericalRepairStep
    data class FixedPose(val sample: Sample, val fromInfeasible: Boolean = false) : NumericalRepairStep
    data class Witness(val sample: Sample) : NumericalRepairStep
}

internal class NumericalLinearWitness(val sample: Sample, val value: BigFraction)

internal class NumericalLinearRecession(val witness: NumericalLinearWitness, val direction: List<BigFraction>)

// Numerical node receipts never enter the exact source-proof journal.
internal class NumericalLinearSearch(
    private val source: NumericalLinearModel,
    private val budget: SourceLpBudget,
    private val tolerance: OptimalityTolerance?,
    private val accept: (Sample, ExecutionControl) -> Boolean,
    private val checkRay: (Sample, List<BigFraction>, ExecutionControl) -> Boolean,
    private val publish: (Sample, BigFraction) -> Unit,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
) : AutoCloseable {
    private val lp = NumericalLinearLp(source.columns, source.costs, budget)
    private val heuristics = NumericalLinearHeuristics(
        source = source,
        lp = lp,
        feasibilityTolerance = budget.context.feasibilityTolerance,
        tuning = LpPrimalTuning.DEFAULT,
    )
    private var heuristicAttempts = 0L
    private val objective = source.context.scope.objective != null
    private var region: Region? = null
    private var lowestRetiredBound: BigFraction? = null
    private var retiredWithoutBound = false
    private var repairFrame: RepairFrame? = null
    private var lastUnboundedMarginPoint: DoubleArray? = null
    var best: Pair<Sample, BigFraction>? = null
        private set
    var unbounded: NumericalLinearRecession? = null
        private set
    var stopReason: TerminationReason? = null
        private set

    private class Region(
        val booleans: Map<Int, Boolean>,
        val rows: List<ExactRationalInequality>,
        val rowExponents: IntArray,
        val adjacency: LinearFbbtAdjacency?,
    ) {
        var rootFbbtSeed: LinearFbbtSeed? = null
        var rootFbbtInfeasible: Boolean = false
    }

    private class RepairFrame(
        val condition: SourceCondition,
        val box: BranchBox,
        val rows: List<ExactRationalInequality>,
    ) {
        var relaxed: NumericalRepairStep.RelaxedPoint? = null
            private set

        fun relax(point: DoubleArray) = NumericalRepairStep.RelaxedPoint(point).also { relaxed = it }
    }

    val satisfactionComplete: Boolean get() = !objective && best != null
    val hasUnresolvedLeaves: Boolean get() = retiredWithoutBound || lowestRetiredBound != null
    val preparations: Long get() = lp.preparations
    val reuses: Long get() = lp.reuses
    val rootCutRounds: Int get() = lp.rootCutRounds
    val rootCutsAdded: Int get() = lp.rootCutsAdded
    val numColumns: Int get() = source.columns.size

    fun columnKind(column: Int): BnbColumnKind =
        if (column < source.problem.numRealVars) BnbColumnKind.REAL else BnbColumnKind.INTEGER

    fun coordinateForColumn(column: Int): SourceCoordinate =
        source.coordinate(column - source.problem.numRealVars)

    fun columnLower(condition: SourceCondition, column: Int): Double {
        if (column >= source.problem.numRealVars) {
            val id = column - source.problem.numRealVars
            source.integerLower(id, condition)?.let { return it.toDouble() }
        }
        return source.columns[column].bounds.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY
    }

    fun columnUpper(condition: SourceCondition, column: Int): Double {
        if (column >= source.problem.numRealVars) {
            val id = column - source.problem.numRealVars
            source.integerUpper(id, condition)?.let { return it.toDouble() }
        }
        return source.columns[column].bounds.upper?.number?.approximation ?: Double.POSITIVE_INFINITY
    }

    fun recordBoundClosure(bound: BigFraction?) {
        if (bound == null) {
            retiredWithoutBound = true
        } else if (lowestRetiredBound?.let { bound < it } != false) {
            lowestRetiredBound = bound
        }
    }

    fun closesGap(incumbent: BigFraction, bound: BigFraction): Boolean =
        closes(bound, incumbent)

    internal class NodeLpContext(
        val box: BranchBox,
        val rows: List<ExactRationalInequality>,
        val offset: BigFraction,
        val solved: NumericalLinearLpResult,
        var exactBound: BigFraction? = null,
    )

    fun isBoxEmpty(condition: SourceCondition, stop: ExecutionControl): Boolean? {
        if (source.hasInvalidChoice(condition)) return true
        val box = box(condition, stop) ?: return null
        return box.empty
    }

    internal class ReducedCostFixingOutcome(
        val infeasible: Boolean = false,
        val condition: SourceCondition? = null,
        val boundChanges: List<BnbBoundChange> = emptyList(),
    )

    fun solveNodeForBnb(
        condition: SourceCondition,
        warm: Basis?,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (source.hasInvalidChoice(condition)) return BnbNodeLpResult.Infeasible(exactCertified = false)
        val rawBox = box(condition, stop) ?: return bnbDeclined()
        if (rawBox.empty) return BnbNodeLpResult.Infeasible(exactCertified = false)
        val activeRegion = regionFor(condition, stop) ?: return bnbDeclined()
        if (activeRegion.rootFbbtInfeasible) return BnbNodeLpResult.Infeasible(exactCertified = false)
        val rows = activeRegion.rows
        val sourcePolicy = source.problem.semantics.effective.feasibilityTolerance
        val fbbtAbsTol = maxOf(
            budget.context.feasibilityTolerance,
            sourcePolicy?.absolute?.toDouble() ?: 0.0,
        )
        val fbbtRelTol = sourcePolicy?.relative?.toDouble() ?: 0.0
        val isRegionRoot = condition.lower.isEmpty() && condition.upper.isEmpty()
        val fbbt = if (activeRegion.adjacency != null) {
            propagateLinearFbbt(
                rows = rows,
                numRealVars = source.problem.numRealVars,
                numIntVars = source.problem.numIntVars,
                columns = source.columns,
                intLower = rawBox.lower,
                intUpper = rawBox.upper,
                absTolerance = fbbtAbsTol,
                relTolerance = fbbtRelTol,
                rowExponents = activeRegion.rowExponents,
                adjacency = activeRegion.adjacency,
                seed = activeRegion.rootFbbtSeed,
                captureSeed = isRegionRoot && activeRegion.rootFbbtSeed?.complete != true,
                maxPasses = budget.lpTuning.fbbtMaxPasses,
                workBudget = budget.funding?.availableWork ?: Long.MAX_VALUE,
                onWork = { units -> budget.observe(floatWork = units) },
                reserveAllocation = { bytes -> budget.funding?.reserveAllocation(bytes) ?: true },
                stop = stop,
            )
        } else {
            NumericalFbbtResult.Tightened(rawBox.lower, rawBox.upper, 0)
        }
        val box = when (fbbt) {
            NumericalFbbtResult.Infeasible -> {
                if (isRegionRoot) activeRegion.rootFbbtInfeasible = true
                return BnbNodeLpResult.Infeasible(exactCertified = false)
            }
            is NumericalFbbtResult.Tightened -> {
                if (isRegionRoot && fbbt.seed != null) activeRegion.rootFbbtSeed = fbbt.seed
                if (fbbt.tightenedCount == 0) {
                    rawBox
                } else {
                    boxFromBounds(fbbt.intLower, fbbt.intUpper, stop) ?: return bnbDeclined()
                }
            }
        }
        if (box.empty) return BnbNodeLpResult.Infeasible(exactCertified = false)
        for (global in source.distinct) {
            when (global.rejects(condition.bools, box, stop)) {
                true -> return BnbNodeLpResult.Infeasible(exactCertified = false)
                null -> return bnbDeclined()
                false -> Unit
            }
        }
        val offset = booleanObjectiveOffset(condition)
        val solved = lp.solve(rows, box.sides, stop, warm = warm)
        if (solved is NumericalLinearLpResult.Unbounded && rows.any { it.strict } &&
            !satisfiesStrictRows(rows, solved.point, condition, box, stop)
        ) {
            return resolveStrictUnbounded(box, rows, offset, solved, stop)
        }
        return toBnbLpResult(solved, box, rows, offset)
    }

    private fun satisfiesStrictRows(
        rows: List<ExactRationalInequality>,
        point: DoubleArray,
        condition: SourceCondition,
        box: BranchBox,
        stop: ExecutionControl,
    ): Boolean {
        val proposal = sample(point, condition, box) ?: return false
        return !stop() && checksStrictRows(rows, proposal, stop)
    }

    private fun resolveStrictUnbounded(
        box: BranchBox,
        rows: List<ExactRationalInequality>,
        offset: BigFraction,
        solved: NumericalLinearLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbNodeLpResult = when (val margin = lp.margin(rows, box.sides, stop)) {
        NumericalLinearLpResult.Infeasible -> BnbNodeLpResult.Infeasible(exactCertified = false)
        NumericalLinearLpResult.Paused -> BnbNodeLpResult.Indeterminate(paused = true)
        is NumericalLinearLpResult.Stopped -> toBnbLpResult(margin, box, rows, offset)
        is NumericalLinearLpResult.Unbounded -> toBnbLpResult(solved, box, rows, offset)
        is NumericalLinearLpResult.Optimal -> {
            if (margin.bound >= 0.0) {
                BnbNodeLpResult.Infeasible(exactCertified = false)
            } else {
                val interiorPoint = margin.point.copyOf(source.columns.size)
                lastUnboundedMarginPoint = interiorPoint
                BnbNodeLpResult.Unbounded(
                    interiorPoint,
                    solved.direction,
                    solved.iterations + margin.iterations,
                )
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    fun applyReducedCostFixingForBnb(
        condition: SourceCondition,
        result: BnbNodeLpResult.Optimal,
        cutoff: Double,
        stop: ExecutionControl,
    ): ReducedCostFixingOutcome {
        if (!objective || !cutoff.isFinite() || stop()) return ReducedCostFixingOutcome()
        val ctx = result.exactEvidence as? NodeLpContext ?: return ReducedCostFixingOutcome()
        val nReal = source.problem.numRealVars
        val nInt = source.problem.numIntVars
        if (nInt == 0 || result.duals.isEmpty()) return ReducedCostFixingOutcome()
        val (workingModel, cert) = lp.floatReducedCostCertificate(ctx.rows, result.duals, stop)
            ?: return ReducedCostFixingOutcome()
        val fixing = ReducedCostFixing.of(
            workingModel, cert, cutoff, budget.context.feasibilityTolerance, ctx.offset.toDouble(),
        ) ?: return ReducedCostFixingOutcome()
        if (fixing.infeasible) return ReducedCostFixingOutcome(infeasible = true)

        var updated = condition
        val changes = ArrayList<BnbBoundChange>()
        val lpAssertions = ArrayList<LpBoundAssertion>()
        for (id in 0 until nInt) {
            if (stop()) break
            val col = nReal + id
            if (col >= workingModel.n) continue
            fixing.onIntegerBound(col, moveCap = Long.MAX_VALUE.toDouble() / 2.0) { upper, bound ->
                val curLo = ctx.box.lower[id]?.numeratorLongOrNull()
                val curHi = ctx.box.upper[id]?.numeratorLongOrNull()
                val empty = if (upper) curLo != null && bound < curLo else curHi != null && bound > curHi
                if (empty) return ReducedCostFixingOutcome(infeasible = true)
                val tighter = if (upper) curHi == null || bound < curHi else curLo == null || bound > curLo
                if (tighter) {
                    val exact = ExactLpNumber.of(bound)
                    updated = updated.bound(source.coordinate(id), exact.value, upper)
                    changes.add(BnbBoundChange(col, upper, exact))
                    lpAssertions.add(LpBoundAssertion(col, upper, ExactLpSide(exact), 0L, 1))
                }
            }
        }
        if (changes.isEmpty()) return ReducedCostFixingOutcome()
        if (lp.assertNodeBounds(ctx.rows, lpAssertions, stop) is LpBoundBatchResult.Conflict) {
            return ReducedCostFixingOutcome(infeasible = true)
        }
        return ReducedCostFixingOutcome(infeasible = false, condition = updated, boundChanges = changes)
    }

    fun separateRootCutsForBnb(
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult = recut(initial) { rows, optimum -> lp.separateRootCuts(rows, optimum, stop) }

    fun separateNodeCutsForBnb(
        initial: BnbNodeLpResult.Optimal,
        maxCuts: Int,
        stop: ExecutionControl,
    ): BnbNodeLpResult = recut(initial) { rows, optimum -> lp.separateNodeCuts(rows, optimum, maxCuts, stop) }

    private inline fun recut(
        initial: BnbNodeLpResult.Optimal,
        separate: (List<ExactRationalInequality>, NumericalLinearLpResult.Optimal) -> NumericalLinearLpResult,
    ): BnbNodeLpResult {
        val ctx = initial.exactEvidence as? NodeLpContext ?: return initial
        val opt = ctx.solved as? NumericalLinearLpResult.Optimal ?: return initial
        val next = separate(ctx.rows, opt)
        return if (next === opt) initial else toBnbLpResult(next, ctx.box, ctx.rows, ctx.offset)
    }

    fun probeColumnForBnb(
        result: BnbNodeLpResult.Optimal,
        column: Int,
        floorValue: Long,
        iterationLimit: Int,
        stop: ExecutionControl,
    ): BnbProbeResult? {
        val ctx = result.exactEvidence as? NodeLpContext ?: return null
        val probe = lp.probeColumn(ctx.rows, column, floorValue, result.basis, iterationLimit, stop) ?: return null
        val offsetDouble = ctx.offset.toDouble()
        if (!offsetDouble.isFinite() || offsetDouble == 0.0) return probe
        return BnbProbeResult(
            down = probe.down.copy(objective = probe.down.objective?.plus(offsetDouble)),
            up = probe.up.copy(objective = probe.up.objective?.plus(offsetDouble)),
        )
    }

    @Suppress("ReturnCount")
    fun checkPrimalForBnb(
        depth: Int,
        condition: SourceCondition,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        val ctx =
            result.exactEvidence as? NodeLpContext
                ?: return BnbIncumbentCheck.Indeterminate(TerminationReason.RepresentationDeclined)
        val point = result.primal
        val witness = offer(point, condition, ctx.box, ctx.rows, stop)
        val hole = holeBranch(condition, point, ctx.box)
        val fractional = hasFractionalInteger(point, ctx.box)
        if (witness != null) {
            return feasibleLeafCheck(ctx, witness, fractional, hole)
        }
        // Check if any integer column sits in a domain hole (primal is integer-valued, but excluded by holes).
        hole?.let { return BnbIncumbentCheck.NeedsBranching(it) }
        // If fractional integer columns exist, try float-only primal heuristics on cadence, then branch.
        if (fractional) {
            val runHeuristics = !stop() && (
                depth <= bnbTuning.roundingHeuristicFullDepth ||
                    heuristicAttempts++ % bnbTuning.roundingHeuristicCadence == 0L
                )
            if (runHeuristics) {
                val found = heuristics.runNodeHeuristics(depth, condition, ctx, point, best, stop, ::offer)
                if (found != null) return feasible(found, BnbIncumbentCheck.NeedsBranching(null))
            }
            return BnbIncumbentCheck.NeedsBranching(null)
        }
        if (stop()) return BnbIncumbentCheck.Indeterminate(TerminationReason.Cancelled)
        distinctSplit(point, condition, ctx.box, stop)?.let {
            return BnbIncumbentCheck.NeedsBranching(splitToBnbBranch(condition, it))
        }
        // Integral point did not satisfy strict rows or boundary tolerance: consult interior.
        val bound = result.exactBound
        if (ctx.rows.any { it.strict }) {
            checkInterior(ctx.rows, ctx, condition, bound, stop)?.let { return it }
        }
        // Check if an incumbent was accepted during interior recovery.
        standingSatisfaction()?.let { return it }
        // Integral node could not produce a valid witness -> retire with bound.
        recordBoundClosure(bound)
        return BnbIncumbentCheck.Infeasible
    }

    private fun feasibleLeafCheck(
        ctx: NodeLpContext,
        witness: NumericalLinearWitness,
        fractional: Boolean,
        hole: BnbBranch?,
    ): BnbIncumbentCheck.Feasible {
        val attainedLeaf = !fractional && hole == null
        // When the LP optimum is already integral and in-domain, exact linearValue matches the unrounded vertex;
        // aligning exactBound avoids a binary64 summation rounding ULP blocking closure under zero gap tolerance.
        val existingBound = ctx.exactBound
        if (attainedLeaf && objective && (existingBound == null || existingBound < witness.value)) {
            ctx.exactBound = witness.value
        }
        return feasible(witness, if (attainedLeaf) null else BnbIncumbentCheck.NeedsBranching(hole))
    }

    // `witness` closes its leaf when nothing is left to follow up on.
    private fun feasible(
        witness: NumericalLinearWitness,
        followUp: BnbIncumbentCheck.NeedsBranching?,
    ): BnbIncumbentCheck.Feasible = BnbIncumbentCheck.Feasible(
        objective = if (objective) witness.value.toDouble() else 0.0,
        exactObjective = if (objective) witness.value else BigFraction.ZERO,
        witness = witness.sample,
        canCloseLeaf = followUp == null,
        followUp = followUp,
    )

    private fun standingSatisfaction(): BnbIncumbentCheck? =
        best?.takeIf { !objective }?.let { BnbIncumbentCheck.Feasible(0.0, BigFraction.ZERO, it.first) }

    // The verdict an interior search over [rows] settles, or null when it settles nothing.
    private fun checkInterior(
        rows: List<ExactRationalInequality>,
        ctx: NodeLpContext,
        condition: SourceCondition,
        bound: BigFraction?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck? =
        when (val step = interior(rows, ctx.solved, condition, ctx.box, bound, stop)) {
            NumericalLinearStep.Closed -> standingSatisfaction() ?: BnbIncumbentCheck.Infeasible
            is NumericalLinearStep.Split -> BnbIncumbentCheck.NeedsBranching(splitToBnbBranch(condition, step))
            is NumericalLinearStep.Stopped -> {
                stopReason = step.reason
                BnbIncumbentCheck.Indeterminate(step.reason)
            }
            null -> null
        }

    fun confirmUnboundedForBnb(
        condition: SourceCondition,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): Any? {
        val box = box(condition, stop) ?: return null
        val rows = rows(condition, stop) ?: return null
        confirmUnboundedPoint(result.primal, result.direction, condition, box, rows, stop)?.let { return it }
        if (result.primal !== lastUnboundedMarginPoint && rows.any { it.strict } && !stop()) {
            val margin = lp.margin(rows, box.sides, stop)
            if (margin is NumericalLinearLpResult.Optimal && margin.bound < 0.0) {
                return confirmUnboundedPoint(margin.point, result.direction, condition, box, rows, stop)
            }
        }
        return null
    }

    private fun confirmUnboundedPoint(
        point: DoubleArray,
        direction: DoubleArray,
        condition: SourceCondition,
        box: BranchBox,
        rows: List<ExactRationalInequality>,
        stop: ExecutionControl,
    ): Any? {
        val witness = offer(point, condition, box, rows, stop)
        if (witness != null) {
            if (satisfactionComplete) return witness.sample
            if (confirmRay(witness, direction, stop)) return unbounded
        }
        if (source.distinct.isEmpty() || stop()) return null
        val base = witness?.sample ?: sample(point, condition, box) ?: return null
        var shift = 0.0
        for (global in source.distinct) {
            val distance = global.shift(base, direction, source.problem.numRealVars, stop) ?: return null
            shift = maxOf(shift, distance)
        }
        if (shift == 0.0) return null
        val shifted = DoubleArray(point.size) { point[it] + shift * direction[it] }
        if (shifted.any { !it.isFinite() }) return null
        val moved = offer(shifted, condition, box, rows, stop) ?: return null
        if (satisfactionComplete) return moved.sample
        return if (confirmRay(moved, direction, stop)) unbounded else null
    }

    // A ray starts at an integral point, so a fractional vertex of an unbounded relaxation is split until one appears.
    fun splitUnboundedForBnb(
        condition: SourceCondition,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? {
        val box = box(condition, stop) ?: return null
        val step = split(result.primal, condition, box, stop) as? NumericalLinearStep.Split ?: return null
        return splitToBnbBranch(condition, step)
    }

    private fun booleanObjectiveOffset(condition: SourceCondition): BigFraction =
        source.context.objective.entries.fold(source.constant) { sum, (coordinate, weight) ->
            if (coordinate.kind == SourceCoordinate.Kind.Boolean && condition.bools.getValue(coordinate.id)) {
                sum + weight
            } else sum
        }

    private fun toBnbLpResult(
        solved: NumericalLinearLpResult,
        box: BranchBox,
        rows: List<ExactRationalInequality>,
        offset: BigFraction,
    ): BnbNodeLpResult = when (solved) {
        NumericalLinearLpResult.Infeasible -> BnbNodeLpResult.Infeasible(exactCertified = false)
        NumericalLinearLpResult.Paused -> BnbNodeLpResult.Indeterminate(paused = true)
        is NumericalLinearLpResult.Stopped -> {
            val reason = stopped(solved).reason
            stopReason = reason
            BnbNodeLpResult.Indeterminate(reason = reason)
        }
        is NumericalLinearLpResult.Unbounded ->
            BnbNodeLpResult.Unbounded(solved.point, solved.direction, solved.iterations)
        is NumericalLinearLpResult.Optimal -> {
            val exactBound = if (objective) {
                (BigFraction.ofDouble(solved.bound) ?: return bnbDeclined()) + offset
            } else {
                BigFraction.ZERO
            }
            val boundDouble = if (objective) exactBound.toDouble() else 0.0
            BnbNodeLpResult.Optimal(
                objective = boundDouble,
                certifiedBound = boundDouble,
                exactBound = exactBound,
                primal = solved.point,
                duals = solved.duals,
                basis = solved.basis,
                iterations = solved.iterations,
                exactEvidence = NodeLpContext(box, rows, offset, solved, exactBound),
            )
        }
    }

    private fun bnbDeclined(): BnbNodeLpResult.Indeterminate {
        stopReason = TerminationReason.RepresentationDeclined
        return BnbNodeLpResult.Indeterminate(reason = TerminationReason.RepresentationDeclined)
    }

    private fun hasFractionalInteger(point: DoubleArray, box: BranchBox): Boolean {
        val model = source.problem
        for (id in 0 until model.numIntVars) {
            val value = point[model.numRealVars + id]
            val fl = floor(value)
            if (value == fl) continue
            val threshold = BigFraction.ofDouble(fl) ?: continue
            if (!box.splitsAt(id, threshold)) continue
            return true
        }
        return false
    }

    private fun holeBranch(condition: SourceCondition, point: DoubleArray, box: BranchBox): BnbBranch? {
        val model = source.problem
        for (id in 0 until model.numIntVars) {
            val domain = model.intDomainOrNull(id) ?: continue
            if (domain.holeCount == 0L) continue
            val value = point[model.numRealVars + id]
            if (value != floor(value)) continue
            val threshold = BigFraction.ofDouble(value) ?: continue
            val thresholdLong = threshold.numeratorLongOrNull() ?: continue
            if (thresholdLong in domain) continue
            if (!box.splitsAt(id, threshold)) continue
            return splitToBnbBranch(condition, NumericalLinearStep.Split(source.coordinate(id), threshold))
        }
        return null
    }

    private fun splitToBnbBranch(condition: SourceCondition, step: NumericalLinearStep.Split): BnbBranch {
        val col = source.problem.numRealVars + step.coordinate.id
        val downCond = condition.bound(step.coordinate, step.threshold, upper = true)
        val upCond = condition.bound(step.coordinate, step.threshold + BigFraction.ONE, upper = false)
        return BnbBranch(
            children = listOf(
                BnbBranchChild(
                    boundChanges = listOf(BnbBoundChange(col, upper = true, ExactLpNumber.of(step.threshold))),
                    adapterState = downCond,
                    preferred = true,
                ),
                BnbBranchChild(
                    boundChanges = listOf(BnbBoundChange(col, upper = false, ExactLpNumber.of(
                        step.threshold + BigFraction.ONE))),
                    adapterState = upCond,
                    preferred = false,
                ),
            ),
            source = BnbBranchSource.ADAPTER,
            column = col,
        )
    }

    fun covers(value: BigFraction): Boolean = !retiredWithoutBound && closes(lowestRetiredBound, value)

    fun gapBound(value: BigFraction): BigFraction? =
        lowestRetiredBound?.takeIf { it < value && tolerance.closesDeclaredGap(value, it, ObjectiveSense.MINIMIZE) }

    private fun closes(bound: BigFraction?, value: BigFraction): Boolean =
        bound != null && (bound >= value || tolerance.closesDeclaredGap(value, bound, ObjectiveSense.MINIMIZE))

    private fun retire(bound: BigFraction?): NumericalLinearStep {
        recordBoundClosure(bound)
        return NumericalLinearStep.Closed
    }

    fun rejectsBooleanPrefix(condition: SourceCondition, stop: ExecutionControl): Boolean? =
        source.rejectsBooleanPrefix(condition, stop)

    private fun regionFor(
        condition: SourceCondition,
        stop: ExecutionControl,
    ): Region? =
        region?.takeIf { it.booleans == condition.bools }
            ?: source.rowsWithExponents(condition, stop)?.let { (r, exp) ->
                val totalCols = source.problem.numRealVars + source.problem.numIntVars
                val adj = LinearFbbtAdjacency.build(r, totalCols) { bytes ->
                    budget.funding?.reserveAllocation(bytes) ?: true
                }
                Region(condition.bools, r, exp, adj).also { region = it }
            }

    private fun rows(
        condition: SourceCondition,
        stop: ExecutionControl,
    ): List<ExactRationalInequality>? = regionFor(condition, stop)?.rows

    fun repairPoint(
        condition: SourceCondition,
        lifetime: ExecutionControl,
        slice: ExecutionControl,
        quantum: Long,
        largerPreparationOfferPossible: Boolean,
    ): NumericalRepairStep {
        val frame = repairFrame(condition, lifetime, slice)
            ?: return pausedOrFinished(slice, lifetime, NumericalRepairExit.PREPARE_DECLINED)
        return relaxedPoint(frame, lifetime, quantum, largerPreparationOfferPossible, pointOnly = true)
    }

    private fun repairFrame(
        condition: SourceCondition,
        lifetime: ExecutionControl,
        slice: ExecutionControl,
    ): RepairFrame? = repairFrame?.takeIf { it.condition === condition }
        ?: prepareRepair(condition, lifetime or slice)?.also { repairFrame = it }

    fun repair(
        condition: SourceCondition,
        lifetime: ExecutionControl,
        slice: ExecutionControl,
        quantum: Long,
        largerPreparationOfferPossible: Boolean,
        cutoff: BigFraction?,
        diveDirection: NumericalDiveDirection = NumericalDiveDirection.NEAREST,
    ): NumericalRepairStep {
        val checking = lifetime or slice
        val frame = repairFrame(condition, lifetime, slice)
            ?: return pausedOrFinished(slice, lifetime, NumericalRepairExit.PREPARE_DECLINED)
        val solved = relaxedPoint(frame, lifetime, quantum, largerPreparationOfferPossible, pointOnly = false)
        val point = (solved as? NumericalRepairStep.RelaxedPoint)?.point ?: return solved
        if (checking()) return NumericalRepairStep.Paused
        repairSplit(point, frame.box, diveDirection)?.let { return it }
        source.openGuard(point, frame.box.lower, frame.box.upper)?.let {
            return NumericalRepairStep.Branch(source.coordinate(it.integer), BigFraction.ZERO, upperFirst = it.value)
        }
        val sample = sample(point, condition, frame.box)
            ?: return NumericalRepairStep.Finished(NumericalRepairExit.SAMPLE_DECLINED)
        distinctSplit(sample, frame.box, checking)?.let {
            return NumericalRepairStep.Branch(it.coordinate, it.threshold, upperFirst = false)
        }
        val value = source.context.linearValue(sample, checking)
        val freshOfferPossible =
            largerPreparationOfferPossible || (budget.funding?.availableWork ?: quantum) < quantum
        val withinCutoff = value != null && (cutoff == null || value < cutoff)
        val checked = withinCutoff && !checking() && source.checksDistinct(sample, checking) && accept(sample, checking)
        return when {
            checked && !checking() -> NumericalRepairStep.Witness(sample)
            checking() || (budget.paused && freshOfferPossible) -> NumericalRepairStep.Paused
            budget.paused -> NumericalRepairStep.Finished(NumericalRepairExit.BUDGET_PAUSED)
            withinCutoff -> NumericalRepairStep.FixedPose(sample, fromInfeasible = false)
            else -> NumericalRepairStep.Finished(NumericalRepairExit.CUTOFF_DOMINATED)
        }
    }

    private fun pausedOrFinished(
        slice: ExecutionControl,
        lifetime: ExecutionControl,
        exit: NumericalRepairExit,
    ): NumericalRepairStep =
        if (slice() && !lifetime()) NumericalRepairStep.Paused else NumericalRepairStep.Finished(exit)

    private fun relaxedPoint(
        frame: RepairFrame,
        lifetime: ExecutionControl,
        quantum: Long,
        largerPreparationOfferPossible: Boolean,
        pointOnly: Boolean,
    ): NumericalRepairStep = frame.relaxed ?: when (val solved = lp.advance(frame.rows, frame.box.sides, lifetime,
        quantum, largerPreparationOfferPossible)) {
        is NumericalLinearLpResult.Optimal -> frame.relax(solved.point)
        is NumericalLinearLpResult.Unbounded -> frame.relax(solved.point)
        NumericalLinearLpResult.Paused -> NumericalRepairStep.Paused
        NumericalLinearLpResult.Infeasible -> if (pointOnly) {
            NumericalRepairStep.Finished(NumericalRepairExit.LP_INFEASIBLE)
        } else {
            fixedPose(frame.box, frame.condition, NumericalRepairExit.LP_INFEASIBLE)
        }
        is NumericalLinearLpResult.Stopped -> if (!pointOnly && solved.termination == LpFloatTermination.NUMERICAL) {
            fixedPose(frame.box, frame.condition, NumericalRepairExit.LP_STOPPED)
        } else {
            NumericalRepairStep.Finished(NumericalRepairExit.LP_STOPPED)
        }
    }

    private fun repairSplit(
        point: DoubleArray,
        box: BranchBox,
        direction: NumericalDiveDirection,
    ): NumericalRepairStep? {
        val model = source.problem
        var bestId = -1
        var bestThreshold: BigFraction? = null
        var bestValue = 0.0
        var bestScore = Double.POSITIVE_INFINITY
        for (id in 0 until model.numIntVars) {
            val value = point[model.numRealVars + id]
            val fl = floor(value)
            val threshold = BigFraction.ofDouble(fl)
                ?: return NumericalRepairStep.Finished(NumericalRepairExit.SPLIT_STOPPED)
            val nearest = round(value)
            val frac = abs(value - nearest)
            val inHole = isRepairHole(model.intDomainOrNull(id), nearest, frac, threshold)
            if (frac <= lpIntegralityTolerance(budget.context.feasibilityTolerance) && !inHole) continue
            if (!box.splitsAt(id, threshold)) continue
            if (threshold.toDouble() >= (threshold + BigFraction.ONE).toDouble()) {
                return NumericalRepairStep.Finished(NumericalRepairExit.SPLIT_STOPPED)
            }
            val score = repairBranchScore(inHole, direction, value, fl, frac)
            if (score < bestScore) {
                bestScore = score
                bestId = id
                bestThreshold = threshold
                bestValue = value
            }
        }
        if (bestId < 0) return null
        val chosen = requireNotNull(bestThreshold)
        val upperFirst = when (direction) {
            NumericalDiveDirection.UP -> false
            NumericalDiveDirection.DOWN -> true
            NumericalDiveDirection.NEAREST -> round(bestValue) <= chosen.toDouble()
        }
        return NumericalRepairStep.Branch(source.coordinate(bestId), chosen, upperFirst)
    }

    private fun isRepairHole(
        domain: IntDomain?,
        nearest: Double,
        frac: Double,
        threshold: BigFraction,
    ): Boolean {
        if (domain == null) return false
        val nearestLong = if (frac <= lpIntegralityTolerance(budget.context.feasibilityTolerance)) {
            BigFraction.ofDouble(nearest)?.numeratorLongOrNull()
        } else null
        return nearestLong?.let { it !in domain } ?: (threshold.numeratorLongOrNull()?.let { it !in domain } == true)
    }

    private fun repairBranchScore(
        inHole: Boolean,
        direction: NumericalDiveDirection,
        value: Double,
        fl: Double,
        frac: Double,
    ): Double = when {
        inHole -> -1.0
        direction == NumericalDiveDirection.UP -> (fl + 1.0) - value
        direction == NumericalDiveDirection.DOWN -> value - fl
        else -> frac
    }

    private fun fixedPose(
        box: BranchBox,
        condition: SourceCondition,
        fallbackExit: NumericalRepairExit,
    ): NumericalRepairStep {
        val model = source.problem
        val integers = LongArray(model.numIntVars)
        for (id in integers.indices) {
            val value = box.lower[id] ?: return NumericalRepairStep.Finished(fallbackExit)
            if (value != box.upper[id]) return NumericalRepairStep.Finished(fallbackExit)
            integers[id] = value.numeratorLongOrNull()
                ?: return NumericalRepairStep.Finished(fallbackExit)
        }
        val bools = BooleanArray(model.numBoolVars) { condition.bools.getValue(it) }
        return NumericalRepairStep.FixedPose(
            Sample(bools, integers, DoubleArray(model.numRealVars)),
            fromInfeasible = true,
        )
    }

    private fun prepareRepair(condition: SourceCondition, stop: ExecutionControl): RepairFrame? {
        if (source.hasInvalidChoice(condition)) return null
        val box = box(condition, stop)?.takeUnless { it.empty } ?: return null
        val rows = rows(condition, stop) ?: return null
        return RepairFrame(condition, box, rows)
    }

    private fun interior(
        rows: List<ExactRationalInequality>,
        solved: NumericalLinearLpResult,
        condition: SourceCondition,
        box: BranchBox,
        bound: BigFraction?,
        stop: ExecutionControl,
    ): NumericalLinearStep? {
        // A closed-boundary optimum supplies a bound. Search its optimal face for a strict witness first.
        if (bound != null && objective && solved is NumericalLinearLpResult.Optimal) {
            val face = BigFraction.ofDouble(solved.bound) ?: return declined()
            val allowance = tolerance?.gapAllowance(best?.second ?: bound) ?: BigFraction.ZERO
            val cutoff = exactRow(source.costs.withIndex().associate { it.index to it.value }, face + allowance)
            val result = lp.margin(rows + cutoff, box.sides, stop)
            if (result is NumericalLinearLpResult.Stopped) return stopped(result)
            if (result is NumericalLinearLpResult.Optimal && result.bound < 0.0) {
                offer(result.point, condition, box, rows, stop)
                if (best?.let { closes(bound, it.second) } == true) return retire(bound)
                split(result.point, condition, box, stop)?.let { return it }
            }
        }
        return when (val result = lp.margin(rows, box.sides, stop)) {
            is NumericalLinearLpResult.Stopped -> stopped(result)
            NumericalLinearLpResult.Infeasible -> NumericalLinearStep.Closed
            is NumericalLinearLpResult.Optimal -> if (result.bound >= 0.0) {
                NumericalLinearStep.Closed
            } else {
                val point = offer(result.point, condition, box, rows, stop)
                when {
                    satisfactionComplete -> NumericalLinearStep.Closed
                    point != null && solved is NumericalLinearLpResult.Unbounded &&
                        confirmRay(point, solved.direction, stop) -> NumericalLinearStep.Closed
                    best?.let { closes(bound, it.second) } == true -> retire(bound)
                    else -> split(result.point, condition, box, stop)
                }
            }
            NumericalLinearLpResult.Paused, is NumericalLinearLpResult.Unbounded -> null
        }
    }

    private fun offer(
        point: DoubleArray,
        condition: SourceCondition,
        box: BranchBox,
        rows: List<ExactRationalInequality>,
        stop: ExecutionControl,
    ): NumericalLinearWitness? {
        val proposal = sample(point, condition, box) ?: return null
        if (stop() || !source.checksDistinct(proposal, stop) ||
            !checksStrictRows(rows, proposal, stop) || !accept(proposal, stop)
        ) return null
        val value = source.context.linearValue(proposal, stop)
        if (value == null || stop()) return null
        val witness = NumericalLinearWitness(proposal, value)
        val standing = best
        if (standing == null || witness.value < standing.second) {
            best = witness.sample to witness.value
            publish(witness.sample, witness.value)
        }
        return witness
    }

    // The LP's closure gives a bound even when its point lies in another branch of the source formula.
    private fun checksStrictRows(
        rows: List<ExactRationalInequality>,
        sample: Sample,
        stop: ExecutionControl,
    ): Boolean {
        val reals = checkNotNull(sample.exactReals)
        for (row in rows) {
            if (!row.strict) continue
            var value = BigFraction.ZERO
            for ((index, column) in row.columns.withIndex()) {
                stop.charge(1L)
                if (stop()) return false
                val coordinate = if (column < reals.size) reals[column]
                else BigFraction.ofInteger(sample.exactIntValue(column - reals.size))
                value += row.coefficients[index] * coordinate
            }
            if (value >= row.rhs) return false
        }
        return true
    }

    private fun sample(point: DoubleArray, condition: SourceCondition, box: BranchBox): Sample? {
        val model = source.problem
        val ints = List(model.numIntVars) { id ->
            val value = BigFraction.ofDouble(round(point[model.numRealVars + id])) ?: return null
            val lower = box.lower[id]
            val upper = box.upper[id]
            if ((lower != null && value < lower) || (upper != null && value > upper)) return null
            val domain = model.intDomainOrNull(id)
            if (domain != null && value.numeratorLongOrNull()?.let { it in domain } != true) return null
            value.num
        }
        val booleans = BooleanArray(model.numBoolVars) { condition.bools.getValue(it) }
        val narrow = ints.all { it.fitsLong() }
        return Sample(booleans, if (narrow) LongArray(ints.size) { ints[it].toLongExact() } else LongArray(0),
            point.copyOfRange(0, model.numRealVars), exactInts = if (narrow) null else ints).exactly()
    }

    private fun confirmRay(witness: NumericalLinearWitness, raw: DoubleArray, stop: ExecutionControl): Boolean {
        val reals = source.problem.numRealVars
        val direction = List(source.columns.size) { BigFraction.ofDouble(raw[it]) ?: return false }
        // Binary64 directions are dyadic, so the largest fractional denominator clears every integer step.
        var scale = BIG_ONE
        for (index in reals until direction.size) {
            if (stop()) return false
            val denominator = direction[index].den
            if (denominator > scale) scale = denominator
        }
        val step = if (scale == BIG_ONE) direction else direction.map { it * BigFraction.ofInteger(scale) }
        if (stop()) return false
        val accepted = if (checkRay(witness.sample, step, stop)) step else {
            // Integer rows are read exactly, and a rounded ratio such as 1/3 levels none of them.
            val candidate = raw.integralRay(reals, stop)?.let { scaled ->
                val out = ArrayList<BigFraction>(scaled.reals.size + scaled.integers.size)
                for (v in scaled.reals) out += BigFraction.ofDouble(v) ?: return false
                for (v in scaled.integers) out += BigFraction.ofLong(v)
                out
            }
            candidate?.takeIf { !stop() && checkRay(witness.sample, it, stop) } ?: return false
        }
        if (stop()) return false
        unbounded = NumericalLinearRecession(witness, accepted)
        return true
    }

    private fun split(
        point: DoubleArray,
        condition: SourceCondition,
        box: BranchBox,
        stop: ExecutionControl,
    ): NumericalLinearStep? {
        val model = source.problem
        for (id in 0 until model.numIntVars) {
            val value = point[model.numRealVars + id]
            val threshold = BigFraction.ofDouble(floor(value)) ?: return declined()
            val domain = model.intDomainOrNull(id)
            val inHole = domain != null && threshold.numeratorLongOrNull()?.let { it !in domain } == true
            if (value == floor(value) && !inHole) continue
            if (!box.splitsAt(id, threshold)) continue
            if (threshold.toDouble() >= (threshold + BigFraction.ONE).toDouble()) return declined()
            return NumericalLinearStep.Split(source.coordinate(id), threshold)
        }
        return distinctSplit(point, condition, box, stop)
    }

    private fun distinctSplit(
        point: DoubleArray,
        condition: SourceCondition,
        box: BranchBox,
        stop: ExecutionControl,
    ): NumericalLinearStep.Split? {
        if (source.distinct.isEmpty()) return null
        return distinctSplit(sample(point, condition, box) ?: return null, box, stop)
    }

    private fun distinctSplit(
        sample: Sample,
        box: BranchBox,
        stop: ExecutionControl,
    ): NumericalLinearStep.Split? {
        for (global in source.distinct) {
            val operands = global.violation(sample, stop) ?: continue
            for (operand in operands) {
                if (stop()) return null
                for (ref in operand.references) {
                    if (!Term.isInt(ref)) continue
                    val id = Term.intVar(ref)
                    val lower = box.lower[id]
                    val upper = box.upper[id]
                    val threshold = if (lower != null && upper != null) {
                        ((lower + upper) * BigFraction.of(1L, 2L)).floor()
                    } else {
                        val value = BigFraction.ofInteger(sample.exactIntValue(id))
                        if (upper == value) value - BigFraction.ONE else value
                    }
                    if (box.splitsAt(id, threshold)) return NumericalLinearStep.Split(source.coordinate(id), threshold)
                }
            }
        }
        return null
    }

    internal class BranchBox(
        val lower: Array<BigFraction?>,
        val upper: Array<BigFraction?>,
        val sides: List<LpBoundAssertion>,
        val empty: Boolean = false,
    ) {
        // Whether both `x <= threshold` and `x >= threshold + 1` cut something off integer `id`.
        fun splitsAt(id: Int, threshold: BigFraction): Boolean {
            val lower = lower[id]
            val upper = upper[id]
            return (lower == null || threshold + BigFraction.ONE > lower) && (upper == null || threshold < upper)
        }
    }

    private fun box(condition: SourceCondition, stop: ExecutionControl): BranchBox? {
        val model = source.problem
        val lower = Array(model.numIntVars) { id -> source.integerLower(id, condition) }
        val upper = Array(model.numIntVars) { id -> source.integerUpper(id, condition) }
        return boxFromBounds(lower, upper, stop)
    }

    private fun boxFromBounds(
        rawLower: Array<BigFraction?>,
        rawUpper: Array<BigFraction?>,
        stop: ExecutionControl,
    ): BranchBox? {
        val model = source.problem
        val lower = arrayOfNulls<BigFraction>(model.numIntVars)
        val upper = arrayOfNulls<BigFraction>(model.numIntVars)
        val sides = ArrayList<LpBoundAssertion>()
        for (id in lower.indices) {
            if (stop()) return null
            var lo = rawLower[id]
            var hi = rawUpper[id]
            if (lo != null && hi != null && lo > hi) return BranchBox(lower, upper, sides, empty = true)
            val domain = model.intDomainOrNull(id)
            if (domain != null && domain.holeCount > 0) {
                val loValue = checkNotNull(lo?.numeratorLongOrNull())
                val hiValue = checkNotNull(hi?.numeratorLongOrNull())
                if (loValue !in domain) lo = BigFraction.ofLong(domain.higher(loValue))
                if (hiValue !in domain) hi = BigFraction.ofLong(domain.lower(hiValue))
                if (lo > hi) return BranchBox(lower, upper, sides, empty = true)
            }
            lower[id] = lo
            upper[id] = hi
            val column = model.numRealVars + id
            val declared = source.columns[column].bounds
            if (lo != null && lo != declared.lower?.number?.value) {
                sides += LpBoundAssertion(column, false, ExactLpSide(ExactLpNumber.of(lo)), 2L * id, 1)
            }
            if (hi != null && hi != declared.upper?.number?.value) {
                sides += LpBoundAssertion(column, true, ExactLpSide(ExactLpNumber.of(hi)), 2L * id + 1L, 1)
            }
        }
        for (column in source.closedSlacks(lower, upper)) {
            sides += LpBoundAssertion(column, true, ExactLpSide(ExactLpNumber.of(0L)), 2L * lower.size + column, 1)
        }
        return BranchBox(lower, upper, sides)
    }

    private fun declined() = NumericalLinearStep.Stopped(TerminationReason.RepresentationDeclined)

    private fun stopped(result: NumericalLinearLpResult.Stopped): NumericalLinearStep.Stopped =
        when (result.termination) {
            LpFloatTermination.WORK, LpFloatTermination.PIVOTS ->
                NumericalLinearStep.Stopped(TerminationReason.BudgetExhausted)
            else -> declined()
        }

    override fun close() = lp.close()
}
