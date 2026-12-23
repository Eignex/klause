package com.eignex.klause.solver.pipeline

import com.eignex.klause.bnb.BnbBoundChange
import com.eignex.klause.bnb.BnbBranch
import com.eignex.klause.bnb.BnbBranchChild
import com.eignex.klause.bnb.BnbBranchSource
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbIncumbentCheck
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbProbeResult
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.exactRow
import com.eignex.klause.lp.optimization.NumericalLinearLp
import com.eignex.klause.lp.optimization.NumericalLinearLpResult
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.exactly
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.objective.gapAllowance
import com.eignex.klause.solver.result.TerminationReason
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
    private val inwardPoint: ((Sample, ExecutionControl) -> Sample?)? = null,
    private val checkedValue: ((Sample, ExecutionControl) -> BigFraction?)? = null,
    private val recoverBoundary: Boolean = false,
) : AutoCloseable {
    private val lp = NumericalLinearLp(source.columns, source.costs, budget)
    private val objective = source.context.scope.objective != null
    private var region: Region? = null
    private var lowestRetiredBound: BigFraction? = null
    private var retiredWithoutBound = false
    private var repairFrame: RepairFrame? = null
    var best: Pair<Sample, BigFraction>? = null
        private set
    var unbounded: NumericalLinearRecession? = null
        private set
    var stopReason: TerminationReason? = null
        private set

    private class Region(
        val booleans: Map<Int, Boolean>,
        val rows: List<ExactRationalInequality>,
    )

    private class RepairFrame(
        val condition: SourceCondition,
        val box: BranchBox,
        val rows: List<ExactRationalInequality>,
    ) {
        var point: DoubleArray? = null
    }

    val satisfactionComplete: Boolean get() = !objective && best != null
    val hasUnresolvedLeaves: Boolean get() = retiredWithoutBound || lowestRetiredBound != null
    val preparations: Long get() = lp.preparations
    val reuses: Long get() = lp.reuses
    val rootCutRounds: Int get() = lp.rootCutRounds
    val rootCutsAdded: Int get() = lp.rootCutsAdded
    val hasObjective: Boolean get() = objective
    val numColumns: Int get() = source.columns.size
    val numRealVars: Int get() = source.problem.numRealVars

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

    fun recordUnresolved() {
        retiredWithoutBound = true
    }

    fun closesGap(incumbent: BigFraction, bound: BigFraction): Boolean =
        closes(bound, incumbent)

    internal class NodeLpContext(
        val box: BranchBox,
        val rows: List<ExactRationalInequality>,
        val offset: BigFraction,
        val solved: NumericalLinearLpResult,
        val exactBound: BigFraction? = null,
    )

    fun isBoxEmpty(condition: SourceCondition, stop: ExecutionControl): Boolean? {
        if (source.hasInvalidChoice(condition)) return true
        val box = box(condition, stop) ?: return null
        return box.empty
    }

    fun solveNodeForBnb(
        condition: SourceCondition,
        warm: Basis?,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (source.hasInvalidChoice(condition)) return BnbNodeLpResult.Infeasible(exactCertified = false)
        val box = box(condition, stop) ?: return bnbDeclined()
        if (box.empty) return BnbNodeLpResult.Infeasible(exactCertified = false)
        val rows = rows(condition, stop) ?: return bnbDeclined()
        val offset = booleanObjectiveOffset(condition)
        val solved = lp.solve(rows, box.sides, stop, warm = warm)
        return toBnbLpResult(solved, box, rows, offset)
    }

    fun separateRootCutsForBnb(
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        val ctx = initial.exactEvidence as? NodeLpContext ?: return initial
        val opt = ctx.solved as? NumericalLinearLpResult.Optimal ?: return initial
        val next = lp.separateRootCuts(ctx.rows, opt, stop)
        if (next === opt) return initial
        return toBnbLpResult(next, ctx.box, ctx.rows, ctx.offset)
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

    fun checkPrimalForBnb(
        condition: SourceCondition,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        val ctx =
            result.exactEvidence as? NodeLpContext
                ?: return BnbIncumbentCheck.Indeterminate(TerminationReason.RepresentationDeclined)
        val point = result.primal
        val witness = offer(point, condition, ctx.box, ctx.rows, stop)
        if (satisfactionComplete && witness != null) {
            return BnbIncumbentCheck.Feasible(0.0, BigFraction.ZERO, witness.sample)
        }
        if (witness != null) {
            val valDouble = if (objective) witness.value.toDouble() else 0.0
            val valExact = if (objective) witness.value else BigFraction.ZERO
            return BnbIncumbentCheck.Feasible(valDouble, valExact, witness.sample)
        }
        // Check if any integer column sits in a domain hole (primal is integer-valued, but excluded by holes).
        holeBranch(condition, point, ctx.box)?.let { return BnbIncumbentCheck.NeedsBranching(it) }
        // If fractional integer columns exist, let BnbEngine's ReliabilityBrancher pick the best branch.
        if (hasFractionalInteger(point, ctx.box)) {
            return BnbIncumbentCheck.NeedsBranching(null)
        }
        // Integral point did not satisfy strict rows or boundary tolerance: consult interior.
        val bound = result.exactBound
        if (ctx.rows.any { it.strict }) {
            when (val step = interior(ctx.rows, ctx.solved, condition, ctx.box, bound, stop)) {
                NumericalLinearStep.Closed -> {
                    val w = best
                    return if (satisfactionComplete && w != null) {
                        BnbIncumbentCheck.Feasible(0.0, BigFraction.ZERO, w.first)
                    } else BnbIncumbentCheck.Infeasible
                }
                is NumericalLinearStep.Split ->
                    return BnbIncumbentCheck.NeedsBranching(splitToBnbBranch(condition, step))
                is NumericalLinearStep.Stopped -> {
                    stopReason = step.reason
                    return BnbIncumbentCheck.Indeterminate(step.reason)
                }
                null -> Unit
            }
        }
        if (recoverBoundary && best?.let { closes(bound, it.second) } != true) {
            val witnessRows = numericalSourceWitnessRows(ctx.rows, source.problem.numRealVars, stop)
                ?: return BnbIncumbentCheck.Indeterminate(TerminationReason.RepresentationDeclined)
            if (witnessRows.any { it.strict }) {
                when (
                    val step = interior(
                        witnessRows,
                        ctx.solved,
                        condition,
                        ctx.box,
                        bound,
                        stop,
                        reserveGap = true,
                    )
                ) {
                    NumericalLinearStep.Closed -> {
                        val w = best
                        return if (satisfactionComplete && w != null) {
                            BnbIncumbentCheck.Feasible(0.0, BigFraction.ZERO, w.first)
                        } else BnbIncumbentCheck.Infeasible
                    }
                    is NumericalLinearStep.Split ->
                        return BnbIncumbentCheck.NeedsBranching(splitToBnbBranch(condition, step))
                    is NumericalLinearStep.Stopped -> {
                        stopReason = step.reason
                        return BnbIncumbentCheck.Indeterminate(step.reason)
                    }
                    null -> Unit
                }
            }
        }
        // Check if an incumbent was accepted during interior recovery.
        val standing = best
        if (satisfactionComplete && standing != null) {
            return BnbIncumbentCheck.Feasible(0.0, BigFraction.ZERO, standing.first)
        }
        if (standing != null && closes(bound, standing.second)) {
            recordBoundClosure(bound)
            return BnbIncumbentCheck.Infeasible
        }
        // Integral node could not produce a valid witness -> retire with bound.
        recordBoundClosure(bound)
        return BnbIncumbentCheck.Infeasible
    }

    fun confirmUnboundedForBnb(
        condition: SourceCondition,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): Any? {
        val box = box(condition, stop) ?: return null
        val rows = rows(condition, stop) ?: return null
        val witness = offer(result.primal, condition, box, rows, stop) ?: return null
        if (satisfactionComplete) return witness.sample
        if (confirmRay(witness, result.direction, stop)) return unbounded
        return null
    }

    // A ray starts at an integral point, so a fractional vertex of an unbounded relaxation is split until one appears.
    fun splitUnboundedForBnb(
        condition: SourceCondition,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? {
        val box = box(condition, stop) ?: return null
        val step = split(result.primal, box) as? NumericalLinearStep.Split ?: return null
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
            val next = threshold + BigFraction.ONE
            if (box.lower[id]?.let { next <= it } == true || box.upper[id]?.let { threshold >= it } == true) continue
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
            val next = threshold + BigFraction.ONE
            if (box.lower[id]?.let { next <= it } == true || box.upper[id]?.let { threshold >= it } == true) continue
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
        if (bound == null) retiredWithoutBound = true
        else if (lowestRetiredBound?.let { bound < it } != false) lowestRetiredBound = bound
        return NumericalLinearStep.Closed
    }

    fun rejectsBooleanPrefix(condition: SourceCondition, stop: ExecutionControl): Boolean? =
        source.rejectsBooleanPrefix(condition, stop)

    fun visit(
        condition: SourceCondition,
        stop: ExecutionControl,
    ): NumericalLinearStep {
        val result = evaluate(condition, stop)
        if (result is NumericalLinearStep.Stopped) stopReason = result.reason
        return result
    }

    private fun evaluate(
        condition: SourceCondition,
        stop: ExecutionControl,
    ): NumericalLinearStep {
        if (source.hasInvalidChoice(condition)) return NumericalLinearStep.Closed
        val box = box(condition, stop) ?: return declined()
        if (box.empty) return NumericalLinearStep.Closed
        val rows = rows(condition, stop) ?: return declined()
        val offset = source.context.objective.entries.fold(source.constant) { sum, (coordinate, weight) ->
            if (coordinate.kind == SourceCoordinate.Kind.Boolean && condition.bools.getValue(coordinate.id)) {
                sum + weight
            } else sum
        }
        val solved = lp.solve(rows, box.sides, stop)
        val point: DoubleArray
        val bound: BigFraction?
        when (solved) {
            NumericalLinearLpResult.Infeasible -> return NumericalLinearStep.Closed
            is NumericalLinearLpResult.Stopped -> return stopped(solved)
            NumericalLinearLpResult.Paused -> error("synchronous LP consultation paused")
            is NumericalLinearLpResult.Optimal -> {
                point = solved.point
                bound = (BigFraction.ofDouble(solved.bound) ?: return declined()) + offset
                if (objective && best?.let { closes(bound, it.second) } == true) return retire(bound)
            }
            is NumericalLinearLpResult.Unbounded -> {
                point = solved.point
                bound = null
            }
        }
        val witness = offer(point, condition, box, rows, stop)
        if (satisfactionComplete) return NumericalLinearStep.Closed
        if (solved is NumericalLinearLpResult.Unbounded && witness != null &&
            confirmRay(witness, solved.direction, stop)
        ) return NumericalLinearStep.Closed
        if (best?.let { closes(bound, it.second) } == true) return retire(bound)
        split(point, box)?.let { return it }
        if (witness != null) return retire(bound)
        if (rows.any { it.strict }) interior(rows, solved, condition, box, bound, stop)?.let { return it }
        // A float optimum at a source band boundary can round outside the band. Consult its interior for a point
        // while retaining the original solve's bound and keeping hard equalities intact.
        if (recoverBoundary && best?.let { closes(bound, it.second) } != true) {
            val witnessRows = numericalSourceWitnessRows(rows, source.problem.numRealVars, stop) ?: return declined()
            if (witnessRows.any { it.strict }) {
                interior(witnessRows, solved, condition, box, bound, stop, reserveGap = true)?.let { return it }
            }
        }
        return retire(bound)
    }

    private fun rows(
        condition: SourceCondition,
        stop: ExecutionControl,
    ): List<ExactRationalInequality>? =
        region?.takeIf { it.booleans == condition.bools }?.rows
            ?: source.rows(condition, stop)?.also { region = Region(condition.bools, it) }

    fun repairPoint(
        condition: SourceCondition,
        lifetime: ExecutionControl,
        slice: ExecutionControl,
        quantum: Long,
        largerPreparationOfferPossible: Boolean,
    ): NumericalRepairStep {
        val checking = lifetime or slice
        val frame = repairFrame?.takeIf { it.condition === condition }
            ?: prepareRepair(condition, checking)?.also { repairFrame = it }
            ?: return pausedOrFinished(slice, lifetime, NumericalRepairExit.PREPARE_DECLINED)
        val point = frame.point ?: when (val step = advanceRepairPoint(frame, lifetime, quantum,
            largerPreparationOfferPossible, pointOnly = true)) {
            is NumericalRepairStep.RelaxedPoint -> step.point.also { frame.point = it }
            else -> return step
        }
        return NumericalRepairStep.RelaxedPoint(point)
    }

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
        val frame = repairFrame?.takeIf { it.condition === condition }
            ?: prepareRepair(condition, checking)?.also { repairFrame = it }
            ?: return pausedOrFinished(slice, lifetime, NumericalRepairExit.PREPARE_DECLINED)
        val point = frame.point ?: when (val step = advanceRepairPoint(frame, lifetime, quantum,
            largerPreparationOfferPossible, pointOnly = false)) {
            is NumericalRepairStep.RelaxedPoint -> step.point.also { frame.point = it }
            else -> return step
        }
        if (checking()) return NumericalRepairStep.Paused
        repairSplit(point, frame.box, diveDirection)?.let { return it }
        source.openGuard(point, frame.box.lower, frame.box.upper)?.let {
            return NumericalRepairStep.Branch(source.coordinate(it.integer), BigFraction.ZERO, upperFirst = it.value)
        }
        val sample = sample(point, condition, frame.box)
            ?: return NumericalRepairStep.Finished(NumericalRepairExit.SAMPLE_DECLINED)
        val value = source.context.linearValue(sample, checking)
        val freshOfferPossible =
            largerPreparationOfferPossible || (budget.funding?.availableWork ?: quantum) < quantum
        val withinCutoff = value != null && (cutoff == null || value < cutoff)
        val checked = withinCutoff && !checking() && accept(sample, checking)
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

    private fun advanceRepairPoint(
        frame: RepairFrame,
        lifetime: ExecutionControl,
        quantum: Long,
        largerPreparationOfferPossible: Boolean,
        pointOnly: Boolean,
    ): NumericalRepairStep = when (val solved = lp.advance(frame.rows, frame.box.sides, lifetime, quantum,
        largerPreparationOfferPossible)) {
        is NumericalLinearLpResult.Optimal -> NumericalRepairStep.RelaxedPoint(solved.point)
        is NumericalLinearLpResult.Unbounded -> NumericalRepairStep.RelaxedPoint(solved.point)
        NumericalLinearLpResult.Paused -> NumericalRepairStep.Paused
        NumericalLinearLpResult.Infeasible -> if (pointOnly) {
            NumericalRepairStep.Finished(NumericalRepairExit.LP_INFEASIBLE)
        } else {
            fixedPose(frame.box, frame.condition)
        }
        is NumericalLinearLpResult.Stopped -> NumericalRepairStep.Finished(NumericalRepairExit.LP_STOPPED)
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
            if (frac <= REPAIR_INTEGRALITY_TOL && !inHole) continue
            val next = threshold + BigFraction.ONE
            if (box.lower[id]?.let { next <= it } == true || box.upper[id]?.let { threshold >= it } == true) continue
            if (threshold.toDouble() >= next.toDouble()) {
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
        val nearestLong = if (frac <= REPAIR_INTEGRALITY_TOL) {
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

    private fun fixedPose(box: BranchBox, condition: SourceCondition): NumericalRepairStep {
        val model = source.problem
        val integers = LongArray(model.numIntVars)
        for (id in integers.indices) {
            val value = box.lower[id] ?: return NumericalRepairStep.Finished(NumericalRepairExit.LP_INFEASIBLE)
            if (value != box.upper[id]) return NumericalRepairStep.Finished(NumericalRepairExit.LP_INFEASIBLE)
            integers[id] = value.numeratorLongOrNull()
                ?: return NumericalRepairStep.Finished(NumericalRepairExit.LP_INFEASIBLE)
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
        reserveGap: Boolean = false,
    ): NumericalLinearStep? {
        // A closed-boundary optimum supplies a bound. Search its optimal face for a strict witness first.
        if (bound != null && objective && solved is NumericalLinearLpResult.Optimal) {
            val face = BigFraction.ofDouble(solved.bound) ?: return declined()
            val allowance = tolerance?.gapAllowance(best?.second ?: bound) ?: BigFraction.ZERO
            // The point's recomputed source score must still fit the gap after float rounding.
            val withinGap = if (reserveGap) allowance * BigFraction.ofLong(2L).reciprocal() else allowance
            val cutoff = exactRow(source.costs.withIndex().associate { it.index to it.value }, face + withinGap)
            val result = lp.margin(rows + cutoff, box.sides, stop)
            if (result is NumericalLinearLpResult.Stopped) return stopped(result)
            if (result is NumericalLinearLpResult.Optimal && result.bound < 0.0) {
                offer(result.point, condition, box, rows, stop)
                if (best?.let { closes(bound, it.second) } == true) return retire(bound)
                split(result.point, box)?.let { return it }
            }
        }
        return when (val result = lp.margin(rows, box.sides, stop)) {
            is NumericalLinearLpResult.Stopped -> stopped(result)
            is NumericalLinearLpResult.Optimal -> {
                if (result.bound < 0.0) {
                    val point = offer(result.point, condition, box, rows, stop)
                    if (satisfactionComplete) return NumericalLinearStep.Closed
                    if (point != null && solved is NumericalLinearLpResult.Unbounded &&
                        confirmRay(point, solved.direction, stop)
                    ) return NumericalLinearStep.Closed
                    split(result.point, box)?.let { return it }
                }
                null
            }
            else -> null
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
        fun checked(candidate: Sample): NumericalLinearWitness? {
            if (stop() || !checksStrictRows(rows, candidate, stop)) return null
            val value = if (checkedValue != null) checkedValue.invoke(candidate, stop) else {
                if (!accept(candidate, stop)) return null
                source.context.linearValue(candidate, stop)
            }
            return if (value == null || stop()) null else NumericalLinearWitness(candidate, value)
        }
        val witness = checked(proposal) ?: inwardPoint?.invoke(proposal, stop)?.let(::checked) ?: return null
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
                else BigFraction.of(sample.exactIntValue(column - reals.size), BIG_ONE)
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
        val step = if (scale == BIG_ONE) direction else direction.map { it * BigFraction.of(scale, BIG_ONE) }
        if (stop()) return false
        val accepted = if (checkRay(witness.sample, step, stop)) step else {
            // Integer rows are read exactly, and a rounded ratio such as 1/3 levels none of them.
            raw.integralRay(reals, stop)?.takeIf { !stop() && checkRay(witness.sample, it, stop) } ?: return false
        }
        if (stop()) return false
        unbounded = NumericalLinearRecession(witness, accepted)
        return true
    }

    private fun split(point: DoubleArray, box: BranchBox): NumericalLinearStep? {
        val model = source.problem
        for (id in 0 until model.numIntVars) {
            val value = point[model.numRealVars + id]
            val threshold = BigFraction.ofDouble(floor(value)) ?: return declined()
            val domain = model.intDomainOrNull(id)
            val inHole = domain != null && threshold.numeratorLongOrNull()?.let { it !in domain } == true
            if (value == floor(value) && !inHole) continue
            val next = threshold + BigFraction.ONE
            if (box.lower[id]?.let { next <= it } == true || box.upper[id]?.let { threshold >= it } == true) continue
            if (threshold.toDouble() >= next.toDouble()) return declined()
            return NumericalLinearStep.Split(source.coordinate(id), threshold)
        }
        return null
    }

    internal class BranchBox(
        val lower: Array<BigFraction?>,
        val upper: Array<BigFraction?>,
        val sides: List<LpBoundAssertion>,
        val empty: Boolean = false,
    )

    private fun box(condition: SourceCondition, stop: ExecutionControl): BranchBox? {
        val model = source.problem
        val lower = arrayOfNulls<BigFraction>(model.numIntVars)
        val upper = arrayOfNulls<BigFraction>(model.numIntVars)
        val sides = ArrayList<LpBoundAssertion>()
        for (id in lower.indices) {
            if (stop()) return null
            var lo = source.integerLower(id, condition)
            var hi = source.integerUpper(id, condition)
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
