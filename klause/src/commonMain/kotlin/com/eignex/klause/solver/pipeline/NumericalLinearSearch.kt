package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.SourceLpBudget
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
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.objective.gapAllowance
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.math.floor
import kotlin.math.round

internal sealed interface NumericalLinearStep {
    data object Closed : NumericalLinearStep
    data class Split(val coordinate: SourceCoordinate, val threshold: BigFraction) : NumericalLinearStep
    data class Stopped(val reason: TerminationReason) : NumericalLinearStep
}

internal sealed interface NumericalRepairStep {
    data object Paused : NumericalRepairStep
    data object Finished : NumericalRepairStep
    data class RelaxedPoint(val point: DoubleArray) : NumericalRepairStep
    data class Branch(val coordinate: SourceCoordinate, val threshold: BigFraction,
        val upperFirst: Boolean) : NumericalRepairStep
    data class FixedPose(val sample: Sample) : NumericalRepairStep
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
        val indicators: List<NumericalLinearModel.IndicatorState>,
        val rows: List<ExactRationalInequality>,
    )

    private class RepairFrame(
        val condition: SourceCondition,
        val box: BranchBox,
        val indicators: List<NumericalLinearModel.IndicatorState>,
        val rows: List<ExactRationalInequality>,
    ) {
        var point: DoubleArray? = null
    }

    val satisfactionComplete: Boolean get() = !objective && best != null
    val hasUnresolvedLeaves: Boolean get() = retiredWithoutBound || lowestRetiredBound != null
    val preparations: Long get() = lp.preparations
    val reuses: Long get() = lp.reuses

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
        val indicators = source.indicatorStates(condition, stop) ?: return declined()
        val rows = rows(condition, indicators, stop) ?: return declined()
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
        source.indicatorSplit(condition, indicators)?.let { return NumericalLinearStep.Split(it.first, it.second) }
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
        indicators: List<NumericalLinearModel.IndicatorState>,
        stop: ExecutionControl,
    ): List<ExactRationalInequality>? =
        region?.takeIf { it.booleans == condition.bools && it.indicators == indicators }?.rows
            ?: source.rows(condition, indicators, stop)?.also { region = Region(condition.bools, indicators, it) }

    fun repair(
        condition: SourceCondition,
        lifetime: ExecutionControl,
        slice: ExecutionControl,
        quantum: Long,
        largerPreparationOfferPossible: Boolean,
        pointOnly: Boolean,
        cutoff: BigFraction?,
    ): NumericalRepairStep {
        val checking = lifetime or slice
        val frame = repairFrame?.takeIf { it.condition === condition }
            ?: prepareRepair(condition, checking)?.also { repairFrame = it }
            ?: return if (slice() && !lifetime()) NumericalRepairStep.Paused else NumericalRepairStep.Finished
        val point = frame.point ?: run {
            when (val solved = lp.advance(frame.rows, frame.box.sides, lifetime, quantum,
                largerPreparationOfferPossible)) {
                is NumericalLinearLpResult.Optimal -> solved.point
                is NumericalLinearLpResult.Unbounded -> solved.point
                NumericalLinearLpResult.Paused -> return NumericalRepairStep.Paused
                NumericalLinearLpResult.Infeasible -> {
                    return if (pointOnly) NumericalRepairStep.Finished else fixedPose(frame.box, condition)
                }
                else -> return NumericalRepairStep.Finished
            }.also { frame.point = it }
        }
        if (pointOnly) return NumericalRepairStep.RelaxedPoint(point)
        if (checking()) return NumericalRepairStep.Paused

        val branch = split(point, frame.box) ?: source.indicatorSplit(condition, frame.indicators)
            ?.let { (coordinate, threshold) -> NumericalLinearStep.Split(coordinate, threshold) }
        if (branch is NumericalLinearStep.Split) {
            val value = point[source.problem.numRealVars + branch.coordinate.id]
            return NumericalRepairStep.Branch(branch.coordinate, branch.threshold,
                upperFirst = round(value) <= branch.threshold.toDouble())
        }
        if (branch is NumericalLinearStep.Stopped) return NumericalRepairStep.Finished
        val sample = sample(point, condition, frame.box) ?: return NumericalRepairStep.Finished
        val value = source.context.linearValue(sample, checking)
        val freshOfferPossible =
            largerPreparationOfferPossible || (budget.funding?.availableWork ?: quantum) < quantum
        val checked = value != null && (cutoff == null || value < cutoff) && !checking() && accept(sample, checking)
        return when {
            checked && !checking() -> NumericalRepairStep.Witness(sample)
            checking() || (budget.paused && freshOfferPossible) -> NumericalRepairStep.Paused
            budget.paused -> NumericalRepairStep.Finished
            value != null && (cutoff == null || value < cutoff) -> NumericalRepairStep.FixedPose(sample)
            else -> NumericalRepairStep.Finished
        }
    }

    private fun fixedPose(box: BranchBox, condition: SourceCondition): NumericalRepairStep {
        val model = source.problem
        val integers = LongArray(model.numIntVars)
        for (id in integers.indices) {
            val value = box.lower[id] ?: return NumericalRepairStep.Finished
            if (value != box.upper[id] || !value.num.fitsLong()) return NumericalRepairStep.Finished
            integers[id] = value.num.toLongExact()
        }
        val bools = BooleanArray(model.numBoolVars) { condition.bools.getValue(it) }
        return NumericalRepairStep.FixedPose(Sample(bools, integers, DoubleArray(model.numRealVars)))
    }

    private fun prepareRepair(condition: SourceCondition, stop: ExecutionControl): RepairFrame? {
        if (source.hasInvalidChoice(condition)) return null
        val box = box(condition, stop)?.takeUnless { it.empty } ?: return null
        val indicators = source.indicatorStates(condition, stop) ?: return null
        val rows = rows(condition, indicators, stop) ?: return null
        return RepairFrame(condition, box, indicators, rows)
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
        val reals = point.copyOfRange(0, model.numRealVars)
        val exactlyReals = reals.map { BigFraction.ofDouble(it) ?: return null }
        val ints = List(model.numIntVars) { id ->
            val value = BigFraction.ofDouble(round(point[model.numRealVars + id])) ?: return null
            val lower = box.lower[id]
            val upper = box.upper[id]
            if ((lower != null && value < lower) || (upper != null && value > upper)) return null
            val domain = model.intDomainOrNull(id)
            if (domain != null && (!value.num.fitsLong() || value.num.toLongExact() !in domain)) return null
            value.num
        }
        val booleans = BooleanArray(model.numBoolVars) { condition.bools.getValue(it) }
        val narrow = ints.all { it.fitsLong() }
        return Sample(booleans, if (narrow) LongArray(ints.size) { ints[it].toLongExact() } else LongArray(0),
            reals, exactlyReals, if (narrow) null else ints)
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
        if (stop() || !checkRay(witness.sample, step, stop) || stop()) return false
        unbounded = NumericalLinearRecession(witness, step)
        return true
    }

    private fun split(point: DoubleArray, box: BranchBox): NumericalLinearStep? {
        val model = source.problem
        for (id in 0 until model.numIntVars) {
            val value = point[model.numRealVars + id]
            val threshold = BigFraction.ofDouble(floor(value)) ?: return declined()
            val domain = model.intDomainOrNull(id)
            val inHole = domain != null && threshold.num.fitsLong() && threshold.num.toLongExact() !in domain
            if (value == floor(value) && !inHole) continue
            val next = threshold + BigFraction.ONE
            if (box.lower[id]?.let { next <= it } == true || box.upper[id]?.let { threshold >= it } == true) continue
            if (threshold.toDouble() >= next.toDouble()) return declined()
            return NumericalLinearStep.Split(source.coordinate(id), threshold)
        }
        return null
    }

    private class BranchBox(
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
                val loValue = checkNotNull(lo).num.toLongExact()
                val hiValue = checkNotNull(hi).num.toLongExact()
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
