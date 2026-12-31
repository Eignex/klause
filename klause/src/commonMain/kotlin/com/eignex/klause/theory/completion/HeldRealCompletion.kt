package com.eignex.klause.theory.completion

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.exactly
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.lpWorkToMoves
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.search.HeldRealCompleter
import com.eignex.klause.solver.search.ResumableCandidateCompletion
import com.eignex.klause.solver.search.after
import com.eignex.klause.solver.validation.DiscreteFloatRows
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.solver.validation.decide
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCursor
import com.eignex.klause.util.counting
import com.eignex.klause.util.powerBySquaring
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.times
import kotlin.math.pow

// Completes candidates whose real coordinates the walk graded. The coordinates in `held` keep the candidate's values
// whenever some completion admits them, so the completed point keeps the score its move was graded at. Otherwise the
// point moves to the completion with the least total distance from them.
//
// The model's semantics choose the arithmetic: a positive feasibility tolerance runs float LPs whose points the source
// residuals accept, and a model without one is decided exactly.
@Suppress("TooManyFunctions")
internal class HeldRealCompletion(
    private val problem: Problem,
    // Read for each candidate, since the coordinates the held ones fix can differ between discrete assignments. Null
    // when the control stops the read.
    private val held: (ExecutionControl) -> IntArray?,
    private val encoders: PreparedFactorProjections = problem.selectedEncoderProjections(),
    private val lpContext: LpSolveContext? = null,
) : HeldRealCompleter {
    constructor(problem: Problem, held: IntArray) : this(problem, { held })

    private val discreteRows = DiscreteFloatRows(problem)
    private val isNumerical = problem.semantics.effective.feasibilityTolerance?.isExact == false &&
        problem.numRealVars > 0
    private val completesByChoice = problem.factors.any {
        (it is Abs && it.isReal) || (it is ArrayMinMax && it.isReal && it.leafEnforced)
    }
    private val allLinearReals = problem.factors.none { it.variables.reals.isNotEmpty() && it !is Linear }
    private val canReuseAround = allLinearReals && (isNumerical || !completesByChoice)
    private val canReuseNearest = isNumerical || !problem.statesRealChoices()

    private class NearestCache(val targets: IntArray, val leaf: LeafRealCompletion)

    private var aroundLeaf: LeafRealCompletion? = null
    private var nearestCache: NearestCache? = null
    private var activeAroundAcceptance: ((Sample) -> Boolean)? = null
    private var activeNearestAcceptance: ((Sample) -> Boolean)? = null

    override fun complete(candidate: Sample, cancellation: ExecutionControl): Completion =
        withHeld(candidate, cancellation) { completeHolding(candidate, it, cancellation) }

    fun nearest(candidate: Sample, cancellation: ExecutionControl): Completion =
        withHeld(candidate, cancellation) { nearestTo(candidate, it, cancellation) }

    override fun openCompletion(candidate: Sample, cancellation: ExecutionControl): WorkCursor<Completion>? =
        WorkCursor {
            val discrete = discreteRows.decide(candidate, cancellation)
            if (discrete !is Completion.Witness) return@WorkCursor discrete
            var charged = 0L
            val heldReals = held(cancellation.counting { charged += it })
            val heldWork = discrete.work + if (charged == 0L) 0L else lpWorkToMoves(charged.toDouble())
            if (heldReals == null) return@WorkCursor Completion.Undecided(heldWork)
            val checked = checkPoint(candidate, cancellation)
            if (checked is Completion.Witness) return@WorkCursor checked.after(heldWork)
            if (cancellation()) return@WorkCursor Completion.Undecided(heldWork + checked.work)
            var work = heldWork + checked.work
            if (heldReals.size < problem.numRealVars) {
                val kept = completeAroundCursor(candidate, heldReals, cancellation).after(work)
                if (kept is Completion.Witness) return@WorkCursor kept
                work = kept.work
                if (cancellation()) return@WorkCursor Completion.Undecided(work)
            }
            nearestToCursor(candidate, heldReals, cancellation).after(work)
        }

    override fun nearestCompletion(): ResumableCandidateCompletion = object : ResumableCandidateCompletion {
        override fun complete(candidate: Sample, cancellation: ExecutionControl): Completion =
            nearest(candidate, cancellation)

        override fun openCompletion(candidate: Sample, cancellation: ExecutionControl): WorkCursor<Completion>? =
            WorkCursor {
                val discrete = discreteRows.decide(candidate, cancellation)
                if (discrete !is Completion.Witness) return@WorkCursor discrete
                var charged = 0L
                val heldReals = held(cancellation.counting { charged += it })
                val heldWork = discrete.work +
                    if (charged == 0L) 0L else lpWorkToMoves(charged.toDouble())
                if (heldReals == null) return@WorkCursor Completion.Undecided(heldWork)
                nearestToCursor(candidate, heldReals, cancellation).after(heldWork)
            }
    }

    override fun close() {
        aroundLeaf?.close()
        aroundLeaf = null
        nearestCache?.leaf?.close()
        nearestCache = null
    }

    private inline fun withHeld(
        candidate: Sample,
        cancellation: ExecutionControl,
        complete: (IntArray) -> Completion,
    ): Completion {
        val discrete = discreteRows.decide(candidate, cancellation)
        if (discrete !is Completion.Witness) return discrete
        var charged = 0L
        val held = held(cancellation.counting { charged += it })
        val work = discrete.work + if (charged == 0L) 0L else lpWorkToMoves(charged.toDouble())
        return if (held == null) Completion.Undecided(work) else complete(held).after(work)
    }

    private fun completeHolding(candidate: Sample, held: IntArray, cancellation: ExecutionControl): Completion {
        // The candidate's own coordinates often complete it, and checking them solves nothing.
        val checked = checkPoint(candidate, cancellation)
        if (checked is Completion.Witness) return checked
        if (cancellation()) return Completion.Undecided(checked.work)
        var work = checked.work
        if (held.size < problem.numRealVars) {
            val kept = completeAround(candidate, held, cancellation).after(work)
            if (kept is Completion.Witness) return kept
            work = kept.work
            if (cancellation()) return Completion.Undecided(work)
        }
        return nearestTo(candidate, held, cancellation).after(work)
    }

    private fun reusableNearestLeaf(targets: IntArray): LeafRealCompletion {
        nearestCache?.takeIf { it.targets.contentEquals(targets) }?.let { return it.leaf }
        nearestCache?.leaf?.close()
        val count = problem.numRealVars
        val k = targets.size
        val view = if (k == 0) problem else {
            val rows = ArrayList<Factor>(2 * k)
            for (position in targets.indices) {
                val real = targets[position]
                val dev = count + position
                val pin = count + k + position
                rows += Linear(
                    emptyIntArray(), emptyDoubleArray(),
                    intArrayOf(real, dev, pin), doubleArrayOf(1.0, -1.0, -1.0), LinearOp.LE, 0.0,
                )
                rows += Linear(
                    emptyIntArray(), emptyDoubleArray(),
                    intArrayOf(real, dev, pin), doubleArrayOf(1.0, 1.0, -1.0), LinearOp.GE, 0.0,
                )
            }
            problem.withAdditionalOpenReals(2 * k).withFactors(problem.factors + rows)
        }
        val objective = if (k == 0) null else LinearObjective(
            realCoefficients = DoubleArray(count + 2 * k) { if (it in count until count + k) 1.0 else 0.0 },
        )
        val acceptance = if (isNumerical) {
            FiniteSourceAcceptance({ activeNearestAcceptance?.invoke(it) == true }, permitsToleranceOptimum = true)
        } else null
        return leaf(view, objective, acceptance).also { nearestCache = NearestCache(targets.copyOf(), it) }
    }

    private fun reusableAroundLeaf(): LeafRealCompletion = aroundLeaf ?: run {
        val acceptance = if (isNumerical) {
            FiniteSourceAcceptance({ activeAroundAcceptance?.invoke(it) == true }, permitsToleranceOptimum = true)
        } else null
        leaf(problem, null, acceptance).also { aroundLeaf = it }
    }

    private fun nearestPins(candidate: Sample, targets: IntArray): DoubleArray? {
        val k = targets.size
        if (k == 0) return null
        val count = problem.numRealVars
        return DoubleArray(count + 2 * k) { Double.NaN }.also { pins ->
            for (position in targets.indices) {
                pins[count + k + position] = candidate.approximateRealValue(targets[position])
            }
        }
    }

    private fun aroundPins(candidate: Sample, held: IntArray): DoubleArray =
        DoubleArray(problem.numRealVars) { Double.NaN }.also { pins ->
            for (real in held) pins[real] = candidate.approximateRealValue(real)
        }

    private fun finishNearest(
        candidate: Sample,
        completed: Completion,
        pinned: IntArray,
        acceptance: FiniteSourceAcceptance?,
        cancellation: ExecutionControl,
    ): Completion {
        val count = problem.numRealVars
        return when (completed) {
            is Completion.Witness -> {
                val exact = completed.sample.exactReals?.subList(0, count)
                val point = candidate.copy(reals = completed.sample.reals.copyOf(count))
                when {
                    acceptance != null -> accept(point, acceptance, completed.work)
                    exact != null -> verified(point.copy(exactReals = exact), pinned, completed.work, cancellation)
                    else -> Completion.Undecided(completed.work)
                }
            }

            // With an operand pinned the LP refutes only that value of it.
            is Completion.Refuted -> if (pinned.isNotEmpty()) Completion.Undecided(completed.work)
            else Completion.Refuted(
                completed.factors.filter { it < problem.numFactors }.toIntArray(), completed.work,
            )

            is Completion.Undecided -> completed
        }
    }

    private fun buildOneOffNearestView(
        candidate: Sample,
        targets: IntArray,
        source: Problem,
    ): Pair<Problem, LinearObjective> {
        val count = problem.numRealVars
        val rows = ArrayList<Factor>(2 * targets.size)
        for ((position, real) in targets.withIndex()) {
            val value = candidate.approximateRealValue(real)
            val terms = intArrayOf(real, count + position)
            rows += Linear(emptyIntArray(), emptyDoubleArray(), terms, doubleArrayOf(1.0, -1.0), LinearOp.LE, value)
            rows += Linear(emptyIntArray(), emptyDoubleArray(), terms, doubleArrayOf(1.0, 1.0), LinearOp.GE, value)
        }
        val view = if (rows.isEmpty()) source else {
            source.withAdditionalOpenReals(targets.size).withFactors(source.factors + rows)
        }
        val costs = DoubleArray(count + targets.size) { if (it < count) 0.0 else 1.0 }
        return view to LinearObjective(realCoefficients = costs)
    }

    // The completion of the candidate's discrete part with the least total distance from its held coordinates. An LP
    // cannot read a product or power of open columns, so one operand of each keeps its value here.
    private fun nearestTo(candidate: Sample, held: IntArray, cancellation: ExecutionControl): Completion {
        val targets = held.filter { candidate.approximateRealValue(it).isFinite() }.toIntArray()
        val pinned = curvedOperands(candidate)
        val acceptance = capturedRealAcceptance(problem, cancellation)
        val count = problem.numRealVars
        fun sourcePoint(reals: DoubleArray) = candidate.copy(reals = reals.copyOf(count))
        if (pinned.isEmpty() && canReuseNearest) {
            val reusable = reusableNearestLeaf(targets)
            val pins = nearestPins(candidate, targets)
            activeNearestAcceptance = acceptance?.let { check -> { check(sourcePoint(it.reals)) } }
            val completed = try {
                reusable.complete(candidate, cancellation, pins)
            } finally {
                activeNearestAcceptance = null
            }
            return finishNearest(candidate, completed, pinned, acceptance, cancellation)
        }
        val pinning = pinning(candidate, pinned, numerical = acceptance != null, cancellation)
        val source = pinning.view ?: return Completion.Undecided(pinning.work)
        val (view, objective) = buildOneOffNearestView(candidate, targets, source)
        val accepts = acceptance?.let { check ->
            FiniteSourceAcceptance({ check(sourcePoint(it.reals)) }, permitsToleranceOptimum = true)
        }
        val completed = leaf(view, objective, accepts).use { it.complete(candidate, cancellation) }.after(pinning.work)
        return finishNearest(candidate, completed, pinned, acceptance, cancellation)
    }

    private suspend fun WorkCursor<Completion>.nearestToCursor(
        candidate: Sample,
        held: IntArray,
        cancellation: ExecutionControl,
    ): Completion {
        val targets = held.filter { candidate.approximateRealValue(it).isFinite() }.toIntArray()
        val pinned = curvedOperands(candidate)
        val acceptance = capturedRealAcceptance(problem, cancellation)
        val count = problem.numRealVars
        fun sourcePoint(reals: DoubleArray) = candidate.copy(reals = reals.copyOf(count))
        if (pinned.isEmpty() && canReuseNearest) {
            val reusable = reusableNearestLeaf(targets)
            val pins = nearestPins(candidate, targets)
            activeNearestAcceptance = acceptance?.let { check -> { check(sourcePoint(it.reals)) } }
            val completed = try {
                reusable.openContinuous(candidate, cancellation, pins)?.let { await(it) }
                    ?: reusable.complete(candidate, cancellation, pins)
            } finally {
                activeNearestAcceptance = null
            }
            return finishNearest(candidate, completed, pinned, acceptance, cancellation)
        }
        val pinning = pinning(candidate, pinned, numerical = acceptance != null, cancellation)
        val source = pinning.view ?: return Completion.Undecided(pinning.work)
        val (view, objective) = buildOneOffNearestView(candidate, targets, source)
        val accepts = acceptance?.let { check ->
            FiniteSourceAcceptance({ check(sourcePoint(it.reals)) }, permitsToleranceOptimum = true)
        }
        val completed = leaf(view, objective, accepts).use { oneOff ->
            oneOff.openContinuous(candidate, cancellation)?.let { await(it) }
                ?: oneOff.complete(candidate, cancellation)
        }.after(pinning.work)
        return finishNearest(candidate, completed, pinned, acceptance, cancellation)
    }

    // The relations alone decide the candidate's own coordinates.
    private fun checkPoint(candidate: Sample, cancellation: ExecutionControl): Completion {
        var charged = 0L
        val counted = cancellation.counting { charged += it }
        fun work() = lpWorkToMoves(charged.toDouble())
        val acceptance = capturedRealAcceptance(problem, counted)
        if (acceptance != null) {
            val accepted = acceptance(candidate)
            return if (accepted) Completion.Witness(candidate, work()) else Completion.Refuted(work = work())
        }
        val point = candidate.exactly() ?: return Completion.Refuted(work = work())
        return when (verifyRealCoordinates(problem, point, counted)) {
            is Verification.Accepted -> Completion.Witness(point, work())
            is Verification.Rejected -> Completion.Refuted(work = work())
            is Verification.Indeterminate -> Completion.Undecided(work())
        }
    }

    private fun finishAround(
        candidate: Sample,
        held: IntArray,
        completed: Completion,
        acceptance: FiniteSourceAcceptance?,
        cancellation: ExecutionControl,
    ): Completion {
        if (completed !is Completion.Witness) return completed
        val sample = completed.sample
        if (acceptance != null) {
            // A float LP can return a fixed column off by its tolerance.
            val reals = sample.reals
            for (real in held) reals[real] = candidate.approximateRealValue(real)
            return accept(candidate.copy(reals = reals), acceptance, completed.work)
        }
        val exact = sample.exactReals
        val unmoved = held.all { exact?.get(it) == BigFraction.ofDouble(candidate.approximateRealValue(it)) }
        return if (exact != null && unmoved) verified(sample, held, completed.work, cancellation)
        else Completion.Undecided(completed.work)
    }

    // The completion of the coordinates that are not held, with the held ones fixed.
    private fun completeAround(candidate: Sample, held: IntArray, cancellation: ExecutionControl): Completion {
        for (real in held) {
            val value = candidate.approximateRealValue(real)
            if (!(value >= problem.realLower[real] && value <= problem.realUpper[real])) {
                return Completion.Refuted(work = 1L)
            }
        }
        val acceptance = capturedRealAcceptance(problem, cancellation)
        if (canReuseAround) {
            val reusable = reusableAroundLeaf()
            val pins = aroundPins(candidate, held)
            activeAroundAcceptance = acceptance
            val completed = try {
                reusable.complete(candidate, cancellation, pins)
            } finally {
                activeAroundAcceptance = null
            }
            return finishAround(candidate, held, completed, acceptance, cancellation)
        }
        val pinning = pinning(candidate, held, numerical = acceptance != null, cancellation)
        val view = pinning.view ?: return Completion.Undecided(pinning.work)
        val completed = leaf(view, null, acceptance).use { it.complete(candidate, cancellation) }.after(pinning.work)
        return finishAround(candidate, held, completed, acceptance, cancellation)
    }

    private suspend fun WorkCursor<Completion>.completeAroundCursor(
        candidate: Sample,
        held: IntArray,
        cancellation: ExecutionControl,
    ): Completion {
        for (real in held) {
            val value = candidate.approximateRealValue(real)
            if (!(value >= problem.realLower[real] && value <= problem.realUpper[real])) {
                return Completion.Refuted(work = 1L)
            }
        }
        val acceptance = capturedRealAcceptance(problem, cancellation)
        if (canReuseAround) {
            val reusable = reusableAroundLeaf()
            val pins = aroundPins(candidate, held)
            activeAroundAcceptance = acceptance
            val completed = try {
                reusable.openContinuous(candidate, cancellation, pins)?.let { await(it) }
                    ?: reusable.complete(candidate, cancellation, pins)
            } finally {
                activeAroundAcceptance = null
            }
            return finishAround(candidate, held, completed, acceptance, cancellation)
        }
        val pinning = pinning(candidate, held, numerical = acceptance != null, cancellation)
        val view = pinning.view ?: return Completion.Undecided(pinning.work)
        val completed = leaf(view, null, acceptance).use { oneOff ->
            oneOff.openContinuous(candidate, cancellation)?.let { await(it) }
                ?: oneOff.complete(candidate, cancellation)
        }.after(pinning.work)
        return finishAround(candidate, held, completed, acceptance, cancellation)
    }

    // An exact point of a view that pins coordinates, checked against the relations the view restated.
    private fun verified(point: Sample, pinned: IntArray, work: Long, cancellation: ExecutionControl): Completion {
        val decided = pinned.isEmpty() ||
            verifyRealCoordinates(problem, point, cancellation) is Verification.Accepted
        return if (decided) Completion.Witness(point, work) else Completion.Undecided(work)
    }

    // The model with the pinned columns at the candidate's values and the moves that took; no view when cancelled.
    private fun pinning(
        candidate: Sample,
        pinned: IntArray,
        numerical: Boolean,
        cancellation: ExecutionControl,
    ): Pinning {
        var charged = 0L
        val view = problem.pinning(candidate, pinned, numerical, cancellation.counting { charged += it })
        return Pinning(view, if (charged == 0L) 0L else lpWorkToMoves(charged.toDouble()))
    }

    private class Pinning(val view: Problem?, val work: Long)

    // One operand of each product and power over real columns, where the candidate has it within its bounds.
    private fun curvedOperands(candidate: Sample): IntArray {
        val operands = IntHashSet()
        for (factor in problem.factors) {
            val curve = curveOf(factor) ?: continue
            if (curve.operand in operands || curve.other in operands) continue
            val value = candidate.approximateRealValue(curve.operand)
            val inBounds = value >= problem.realLower[curve.operand] && value <= problem.realUpper[curve.operand]
            if (value.isFinite() && inBounds) operands.add(curve.operand)
        }
        return operands.toIntArray()
    }

    private fun accept(point: Sample, acceptance: FiniteSourceAcceptance, work: Long): Completion =
        if (acceptance(point)) Completion.Witness(point, work) else Completion.Undecided(work)

    private fun leaf(view: Problem, objective: LinearObjective?, acceptance: FiniteSourceAcceptance?) =
        if (lpContext == null) {
            LeafRealCompletion(view, objective, acceptance, encoders = encoders.forEngineView(view))
        } else {
            LeafRealCompletion(
                view,
                objective,
                acceptance,
                context = lpContext,
                encoders = encoders.forEngineView(view),
            )
        }
}

// The model with the pinned columns fixed at the candidate's values, and each product and power that reads one stated
// as the linear row those values leave. Null when the control stops it.
private fun Problem.pinning(
    candidate: Sample,
    pinned: IntArray,
    numerical: Boolean,
    stop: ExecutionControl,
): Problem? {
    if (pinned.isEmpty()) return this
    val lower = realLower.copyOf()
    val upper = realUpper.copyOf()
    val fixed = BooleanArray(numRealVars)
    for (real in pinned) {
        lower[real] = candidate.approximateRealValue(real)
        upper[real] = lower[real]
        fixed[real] = true
    }
    val restated = Array(numFactors) { factors[it] }
    var changed = false
    for (id in restated.indices) {
        val curve = curveOf(restated[id]) ?: continue
        val row = curve.rowAt(fixed, candidate, numerical, stop)
        if (stop()) return null
        if (row == null) continue
        restated[id] = row
        changed = true
    }
    val bounded = withRealBounds(lower, upper)
    return if (changed) bounded.withFactors(restated) else bounded
}

// `result = operand * other`, or `result = operand^exponent` with other the same column.
private class Curve(val operand: Int, val other: Int, val exponent: Int, val result: Int) {
    // The row left when an operand is fixed, or null when neither is or no number can hold the power.
    fun rowAt(fixed: BooleanArray, candidate: Sample, numerical: Boolean, stop: ExecutionControl): Factor? {
        val known = if (fixed[operand]) operand else if (fixed[other]) other else return null
        val open = if (known == operand) other else operand
        if (open == result) return null
        val value = BigFraction.ofDouble(candidate.approximateRealValue(known)) ?: return null
        val terms = intArrayOf(Term.ofRealVar(result), Term.ofRealVar(open))
        if (open != known) {
            return Linear.exact(terms, listOf(BigFraction.ONE, value.negated()), LinearOp.EQ, BigFraction.ZERO)
        }
        // A float LP reads the row, so its power needs no more than binary64 under a tolerance.
        val power = (if (numerical) BigFraction.ofDouble(value.toDouble().pow(exponent))
        else exactPower(value, exponent, stop)) ?: return null
        return Linear.exact(terms.copyOf(1), listOf(BigFraction.ONE), LinearOp.EQ, power)
    }
}

// `value^exponent` by repeated squaring, or null when the control stops it or a fraction cannot hold the result. The
// products grow with the exponent, so each is charged by its width and polls the control.
private fun exactPower(value: BigFraction, exponent: Int, stop: ExecutionControl): BigFraction? {
    if (exponent == 0 || value == BigFraction.ONE) return BigFraction.ONE
    if (value.isZero) return BigFraction.ZERO
    if (value == BigFraction.MINUS_ONE) return if (exponent and 1 == 0) BigFraction.ONE else BigFraction.MINUS_ONE
    if ((value.maxBitLength() - 1L) * exponent >= Int.MAX_VALUE) return null
    // The parts of a reduced fraction stay coprime under powers, so reducing once at the end is enough.
    val numerator = exactPower(value.num, exponent, stop) ?: return null
    val denominator = exactPower(value.den, exponent, stop) ?: return null
    return BigFraction.of(numerator, denominator)
}

private fun exactPower(value: BigInt, exponent: Int, stop: ExecutionControl): BigInt? {
    if (value == BIG_ONE) return BIG_ONE
    fun product(left: BigInt, right: BigInt): BigInt? {
        val width = left.magnitudeBitLength().toLong() + right.magnitudeBitLength()
        stop.charge(width)
        return if (stop() || width > Int.MAX_VALUE) null else left * right
    }
    return powerBySquaring(value, BIG_ONE, exponent, step = {}) { left, right -> product(left, right) ?: return null }
}

// The product or power over real columns that a factor states. A product with finite choices has an LP form already.
private fun curveOf(factor: Factor): Curve? = when (factor) {
    is Product -> if (!factor.isReal || factor.finiteChoices != null) null
    else Curve(factor.a, factor.b, 2, factor.result)
    is Power -> {
        val base = factor.base as? Power.Coordinate.Real
        val result = factor.result as? Power.Coordinate.Real
        if (base == null || result == null) null
        else Curve(base.id.index, base.id.index, factor.exponent, result.id.index)
    }
    else -> null
}
