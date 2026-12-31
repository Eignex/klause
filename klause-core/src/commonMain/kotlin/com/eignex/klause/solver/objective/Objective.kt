package com.eignex.klause.solver.objective

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.BooleanSourceLayout
import com.eignex.klause.ir.LinearObjectiveCoefficients
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Sample
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.concurrent.Mutex
import com.eignex.util.concurrent.guarded
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.mulExactOrNull
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLongExact
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.jvm.JvmOverloads

/**
 * A score of an assignment; lower is better. [evaluate] on a [Sample] is the canonical value of a feasible
 * point: every engine reports and compares that value, so it must return the same result for the same sample
 * throughout one solve. A non-finite value marks a point that cannot become an incumbent.
 *
 * An optimizer searches a [LinearObjective] through its exact coefficients and any
 * other implementation through its score alone, where an optimum is proved only by covering every assignment
 * or by a [BoundedObjective].
 */
fun interface Objective {
    /** Canonical objective value of [sample]; lower is better. */
    fun evaluate(sample: Sample): Double

    /** Objective value of the live [assignment]; lower is better. Hot implementations override the
     *  default to avoid its per-call snapshot copy. */
    fun evaluate(assignment: Assignment): Double = evaluate(assignment.snapshot())
}

/**
 * An [Objective] that also says which feasible points may be reported. A point [admits] rejects stays a valid
 * search state: an engine may score it and search around it, but never returns it, takes a cutoff from its
 * score or counts it toward a proof. An optimum is the best admitted point.
 */
interface SelectiveObjective : Objective {
    /** Whether feasible [sample] may become an incumbent; the same answer for the same sample throughout one
     *  solve. */
    fun admits(sample: Sample): Boolean
}

// How a score reads the points of a reduced model in the coordinates of the model its caller stated.
@InternalKlauseApi
interface ScoreLift {
    // Whether a variable id may name something else in the reduced model, which a per-move change cannot follow.
    val movesColumns: Boolean

    // The source point [sample] stands for, or null when it leaves a declared source domain. Only a search state that
    // breaks a constraint can, and a score is owed values inside the declared domains.
    fun lift(sample: Sample): Sample?

    // The reduced variables that determine [source], or null when any of them may.
    fun support(source: ObjectiveSupport): ObjectiveSupport?

    fun box(reduced: ObjectiveBox): LiftedBox
}

@InternalKlauseApi
interface LiftedBox : ObjectiveBox {
    // Whether every range the box handed out holds each point it stands for.
    val sound: Boolean
}

// The one place that dispatches on an objective's capabilities, so engines agree on every reported score. Guide scores
// only rank search states; incumbentScore alone values a point that is reported, shared or used as a cutoff.
//
// Engines that minimize one objective together share one scorer: it is itself an Objective, and an engine given it
// uses it as is. It passes one call at a time to an objective that is not a ConcurrentObjective, and holds the lock
// for that call alone, since the lock is not reentrant.
//
// With a [lift] the engines search a reduced model while the objective keeps reading source points.
@OptIn(ExperimentalAtomicApi::class)
@InternalKlauseApi
class ObjectiveScorer(
    val objective: Objective,
    private val lift: ScoreLift? = null,
) : Objective {
    private val gate = Mutex(concurrent = objective !is ConcurrentObjective)
    private val thrown = AtomicReference<Throwable?>(null)

    // Takes the first exception a caller's method threw since the last take. A portfolio retires an arm whose engine
    // fails, but a failing objective is the caller's own and ends the run.
    fun takeFailure(): Throwable? = thrown.exchange(null)

    @Suppress("TooGenericExceptionCaught") // the caller may throw anything, and it is rethrown untouched
    private inline fun <T> call(method: () -> T): T = try {
        gate.guarded(method)
    } catch (failure: Throwable) {
        thrown.compareAndSet(null, failure)
        throw failure
    }

    /** Exact per-move changes, preferred over scoring neighbours. */
    val incremental: IncrementalObjective? =
        (objective as? IncrementalObjective)?.takeUnless { lift?.movesColumns == true }?.let(::Changes)

    /** Variables the score reads, or null when it may read all of them. */
    val support: ObjectiveSupport?
        get() {
            val stated = if (objective is ScopedObjective) call { objective.support } else return null
            return if (lift == null) stated else lift.support(stated)
        }

    /** Whether some feasible points may be refused as incumbents. */
    val selects: Boolean get() = objective is SelectiveObjective

    val bounds: Boolean get() = objective is BoundedObjective

    /** Most samples [guideScores] takes, or 0 when neighbours are scored one at a time. */
    val batchLimit: Int
        get() {
            if (incremental != null || objective !is BatchObjective) return 0
            return call { objective.batchLimit }
                .also { require(it >= 1) { "batchLimit must be positive, got $it" } }
        }

    private fun lifted(sample: Sample): Sample? = if (lift == null) sample else lift.lift(sample)

    // The canonical value, so an engine that reads this objective like any other reports the score its peers compare.
    override fun evaluate(sample: Sample): Double {
        val point = lifted(sample) ?: return Double.POSITIVE_INFINITY
        return call { objective.evaluate(point) }
    }

    override fun evaluate(assignment: Assignment): Double =
        if (lift == null) call { objective.evaluate(assignment) } else evaluate(assignment.snapshot())

    fun admits(sample: Sample): Boolean {
        if (objective !is SelectiveObjective) return true
        val point = lifted(sample) ?: return false
        return call { objective.admits(point) }
    }

    fun lowerBound(box: ObjectiveBox): Double {
        if (objective !is BoundedObjective) return Double.NEGATIVE_INFINITY
        if (lift == null) return call { objective.lowerBound(box) }
        val view = lift.box(box)
        val bound = call { objective.lowerBound(view) }
        // A bound over ranges that miss a point of the box proves nothing.
        return if (view.sound) bound else Double.NEGATIVE_INFINITY
    }

    /** Canonical score of feasible [sample], or null when it cannot become an incumbent. */
    fun incumbentScore(sample: Sample): Double? {
        val point = lifted(sample) ?: return null
        if (objective is SelectiveObjective && !call { objective.admits(point) }) return null
        return call { objective.evaluate(point) }.takeIf(Double::isFinite)
    }

    /** Search guidance for [sample]: positive infinity stands for every non-finite score. */
    fun guideScore(sample: Sample): Double = finiteOrWorst(evaluate(sample))

    /** Search guidance for the live [assignment]. */
    fun guideScore(assignment: Assignment): Double = finiteOrWorst(evaluate(assignment))

    /** Search guidance for up to [batchLimit] samples in one batch call. */
    fun guideScores(samples: List<Sample>): DoubleArray {
        val scores = DoubleArray(samples.size) { Double.POSITIVE_INFINITY }
        val points = ArrayList<Sample>(samples.size)
        val slots = IntArrayList(samples.size)
        for (i in samples.indices) {
            points.add(lifted(samples[i]) ?: continue)
            slots.add(i)
        }
        if (points.isEmpty()) return scores
        val batch = DoubleArray(points.size)
        call { (objective as BatchObjective).evaluateBatch(points, batch) }
        for (i in batch.indices) scores[slots[i]] = finiteOrWorst(batch[i])
        return scores
    }

    private fun finiteOrWorst(score: Double): Double = if (score.isFinite()) score else Double.POSITIVE_INFINITY

    private inner class Changes(private val source: IncrementalObjective) : IncrementalObjective {
        override fun evaluate(sample: Sample): Double = this@ObjectiveScorer.evaluate(sample)

        override fun evaluate(assignment: Assignment): Double = this@ObjectiveScorer.evaluate(assignment)

        override fun deltaIfApplied(assignment: Assignment, move: Move): Double =
            call { source.deltaIfApplied(assignment, move) }
    }

    @InternalKlauseApi
    companion object {
        fun of(objective: Objective): ObjectiveScorer = objective as? ObjectiveScorer ?: ObjectiveScorer(objective)
    }
}

/**
 * An [Objective] that scores local-search moves without evaluating the neighbour. A caller's own objective may
 * implement it. Supplied through `LocalSearchParams.lsObjective`, it is a per-move
 * view of a linear objective and must agree with it at every feasible assignment so incumbents stay comparable
 * across engines.
 */
interface IncrementalObjective : Objective {
    /** Exact change in objective if [move] were applied to [assignment], without applying it. */
    fun deltaIfApplied(assignment: Assignment, move: Move): Double
}

/**
 * `Σ boolWeights(b) · bool(b) + Σ intCoefficients(i) · int(i) + Σ realCoefficients(r) · real(r) + constant`,
 * minimized. Integer coefficients let branch-and-bound bound and cut off in exact [Long] arithmetic.
 * [boolWeights] and [intCoefficients] index by original-problem variable id. Public coefficient
 * arrays are copied on input and export. [constant] is added to every value.
 */
class LinearObjective private constructor(
    constant: Long,
    boolWeightValues: LongArray,
    intCoefficientValues: LongArray,
    realCoefficientValues: DoubleArray,
) : LinearObjectiveCoefficients(constant, boolWeightValues, intCoefficientValues, realCoefficientValues), Objective {
    /** Capture coefficients, including LP-only real coefficients ignored by [evaluateLong]. */
    @JvmOverloads
    constructor(
        boolWeights: LongArray = emptyLongArray(),
        intCoefficients: LongArray = emptyLongArray(),
        constant: Long = 0L,
        realCoefficients: DoubleArray = emptyDoubleArray(),
    ) : this(constant, boolWeights.copyOf(), intCoefficients.copyOf(), realCoefficients.copyOf())

    @InternalKlauseApi
    constructor(spec: LinearObjectiveSpec) :
        this(spec.constant, spec.boolWeightValues, spec.intCoefficientValues, spec.realCoefficientValues)

    @InternalKlauseApi
    var booleanLayout: BooleanSourceLayout? = null
        private set

    private var sourceCost: ((Sample) -> BigFraction)? = null
    private var compactView: LinearObjective? = null

    @InternalKlauseApi
    val compactObjective: LinearObjective get() = compactView ?: this

    // The source and engine widths can coincide when private indicators fill the gaps.
    // Keep an explicit engine view so a deserialized source point always reads by source id.
    @InternalKlauseApi
    fun inBooleanLayout(
        layout: BooleanSourceLayout?,
        evaluateSource: ((Sample) -> BigFraction)? = null,
    ): LinearObjective = apply {
        booleanLayout = layout
        sourceCost = evaluateSource?.takeIf { layout != null }
        compactView = if (sourceCost == null) null else {
            LinearObjective(constant, boolWeightValues, intCoefficientValues, realCoefficientValues)
                .inBooleanLayout(layout)
        }
    }

    private fun denseCost(sample: Sample): BigFraction? {
        val cost = sourceCost ?: return null
        if (sample.numbered?.layout === booleanLayout) return null
        return if (sample.numBoolVars == booleanLayout?.declared) cost(sample) else null
    }

    private fun coordinates(sample: Sample): Sample {
        val numbered = sample.numbered ?: return sample
        return if (numbered.layout === booleanLayout) numbered.compact else sample
    }

    private var capturedSourcePairing: SourceObjectivePairing? = null
    private var capturedBinaryIntegerSource: BinaryIntegerObjectiveSource? = null

    @InternalKlauseApi
    val binaryIntegerSource: BinaryIntegerObjectiveSource? get() = capturedBinaryIntegerSource

    @InternalKlauseApi
    fun captureBinaryIntegerView(problem: Problem, objective: LinearObjective): LinearObjective = apply {
        capturedBinaryIntegerSource = BinaryIntegerObjectiveSource(problem, objective)
    }

    @InternalKlauseApi
    val sourcePairing: SourceObjectivePairing? get() = capturedSourcePairing

    /** Copy this objective, capturing every replacement coefficient buffer. */
    fun copy(
        boolWeights: LongArray = boolWeightValues,
        intCoefficients: LongArray = intCoefficientValues,
        constant: Long = this.constant,
        realCoefficients: DoubleArray = realCoefficientValues,
    ): LinearObjective = LinearObjective(boolWeights, intCoefficients, constant, realCoefficients).also {
        if (sourceCost != null && constant == this.constant && boolWeights.contentEquals(boolWeightValues) &&
            intCoefficients.contentEquals(intCoefficientValues) && realCoefficients.contentEquals(realCoefficientValues)
        ) {
            it.inBooleanLayout(booleanLayout, sourceCost)
        } else if (boolWeights === boolWeightValues) it.booleanLayout = booleanLayout
        it.capturedSourcePairing = capturedSourcePairing?.copied(this, it)
        it.capturedBinaryIntegerSource = capturedBinaryIntegerSource?.takeIf {
            constant == this.constant && sameObjectiveTerms(boolWeights, boolWeightValues) &&
                sameObjectiveTerms(intCoefficients, intCoefficientValues) &&
                realCoefficients.contentEquals(realCoefficientValues)
        }
    }

    @InternalKlauseApi
    fun paired(pairing: SourceObjectivePairing): LinearObjective =
        LinearObjective(boolWeightValues, intCoefficientValues, constant, realCoefficientValues).also {
            it.booleanLayout = booleanLayout
            it.capturedSourcePairing = pairing
            it.capturedBinaryIntegerSource = capturedBinaryIntegerSource
        }

    /**
     * This objective with every coefficient and the constant negated: minimizing it maximizes this one.
     * Throws [ArithmeticException] when any discrete coefficient or the constant is [Long.MIN_VALUE].
     */
    fun negated(): LinearObjective = LinearObjective(
        boolWeights = LongArray(boolWeightValues.size) { negateObjectiveLong(boolWeightValues[it]) },
        intCoefficients = LongArray(intCoefficientValues.size) { negateObjectiveLong(intCoefficientValues[it]) },
        constant = negateObjectiveLong(constant),
        realCoefficients = DoubleArray(realCoefficientValues.size) { -realCoefficientValues[it] },
    ).also {
        it.inBooleanLayout(booleanLayout, sourceCost?.let { cost -> { sample -> cost(sample).negated() } })
        it.capturedSourcePairing = capturedSourcePairing?.negated()
        it.capturedBinaryIntegerSource = capturedBinaryIntegerSource?.let { source ->
            BinaryIntegerObjectiveSource(source.problem, source.objective.negated())
        }
    }

    @InternalKlauseApi
    fun negatedOrNull(): LinearObjective? =
        if (constant == Long.MIN_VALUE ||
            boolWeightValues.any { it == Long.MIN_VALUE } ||
            intCoefficientValues.any { it == Long.MIN_VALUE }
        ) {
            null
        } else {
            negated()
        }

    /** Exact integer objective value of [sample]; lower is better. Throws on 64-bit overflow. */
    fun evaluateLong(sample: Sample): Long =
        denseCost(sample)?.num?.toObjectiveLong()
            ?: discreteSumOrNull(sample) ?: wideDiscreteBigInt(sample).toObjectiveLong()

    /** Exact value of [sample], using certified real values when present and binary64 coefficients. */
    fun evaluateExact(sample: Sample): BigFraction {
        denseCost(sample)?.let { return it }
        val point = coordinates(sample)
        var total = bigIntOf(constant)
        for (v in intCoefficientValues.indices) {
            if (intCoefficientValues[v] == 0L) continue
            total += bigIntOf(intCoefficientValues[v]) * sample.exactIntValue(v)
        }
        for (b in boolWeightValues.indices) {
            if (boolWeightValues[b] != 0L && point.boolValue(b)) total += bigIntOf(boolWeightValues[b])
        }
        var value = BigFraction.ofInteger(total)
        for (r in realCoefficientValues.indices) {
            val c = realCoefficientValues[r]
            if (c == 0.0) continue
            val symbolic = sample.symbolicReals?.get(r)
            val x = sample.exactReals?.get(r) ?: sample.algebraicReals?.get(r)?.rational ?: if (symbolic != null) {
                requireNotNull(symbolic.rational) { "a symbolic objective coordinate requires exact real arithmetic" }
            } else checkNotNull(BigFraction.ofDouble(sample.approximateRealValue(r)))
            value += checkNotNull(BigFraction.ofDouble(c)) * x
        }
        return value
    }

    override fun evaluate(sample: Sample): Double {
        denseCost(sample)?.let { return it.toDouble() }
        if (sample.exactInts != null) return evaluateExact(sample).toDouble()
        // A discrete sum past the 64-bit range is summed exactly and rounded once, rather than wrapping.
        var total = (discreteSumOrNull(sample) ?: wideDiscreteBigInt(sample).toDouble()).toDouble()
        for (r in 0 until minOf(sample.numRealVars, realCoefficientValues.size)) {
            total += realCoefficientValues[r] * sample.approximateRealValue(r)
        }
        return total
    }

    /** Exact integer objective value of the live [assignment], read in place without a copy. */
    fun evaluateLong(assignment: Assignment): Long {
        if (sourceCost != null) return evaluateLong(assignment.snapshot())
        return discreteSumOrNull(assignment) ?: wideDiscreteBigInt(assignment).toObjectiveLong()
    }

    override fun evaluate(assignment: Assignment): Double {
        if (sourceCost != null) return evaluate(assignment.snapshot())
        var total = (discreteSumOrNull(assignment) ?: wideDiscreteBigInt(assignment).toDouble()).toDouble()
        for (r in 0 until minOf(assignment.numRealVars, realCoefficientValues.size)) {
            total += realCoefficientValues[r] * assignment.realValue(r)
        }
        return total
    }

    private fun discreteSumOrNull(sample: Sample): Long? =
        coordinates(sample).let { discreteSumOrNull(it.numBoolVars, it.numIntVars, it::boolValue, it::intValue) }

    private fun discreteSumOrNull(assignment: Assignment): Long? =
        discreteSumOrNull(assignment.numBoolVars, assignment.numIntVars, assignment::boolValue, assignment::intValue)

    private fun wideDiscreteBigInt(sample: Sample): BigInt =
        coordinates(sample).let { wideDiscreteBigInt(it.numBoolVars, it.numIntVars, it::boolValue, it::intValue) }

    private fun wideDiscreteBigInt(assignment: Assignment): BigInt =
        wideDiscreteBigInt(assignment.numBoolVars, assignment.numIntVars, assignment::boolValue, assignment::intValue)

    // Null when a product or partial sum leaves the 64-bit range.
    private inline fun discreteSumOrNull(
        numBools: Int, numInts: Int, boolValue: (Int) -> Boolean, intValue: (Int) -> Long,
    ): Long? {
        var total = constant
        for (b in 0 until minOf(numBools, boolWeightValues.size)) {
            if (boolValue(b)) total = addExactOrNull(total, boolWeightValues[b]) ?: return null
        }
        for (i in 0 until minOf(numInts, intCoefficientValues.size)) {
            val c = intCoefficientValues[i]
            val x = intValue(i)
            if (c == 0L || x == 0L) continue
            val term = if (fitsHalf(c) && fitsHalf(x)) c * x else mulExactOrNull(c, x) ?: return null
            total = addExactOrNull(total, term) ?: return null
        }
        return total
    }

    private inline fun wideDiscreteBigInt(
        numBools: Int, numInts: Int, boolValue: (Int) -> Boolean, intValue: (Int) -> Long,
    ): BigInt {
        var total = bigIntOf(constant)
        for (b in 0 until minOf(numBools, boolWeightValues.size)) {
            if (boolValue(b)) total += bigIntOf(boolWeightValues[b])
        }
        for (i in 0 until minOf(numInts, intCoefficientValues.size)) {
            total += bigIntOf(intCoefficientValues[i]) * bigIntOf(intValue(i))
        }
        return total
    }

    /**
     * The single integer variable this objective optimises, with the direction given by its coefficient's
     * sign, or null when the objective has any other term. Branch-and-bound posts each incumbent's bound
     * onto that variable.
     */
    fun singleIntObjective(): SingleIntObjective? {
        if (boolWeightValues.any { it != 0L }) return null
        // Callers treat the variable as the whole objective: LP bounding posts its relaxation bound, taken
        // over real columns too, onto it, which would refute a feasible model whose reals carry cost.
        if (realCoefficientValues.any { it != 0.0 }) return null
        var found = -1
        for (i in intCoefficientValues.indices) {
            if (intCoefficientValues[i] == 0L) continue
            if (found >= 0) return null
            found = i
        }
        if (found < 0) return null
        return SingleIntObjective(found, ascending = intCoefficientValues[found] > 0L)
    }
}

/** A [LinearObjective] that minimises [varId] when [ascending], else maximises it. */
data class SingleIntObjective(val varId: Int, val ascending: Boolean)

/** Expose a lowered objective's captured coefficients to engine evaluation and bounding. */
fun LinearObjectiveSpec.toLinearObjective(): LinearObjective = LinearObjective(this)

private fun BigInt.toObjectiveLong(): Long =
    if (fitsLong()) toLongExact() else throw ArithmeticException("objective value $this exceeds 64-bit integer range")

private fun negateObjectiveLong(value: Long): Long =
    if (value == Long.MIN_VALUE) {
        throw ArithmeticException("objective coefficient $value cannot be negated in 64-bit integer range")
    } else {
        -value
    }

// A product of two 31-bit values cannot leave the 64-bit range.
private fun fitsHalf(v: Long): Boolean = v in -HALF_RANGE..HALF_RANGE

private const val HALF_RANGE: Long = (1L shl 31) - 1

private fun sameObjectiveTerms(left: LongArray, right: LongArray): Boolean {
    for (index in 0 until maxOf(left.size, right.size)) {
        if (left.getOrElse(index) { 0L } != right.getOrElse(index) { 0L }) return false
    }
    return true
}
