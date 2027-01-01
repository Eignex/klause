package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.certifiedTightVariableBound
import com.eignex.klause.lp.engine.columnNeighborhood
import com.eignex.klause.lp.engine.lowerBoundAsDouble
import com.eignex.klause.lp.engine.numericalVariableBound
import com.eignex.klause.lp.engine.rowIndex
import com.eignex.klause.lp.engine.upperBoundAsDouble
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.numeric.ceilDivOrNull
import com.eignex.klause.util.numeric.floorDivOrNull
import com.eignex.klause.util.numeric.productUp
import com.eignex.klause.util.numeric.sumUp
import com.eignex.klause.util.numeric.termDown
import com.eignex.klause.util.numeric.termUp
import com.eignex.klause.util.rows.RowActivityEnd
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextUp

// A `null` side is genuinely open (±∞).
@InternalKlauseApi
class OpenIntBounds(val lo: Long?, val hi: Long?) {
    val openSides: Int get() = (if (lo == null) 1 else 0) + (if (hi == null) 1 else 0)
}

// `bounds` never carries a crossed pair: a crossing is reported through `refuted` and the pair left at the
// singleton where the sides met, so every consumer still reads a valid domain.
@InternalKlauseApi
class TightenedIntBounds(val bounds: Array<OpenIntBounds>, val refuted: Boolean = false)

// Optimization-based bound tightening: closes open integer sides from the LP relaxation's extremes. A side
// the LP leaves unbounded stays `null` for the caller to clamp.
//
// Sound over genuine ±∞ because open sides enter the LP open via `LpBuilder.addFreeVar`, so this must run before
// finite domains are committed. An interval prefilter closes the sides a single row implies first. The LP is built
// once and each remaining side re-solves it with a single ±1 cost, so the basis stays primal-feasible and
// factorizations are reused. Each LP bound is derived over the prefiltered bounds only.
//
// Gleixner, Berthold, Müller and Weltge, "Three enhancements for optimization-based bound tightening",
// J. Global Optimization 67 (2017), https://doi.org/10.1007/s10898-016-0450-4.
@Suppress("LongParameterList", "ReturnCount")
@InternalKlauseApi
fun tightenOpenIntBounds(
    bounds: Array<OpenIntBounds>,
    constraints: List<Linear>,
    cancellation: ExecutionControl = ExecutionControl.Never,
    realConstraints: List<Linear> = emptyList(),
    realLower: DoubleArray = emptyDoubleArray(),
    realUpper: DoubleArray = emptyDoubleArray(),
    observer: LpCertificationObserver? = null,
    context: LpSolveContext = LpSolveContext.Production,
    tuning: LpTuning = LpTuning.DEFAULT,
    sourceTolerance: SourceTolerance? = null,
): TightenedIntBounds {
    val n = bounds.size
    val numericalMode = context.numericalDeductions
    val absTol = if (numericalMode) {
        maxOf(context.feasibilityTolerance, sourceTolerance?.absolute?.toDouble() ?: 0.0)
    } else {
        0.0
    }
    val relTol = if (numericalMode) sourceTolerance?.relative?.toDouble() ?: 0.0 else 0.0
    if (numericalMode && (!absTol.isFinite() || !relTol.isFinite())) {
        return TightenedIntBounds(bounds.copyOf(), refuted = false)
    }
    // The prefilter tightens these real boxes in place, outward-rounded; the LP pass starts from them.
    var maxReal = realLower.size
    for (f in realConstraints) for (rv in f.realVars) if (rv + 1 > maxReal) maxReal = rv + 1
    val rLo = DoubleArray(maxReal) { realLower.getOrNull(it) ?: Double.NEGATIVE_INFINITY }
    val rUp = DoubleArray(maxReal) { realUpper.getOrNull(it) ?: Double.POSITIVE_INFINITY }
    val prefiltered = fbbtTightenOpenIntBounds(
        bounds, constraints, cancellation, realConstraints, rLo, rUp, tuning.fbbtMaxPasses,
        numericalMode = numericalMode, absTol = absTol, relTol = relTol,
    )
    if (prefiltered.refuted) return prefiltered
    val work = prefiltered.bounds
    if (work.none { it.lo == null || it.hi == null }) return prefiltered
    // A positive relative row tolerance grows with open variables' activity, so an un-widened LP cannot bound them.
    if (numericalMode && relTol > 0.0) return prefiltered
    if (cancellation()) return prefiltered

    val rx = openRelaxation(work, constraints, realConstraints, rLo, rUp)
    val builder = rx.builder
    val col = rx.col
    val base = try {
        builder.build(Sense.MINIMIZE)
    } catch (_: CheckedLongOverflowException) {
        return prefiltered
    }

    // The full basis factorization is one uninterruptible call, superlinear in rows. A whole-row subset is
    // a pure relaxation, so neighborhood bounds stay valid on the full model.
    if (base.m > tuning.obbtMaxLpRows) {
        return TightenedIntBounds(
            tightenByNeighborhoodProbes(base, work, col, cancellation, observer, context, tuning, absTol),
        )
    }

    var solves = 0
    LpProbeSolver(base, cancellation, observer, context).use { probes ->
        for (v in 0 until n) {
            if (cancellation() || solves >= tuning.obbtMaxSideSolves) break
            val cur = work[v]
            if (cur.lo != null && cur.hi != null) continue
            solves += cur.openSides
            work[v] = probes.closeOpenSides(cur, base, col[v], cancellation, observer, context, absTol)
        }
    }
    return TightenedIntBounds(work)
}

// Bounds transfer soundly because a neighborhood drops whole rows only (see `LpNeighborhood`).
@Suppress("LongParameterList")
private fun tightenByNeighborhoodProbes(
    base: LpModel,
    work: Array<OpenIntBounds>,
    col: IntArray,
    cancellation: ExecutionControl,
    observer: LpCertificationObserver?,
    context: LpSolveContext,
    tuning: LpTuning,
    absTol: Double,
): Array<OpenIntBounds> {
    val rowIndex = base.rowIndex()
    var solves = 0
    for (v in work.indices) {
        if (cancellation() || solves >= tuning.obbtMaxSideSolves) break
        val cur = work[v]
        if (cur.lo != null && cur.hi != null) continue
        val nb = base.columnNeighborhood(intArrayOf(col[v]), tuning.obbtNeighborhoodRows, rowIndex)
        val p = nb.colOf(col[v])
        solves += cur.openSides
        work[v] = LpProbeSolver(nb.model, cancellation, observer, context).use { probes ->
            probes.closeOpenSides(cur, nb.model, p, cancellation, observer, context, absTol)
        }
    }
    return work
}

@Suppress("LongParameterList")
private fun LpProbeSolver.closeOpenSides(
    cur: OpenIntBounds,
    model: LpModel,
    column: Int,
    cancellation: ExecutionControl,
    observer: LpCertificationObserver?,
    context: LpSolveContext,
    absTol: Double,
): OpenIntBounds {
    var newHi = cur.hi
    var newLo = cur.lo
    for (maximize in booleanArrayOf(true, false)) {
        if (if (maximize) cur.hi != null else cur.lo != null) continue
        cancellation.charge(LP_CERTIFY_WORK_WEIGHT * certifyUnits(model))
        val (probed, result) = probe(column, maximize) ?: continue
        val bound = probed.probedVariableBound(result, maximize, observer, context, absTol)
        if (maximize) newHi = bound else newLo = bound
    }
    return probedBounds(cur, newLo, newHi)
}

private fun LpModel.probedVariableBound(
    result: FloatLpResult,
    maximize: Boolean,
    observer: LpCertificationObserver?,
    context: LpSolveContext,
    absTol: Double,
): Long? = if (context.numericalDeductions) {
    numericalVariableBound(result, maximize, observer, context.feasibilityTolerance, absTol)
} else {
    certifiedTightVariableBound(result, maximize, observer, context.certificationPolicy)
}

// A crossed pair would assert a refutation, and an LP probe is not the evidence for one, so a crossing
// probe bound is dropped and its side left open.
private fun probedBounds(cur: OpenIntBounds, newLo: Long?, newHi: Long?): OpenIntBounds =
    if (newLo == null || newHi == null || newLo <= newHi) {
        OpenIntBounds(newLo, newHi)
    } else {
        OpenIntBounds(if (cur.lo != null) newLo else null, if (cur.hi != null) newHi else null)
    }

// Feasibility-based bound tightening: interval propagation to a fixpoint, the prefilter that spares the LP
// pass every side a single row implies. In numerical mode every row propagates in binary64 widened by the
// source feasibility tolerance and never asserts a refutation; in exact mode pure-integer rows propagate
// exactly and mixed real rows propagate in outward-rounded double intervals.
@Suppress("LongParameterList", "CyclomaticComplexMethod")
private fun fbbtTightenOpenIntBounds(
    bounds: Array<OpenIntBounds>,
    constraints: List<Linear>,
    cancellation: ExecutionControl,
    realRows: List<Linear> = emptyList(),
    rLo: DoubleArray = emptyDoubleArray(),
    rUp: DoubleArray = emptyDoubleArray(),
    maxPasses: Int = LpTuning.DEFAULT.fbbtMaxPasses,
    numericalMode: Boolean = false,
    absTol: Double = 0.0,
    relTol: Double = 0.0,
): TightenedIntBounds {
    val n = bounds.size
    val b = MutableIntBounds(n)
    for (i in 0 until n) {
        bounds[i].lo?.let { b.setLo(i, it) }
        bounds[i].hi?.let { b.setHi(i, it) }
    }
    // `Linear` canonicalises GE to LE, and NE is not an interval bound.
    val rows = constraints.filter { it.op == LinearOp.LE || it.op == LinearOp.EQ }
    val mixed = realRows.filter { it.op == LinearOp.LE || it.op == LinearOp.GE || it.op == LinearOp.EQ }

    // Only a wholly exact propagation may assert the refutation.
    fun result() = if (numericalMode && b.crossed) {
        TightenedIntBounds(bounds.copyOf(), refuted = false)
    } else {
        TightenedIntBounds(
            Array(n) { OpenIntBounds(b.loOrNull(it), b.hiOrNull(it)) },
            refuted = b.crossed && mixed.isEmpty() && !numericalMode,
        )
    }
    if (rows.isEmpty() && mixed.isEmpty()) return result()
    val least = RowActivityEnd(greatest = false)
    val magnitudes = RowActivityEnd(greatest = true)

    var pass = 0
    var changed = true
    // One pass can outrun the budget on a wide model, so poll per row batch. Stopping early keeps the
    // tightenings made so far, which is sound.
    var polled = 0
    var spent = false
    fun budgetSpent(): Boolean {
        if (polled++ % FBBT_CANCEL_POLL != 0) return false
        spent = cancellation()
        return spent
    }
    while (changed && !spent && !b.crossed && pass < maxPasses) {
        changed = false
        pass++
        for (f in rows) {
            if (spent || b.crossed || budgetSpent()) break
            cancellation.charge(FBBT_WORK_WEIGHT * (1L + f.vars.size))
            val row = f.integerConstants ?: continue
            val coeffs = row.coeffs // materialising accessor: read once per row, never per direction
            for (sign in ROW_SIDES) {
                if (b.crossed || !f.op.states(sign)) continue
                val tightened = if (numericalMode) {
                    val bound = if (sign > 0L) upperBoundAsDouble(row.bound) else -lowerBoundAsDouble(row.bound)
                    val side = MixedRowSide(
                        sign.toDouble(), f.vars, emptyIntArray(), coeffs, null, bound, b, rLo, rUp,
                    )
                    propagateMixedRow(side, least, magnitudes, absTol, relTol)
                } else {
                    propagateRow(coeffs, f.vars, row.bound, sign, b)
                }
                if (tightened) changed = true
            }
        }
        for (f in mixed) {
            if (spent || b.crossed || budgetSpent()) break
            cancellation.charge(FBBT_WORK_WEIGHT * (1L + f.vars.size + f.realVars.size))
            val row = f.realConstants ?: continue
            if (numericalMode && row.strict) continue
            val ints = row.intCoefficients.sourceVariables(f.vars)
            val reals = row.realCoefficients.sourceVariables(f.realVars)
            for (sign in ROW_SIDES) {
                if (b.crossed || !f.op.states(sign)) continue
                val side = MixedRowSide(sign.toDouble(), ints, reals, null, row, sign * row.bound, b, rLo, rUp)
                if (propagateMixedRow(side, least, magnitudes, absTol, relTol)) changed = true
            }
        }
    }
    return result()
}

// A row reads `sign·activity ≤ sign·bound` on each side it states, the upper one first.
private val ROW_SIDES = longArrayOf(1L, -1L)

private fun LinearOp.states(sign: Long): Boolean = this != if (sign > 0L) LinearOp.GE else LinearOp.LE

// A setter that moves a side past the opposite one records `crossed` instead of storing a crossed pair.
@InternalKlauseApi
interface IntervalBounds {
    val crossed: Boolean
    fun loOpen(i: Int): Boolean
    fun hiOpen(i: Int): Boolean
    fun loVal(i: Int): Long
    fun hiVal(i: Int): Long
    fun setLo(i: Int, v: Long)
    fun setHi(i: Int, v: Long)
}

// Moves one side inward to `value`; false when the side is already as tight.
private fun IntervalBounds.tighten(i: Int, upper: Boolean, value: Long): Boolean {
    if (upper) {
        if (!hiOpen(i) && value >= hiVal(i)) return false
        setHi(i, value)
    } else {
        if (!loOpen(i) && value <= loVal(i)) return false
        setLo(i, value)
    }
    return true
}

private class MutableIntBounds(n: Int) : IntervalBounds {
    private val loVal = LongArray(n)
    private val hiVal = LongArray(n)
    private val loOpen = BooleanArray(n) { true }
    private val hiOpen = BooleanArray(n) { true }

    // A crossed pair is collapsed to the point where the sides met, so a consumer still gets a domain it
    // can build a column over.
    private var isCrossed = false
    override val crossed: Boolean get() = isCrossed

    override fun loOpen(i: Int) = loOpen[i]
    override fun hiOpen(i: Int) = hiOpen[i]
    override fun loVal(i: Int) = loVal[i]
    override fun hiVal(i: Int) = hiVal[i]
    fun loOrNull(i: Int): Long? = if (loOpen[i]) null else loVal[i]
    fun hiOrNull(i: Int): Long? = if (hiOpen[i]) null else hiVal[i]

    override fun setLo(i: Int, v: Long) {
        val crossing = !hiOpen[i] && v > hiVal[i]
        if (crossing) isCrossed = true
        loVal[i] = if (crossing) hiVal[i] else v
        loOpen[i] = false
    }

    override fun setHi(i: Int, v: Long) {
        val crossing = !loOpen[i] && v < loVal[i]
        if (crossing) isCrossed = true
        hiVal[i] = if (crossing) loVal[i] else v
        hiOpen[i] = false
    }
}

// Propagates `Σ (sign·coeffs(k))·vars(k) ≤ sign·bound`; overflow aborts the row.
@Suppress("ReturnCount", "LoopWithTooManyJumpStatements")
@InternalKlauseApi
fun propagateRow(
    coeffs: LongArray,
    vars: IntArray,
    bound: Long,
    sign: Long,
    b: IntervalBounds,
    visit: (() -> Boolean)? = null,
): Boolean =
    try {
        val effBound = mulExact(sign, bound)
        var minActivity = 0L
        var numInf = 0
        var infIdx = -1
        for (idx in coeffs.indices) {
            if (visit != null && !visit()) return false
            val a = mulExact(sign, coeffs[idx])
            if (a == 0L) continue
            val v = vars[idx]
            if (if (a > 0L) b.loOpen(v) else b.hiOpen(v)) {
                numInf++
                infIdx = idx
                if (numInf > 1) return false
            } else {
                minActivity = addExact(minActivity, mulExact(a, if (a > 0L) b.loVal(v) else b.hiVal(v)))
            }
        }
        var changed = false
        for (idx in coeffs.indices) {
            if (visit != null && !visit()) return false
            // A collapsed pair is tighter than the rows imply, so nothing may be derived off it.
            if (b.crossed) break
            val a = mulExact(sign, coeffs[idx])
            if (a == 0L) continue
            val v = vars[idx]
            val restMin = when {
                numInf == 0 -> subExact(minActivity, mulExact(a, if (a > 0L) b.loVal(v) else b.hiVal(v)))

                infIdx == idx -> minActivity

                else -> continue
            }
            val num = subExact(effBound, restMin)
            val cand = (if (a > 0L) floorDivOrNull(num, a) else ceilDivOrNull(num, a)) ?: continue
            if (b.tighten(v, a > 0L, cand)) changed = true
        }
        changed
    } catch (_: CheckedLongOverflowException) {
        false
    }

// An unbounded term, or activity past 64 bits, leaves the row possible.
@Suppress("ReturnCount")
@InternalKlauseApi
fun rowRefuted(
    coeffs: LongArray,
    vars: IntArray,
    bound: Long,
    sign: Long,
    b: IntervalBounds,
    visit: (() -> Boolean)? = null,
): Boolean = try {
    var minActivity = 0L
    for (idx in coeffs.indices) {
        if (visit != null && !visit()) return false
        val a = mulExact(sign, coeffs[idx])
        if (a == 0L) continue
        val v = vars[idx]
        if (if (a > 0L) b.loOpen(v) else b.hiOpen(v)) return false
        minActivity = addExact(minActivity, mulExact(a, if (a > 0L) b.loVal(v) else b.hiVal(v)))
    }
    minActivity > mulExact(sign, bound)
} catch (_: CheckedLongOverflowException) {
    false
}

// One direction `Σ coefficient(k)·x(k) ≤ bound` of a row, its integer terms before its real ones. Bounds and the
// right side round outward where binary64 cannot hold them; a coefficient is the nearest double.
private class MixedRowSide(
    private val sign: Double,
    private val ints: IntArray,
    private val reals: IntArray,
    private val integral: LongArray?,
    private val sources: RealConstants?,
    val bound: Double,
    private val bounds: MutableIntBounds,
    private val rLo: DoubleArray,
    private val rUp: DoubleArray,
) {
    val size: Int = ints.size + reals.size
    val crossed: Boolean get() = bounds.crossed

    fun isInteger(k: Int): Boolean = k < ints.size

    fun coefficient(k: Int): Double = sign * when {
        integral != null -> integral[k].toDouble()
        isInteger(k) -> checkNotNull(sources).intCoefficients.sourceAt(k)
        else -> checkNotNull(sources).realCoefficients.sourceAt(k - ints.size)
    }

    private fun lower(k: Int): Double = when {
        !isInteger(k) -> rLo[reals[k - ints.size]]
        bounds.loOpen(ints[k]) -> Double.NEGATIVE_INFINITY
        else -> lowerBoundAsDouble(bounds.loVal(ints[k]))
    }

    private fun upper(k: Int): Double = when {
        !isInteger(k) -> rUp[reals[k - ints.size]]
        bounds.hiOpen(ints[k]) -> Double.POSITIVE_INFINITY
        else -> upperBoundAsDouble(bounds.hiVal(ints[k]))
    }

    // A lower bound on the term, infinite at an open side.
    fun leastTerm(k: Int): Double {
        val a = coefficient(k)
        return termDown(a, if (a > 0.0) lower(k) else upper(k))
    }

    // An upper bound on the magnitude of the term, infinite when a side is open.
    fun largestMagnitude(k: Int): Double = termUp(abs(coefficient(k)), maxOf(abs(lower(k)), abs(upper(k))))

    fun tighten(k: Int, upper: Boolean, value: Double): Boolean {
        if (isInteger(k)) return bounds.tighten(ints[k], upper, (if (upper) floor(value) else ceil(value)).toLong())
        val side = if (upper) rUp else rLo
        val v = reals[k - ints.size]
        if (!(if (upper) value < side[v] else value > side[v])) return false
        side[v] = value
        return true
    }
}

// Binary64 FBBT whose every step rounds outward, so a derived bound is always implied by the row. Under a source
// tolerance it also widens the row by its equilibrated absolute slack and its relative activity slack, so that no
// tolerance-feasible integer or real point is excluded.
@Suppress("ReturnCount", "LoopWithTooManyJumpStatements", "CyclomaticComplexMethod")
private fun propagateMixedRow(
    row: MixedRowSide,
    least: RowActivityEnd,
    magnitudes: RowActivityEnd,
    absTol: Double,
    relTol: Double,
): Boolean {
    if (!row.bound.isFinite() || relTol >= 1.0) return false
    least.reset(row.size)
    if (relTol > 0.0) magnitudes.reset(row.size)
    var maxAbsCoeff = 0.0
    for (k in 0 until row.size) {
        val a = row.coefficient(k)
        if (a == 0.0) continue
        if (!a.isFinite()) return false
        maxAbsCoeff = maxOf(maxAbsCoeff, abs(a))
        least.add(k, row.leastTerm(k))
        if (relTol > 0.0) magnitudes.add(k, row.largestMagnitude(k))
        if (least.isOpen) return false
    }
    val absSlack = productUp(absTol, maxOf(1.0, 2.0 * maxAbsCoeff))
    if (!absSlack.isFinite()) return false

    // A relative tolerance scales with the row bound, or with the activity that the term itself belongs to.
    fun relaxed(residual: Double, others: Double): Double {
        val byBound = sumUp(residual, productUp(relTol, abs(row.bound)))
        val base = sumUp(residual, productUp(relTol, others))
        val byTerm = if (base >= 0.0) base / (1.0 - relTol) else base / (1.0 + relTol)
        return maxOf(byBound, (byTerm + 4.0 * UNIT_ROUNDOFF * abs(byTerm)).nextUp())
    }

    var changed = false
    for (k in least.tightenable) {
        if (row.crossed) break
        val a = row.coefficient(k)
        if (a == 0.0) continue
        val residual = sumUp(row.bound, -least.without(k))
        val byAbsolute = sumUp(residual, absSlack)
        val rhs = if (relTol == 0.0) byAbsolute else maxOf(byAbsolute, relaxed(residual, magnitudes.without(k)))
        val raw = rhs / a
        if (!raw.isFinite()) continue
        val divErr = 4.0 * UNIT_ROUNDOFF * abs(raw) + Double.MIN_VALUE
        val cand = if (a > 0.0) raw + divErr else raw - divErr
        if (row.isInteger(k) && (!cand.isFinite() || abs(cand) >= REAL_FBBT_CANDIDATE_LIMIT)) continue
        if (row.tighten(k, a > 0.0, cand)) changed = true
    }
    return changed
}

internal fun certifyUnits(model: LpModel): Long = model.csc.colPtr[model.n].toLong() + model.m + model.n
