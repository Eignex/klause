package com.eignex.klause.lp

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
import com.eignex.klause.lp.engine.numericalVariableBound
import com.eignex.klause.lp.engine.rowIndex
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.ceilDivOrNull
import com.eignex.klause.util.floorDivOrNull
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor

// A `null` side is genuinely open (±∞).
internal class OpenIntBounds(val lo: Long?, val hi: Long?) {
    val openSides: Int get() = (if (lo == null) 1 else 0) + (if (hi == null) 1 else 0)
}

// `bounds` never carries a crossed pair: a crossing is reported through `refuted` and the pair left at the
// singleton where the sides met, so every consumer still reads a valid domain.
internal class TightenedIntBounds(val bounds: Array<OpenIntBounds>, val refuted: Boolean = false)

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
internal fun tightenOpenIntBounds(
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
                    val side = MixedRowSide(
                        sign.toDouble(), f.vars, emptyIntArray(), coeffs, null, row.bound.toDouble(), b, rLo, rUp,
                    )
                    propagateNumericalRow(side, absTol, relTol)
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
                val side = MixedRowSide(sign.toDouble(), ints, reals, null, row, row.bound, b, rLo, rUp)
                val tightened =
                    if (numericalMode) propagateNumericalRow(side, absTol, relTol) else propagateOutwardRow(side)
                if (tightened) changed = true
            }
        }
    }
    return result()
}

// A row reads `sign·activity ≤ sign·bound` on each side it states, the upper one first.
private val ROW_SIDES = longArrayOf(1L, -1L)

private fun LinearOp.states(sign: Long): Boolean = this != if (sign > 0L) LinearOp.GE else LinearOp.LE

// A setter that moves a side past the opposite one records `crossed` instead of storing a crossed pair.
internal interface IntervalBounds {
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
internal fun propagateRow(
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
internal fun rowRefuted(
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

// One direction `Σ coefficient(k)·x(k) ≤ bound` of a row, its integer terms before its real ones.
private class MixedRowSide(
    private val sign: Double,
    private val ints: IntArray,
    private val reals: IntArray,
    private val integral: LongArray?,
    private val sources: RealConstants?,
    bound: Double,
    private val bounds: MutableIntBounds,
    private val rLo: DoubleArray,
    private val rUp: DoubleArray,
) {
    val bound: Double = sign * bound
    val size: Int = ints.size + reals.size
    val crossed: Boolean get() = bounds.crossed

    fun isInteger(k: Int): Boolean = k < ints.size

    fun coefficient(k: Int): Double = sign * when {
        integral != null -> integral[k].toDouble()
        isInteger(k) -> checkNotNull(sources).intCoefficients.sourceAt(k)
        else -> checkNotNull(sources).realCoefficients.sourceAt(k - ints.size)
    }

    fun lower(k: Int): Double = when {
        !isInteger(k) -> rLo[reals[k - ints.size]]
        bounds.loOpen(ints[k]) -> Double.NEGATIVE_INFINITY
        else -> bounds.loVal(ints[k]).toDouble()
    }

    fun upper(k: Int): Double = when {
        !isInteger(k) -> rUp[reals[k - ints.size]]
        bounds.hiOpen(ints[k]) -> Double.POSITIVE_INFINITY
        else -> bounds.hiVal(ints[k]).toDouble()
    }

    // The end of column `k` at which a term of coefficient `a` is least.
    fun least(k: Int, a: Double): Double = if (a > 0.0) lower(k) else upper(k)

    // Whether a term that is not finite at the least end of `k` overflowed there instead of standing for an open side.
    fun overflowed(k: Int, a: Double): Boolean = isInteger(k) && least(k, a).isFinite()

    fun tighten(k: Int, upper: Boolean, value: Double): Boolean {
        if (isInteger(k)) return bounds.tighten(ints[k], upper, (if (upper) floor(value) else ceil(value)).toLong())
        val side = if (upper) rUp else rLo
        val v = reals[k - ints.size]
        if (!(if (upper) value < side[v] else value > side[v])) return false
        side[v] = value
        return true
    }
}

// Every candidate is widened outward by a margin scaled to the accumulated magnitude before it is
// committed, so a derived bound is always implied by the row.
@Suppress("ReturnCount", "LoopWithTooManyJumpStatements", "CyclomaticComplexMethod")
private fun propagateOutwardRow(row: MixedRowSide): Boolean {
    if (!row.bound.isFinite()) return false
    var act = 0.0
    var mag = 0.0
    var numInf = 0
    var infIdx = -1
    for (k in 0 until row.size) {
        val a = row.coefficient(k)
        if (a == 0.0) continue
        if (!a.isFinite()) return false
        val m = a * row.least(k, a)
        if (m.isFinite()) {
            act += m
            mag += abs(m)
        } else {
            if (m > 0.0 || row.overflowed(k, a)) return false
            numInf++
            infIdx = k
            if (numInf > 1) return false
        }
    }
    val margin = REAL_FBBT_ROUNDING_MARGIN * (mag + abs(row.bound)) * (row.size + 4)
    var changed = false
    for (k in 0 until row.size) {
        if (row.crossed) break
        val a = row.coefficient(k)
        if (a == 0.0 || (numInf > 0 && infIdx != k)) continue
        val own = if (numInf == 0) a * row.least(k, a) else 0.0
        val cand = widen(row.bound - (act - own), margin) / a
        if (cand.isNaN()) continue
        if (row.isInteger(k) && abs(cand) >= REAL_FBBT_CANDIDATE_LIMIT) continue
        val roundoff = REAL_FBBT_ROUNDING_MARGIN * abs(cand)
        if (row.tighten(k, a > 0.0, if (a > 0.0) cand + roundoff else cand - roundoff)) changed = true
    }
    return changed
}

private fun widen(residual: Double, margin: Double): Double =
    residual + margin + REAL_FBBT_ROUNDING_MARGIN * abs(residual)

// Tolerance-widened binary64 FBBT: widens every implied bound by the row's equilibrated absolute slack,
// relative activity slack (when bounded), and binary64 summation/division rounding so no tolerance-feasible
// integer or real point is excluded.
@Suppress("ReturnCount", "LoopWithTooManyJumpStatements", "CyclomaticComplexMethod", "LongMethod")
private fun propagateNumericalRow(row: MixedRowSide, absTol: Double, relTol: Double): Boolean {
    val effBound = row.bound
    if (!effBound.isFinite()) return false
    if (relTol >= 1.0) return false
    val terms = row.size
    val termMaxima = if (relTol > 0.0) DoubleArray(terms) else emptyDoubleArray()
    var act = 0.0
    var mag = 0.0
    var maxAbsCoeff = 0.0
    var numInf = 0
    var infIdx = -1
    var maxAbsSum = 0.0
    var numMaxInf = 0
    var maxInfIdx = -1
    for (k in 0 until terms) {
        val a = row.coefficient(k)
        if (a == 0.0) continue
        if (!a.isFinite()) return false
        maxAbsCoeff = maxOf(maxAbsCoeff, abs(a))
        val m = a * row.least(k, a)
        if (m.isFinite()) {
            act += m
            mag += abs(m)
        } else {
            if (row.overflowed(k, a)) return false
            numInf++
            infIdx = k
            if (numInf > 1) return false
        }
        if (relTol > 0.0) {
            val lower = row.lower(k)
            val upper = row.upper(k)
            if (!lower.isFinite() || !upper.isFinite()) {
                numMaxInf++
                maxInfIdx = k
                if (numMaxInf > 1) return false
            } else {
                val termMax = abs(a) * maxOf(abs(lower), abs(upper))
                if (!termMax.isFinite()) return false
                termMaxima[k] = termMax
                maxAbsSum += termMax
            }
        }
    }
    if (!act.isFinite() || !mag.isFinite() || !maxAbsSum.isFinite()) return false
    val absSlack = absTol * maxOf(1.0, 2.0 * maxAbsCoeff)
    if (!absSlack.isFinite()) return false

    // Outward-rounded sum of the other terms' max-abs magnitudes. At most one term can exceed half of
    // `maxAbsSum`, so rescanning directly when it does avoids catastrophic cancellation in O(terms) total.
    fun otherMaxAbs(skip: Int): Double {
        val factor = (terms + 4) * UNIT_ROUNDOFF
        if (numMaxInf > 0) {
            return maxAbsSum + factor * maxAbsSum + terms * Double.MIN_VALUE
        }
        val ownMax = termMaxima[skip]
        if (ownMax <= 0.5 * maxAbsSum) {
            return maxOf(0.0, maxAbsSum - ownMax) + factor * maxAbsSum + terms * Double.MIN_VALUE
        }
        var sum = 0.0
        for (i in termMaxima.indices) if (i != skip) sum += termMaxima[i]
        return sum + factor * sum + terms * Double.MIN_VALUE
    }

    fun widenedRhs(res: Double, otherMax: Double): Double {
        val roundErr = (terms + 4) * UNIT_ROUNDOFF * (mag + abs(effBound) + abs(res)) + terms * Double.MIN_VALUE
        val u1 = res + absSlack + roundErr
        if (relTol == 0.0) return u1
        val u2 = res + relTol * abs(effBound) + roundErr
        val baseU = res + relTol * otherMax + roundErr
        val u3Raw = if (baseU >= 0.0) baseU / (1.0 - relTol) else baseU / (1.0 + relTol)
        val u3 = u3Raw + 4.0 * UNIT_ROUNDOFF * abs(u3Raw)
        return maxOf(u1, u2, u3)
    }

    var changed = false
    for (k in 0 until terms) {
        if (row.crossed) break
        val a = row.coefficient(k)
        if (a == 0.0 || (numInf > 0 && infIdx != k) || (numMaxInf > 0 && maxInfIdx != k)) continue
        val own = if (numInf == 0) a * row.least(k, a) else 0.0
        val rhs = widenedRhs(effBound - (act - own), if (relTol == 0.0) 0.0 else otherMaxAbs(k))
        if (!rhs.isFinite()) continue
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
