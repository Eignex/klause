package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.VariableJumpInvariant
import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntIntMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CompensatedDoubleSum
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.roundToLong

// Unified floating-point / mixed linear invariant covering Float64 rows and mixed exact-coefficient rows.
// Uses a compensated TwoSum (double-double) accumulator so incremental updates stay O(1) without
// catastrophic cancellation, falling back to direct re-summation only on non-finite overflow.
internal class FloatLinearInvariant private constructor(
    private val boolLits: IntArray,
    private val boolCoeffs: DoubleArray,
    private val intVars: IntArray,
    private val intCoeffs: DoubleArray,
    private val realVars: IntArray,
    private val realCoeffs: DoubleArray,
    private val op: LinearOp,
    private val bound: Double,
    private val strict: Boolean,
    private val reification: Linear.Reification,
    private val activatorLit: Int,
    private val interval: LinearRowSet.Interval<Double>?,
    private val toleranceMode: ToleranceMode,
) : Invariant, VariableJumpInvariant {
    internal enum class ToleranceMode {
        STRICT_ZERO,
        EXACT_ROUNDING,
        NUMERICAL,
    }

    private val activatorVar: Int = if (activatorLit == Lit.NONE) -1 else Lit.variable(activatorLit)
    private val activeTruth: Boolean = activatorLit != Lit.NONE && Lit.isPositive(activatorLit)
    private val intIndex = IntIntMap.build(intVars, IntArray(intVars.size) { it }, absent = -1)
    private val realIndex = IntIntMap.build(realVars, IntArray(realVars.size) { it }, absent = -1)
    private val exactStrictCheck: Boolean get() = toleranceMode != ToleranceMode.NUMERICAL

    private val scale: Double = if (toleranceMode == ToleranceMode.EXACT_ROUNDING) {
        1.0
    } else {
        maxOf(
            1.0,
            abs(bound),
            interval?.lower?.let(::abs) ?: 0.0,
            interval?.upper?.let(::abs) ?: 0.0,
            boolCoeffs.maxOfOrNull(::abs) ?: 0.0,
            intCoeffs.maxOfOrNull(::abs) ?: 0.0,
            realCoeffs.maxOfOrNull(::abs) ?: 0.0,
        )
    }

    private fun toleranceFor(state: LocalSearchState): Double = when (toleranceMode) {
        ToleranceMode.STRICT_ZERO -> 0.0
        ToleranceMode.EXACT_ROUNDING -> REAL_EXACT_ROUNDING_TOLERANCE * scale
        ToleranceMode.NUMERICAL -> realResidualTolerance(state.realSolveTolerance) * scale
    }

    private fun unitFor(state: LocalSearchState): Double = realResidualUnit(state.realSolveTolerance) * scale

    // Compensated double-double accumulator (`CompensatedDoubleSum`) with doublePayload synchronization.
    private class FloatSum {
        val sum = CompensatedDoubleSum()
        val candidate = CompensatedDoubleSum()
        var lastWrittenBits: Long = 0L

        fun syncFromPayload(payloadValue: Double) {
            val bits = payloadValue.toRawBits()
            if (bits == lastWrittenBits) return
            sum.set(payloadValue)
            lastWrittenBits = bits
        }

        fun writePayload(state: LocalSearchState, factorId: Int): Double {
            val v = sum.value()
            if (factorId < state.doublePayload.size) {
                state.doublePayload[factorId] = v
                lastWrittenBits = v.toRawBits()
            }
            return v
        }
    }

    private fun sumOf(state: LocalSearchState, factorId: Int): FloatSum {
        val existing = state.refPayload[factorId] as? FloatSum
        if (existing != null) {
            if (factorId < state.doublePayload.size) {
                existing.syncFromPayload(state.doublePayload[factorId])
            }
            return existing
        }
        val created = FloatSum()
        if (factorId < state.doublePayload.size) {
            val payload = state.doublePayload[factorId]
            created.sum.set(payload)
            created.lastWrittenBits = payload.toRawBits()
        }
        state.refPayload[factorId] = created
        return created
    }

    internal fun canDefineReal(realVar: Int): Boolean =
        reification == Linear.Reification.NONE &&
            interval == null &&
            op == LinearOp.EQ &&
            realCoeff(realVar).let { it != 0.0 && it.isFinite() }

    internal val realColumns: IntArray get() = realVars
    internal val realWeights: DoubleArray get() = realCoeffs
    internal val isConditional: Boolean get() = reification != Linear.Reification.NONE

    // Whether the row fixes its sum at the current discrete assignment, so its reals move only together.
    internal fun fixesSum(state: LocalSearchState): Boolean {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return false
        val want = reification != Linear.Reification.EQUIVALENT || active
        if (interval != null) return want && interval.lower != null && interval.lower == interval.upper
        return op == if (want) LinearOp.EQ else LinearOp.NE
    }

    // The sum less the value fixesSum holds it at.
    internal fun excess(state: LocalSearchState, factorId: Int): Double =
        -sumOf(state, factorId).sum.negatedResidual(interval?.lower ?: bound)

    // How far the sum can rise, or fall, before the row breaks; zero when it stands at or past that side.
    internal fun room(state: LocalSearchState, factorId: Int, rising: Boolean): Double {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return Double.POSITIVE_INFINITY
        val want = reification != Linear.Reification.EQUIVALENT || active
        if (fixesSum(state)) return 0.0
        val limit: Double
        val open: Boolean
        if (interval != null) {
            if (!want) return Double.POSITIVE_INFINITY
            limit = (if (rising) interval.upper else interval.lower) ?: return Double.POSITIVE_INFINITY
            open = if (rising) interval.upperStrict else interval.lowerStrict
        } else {
            // A refused inequality holds strictly on its other side.
            if (op != LinearOp.LE && op != LinearOp.GE) return Double.POSITIVE_INFINITY
            if (((op == LinearOp.LE) == want) != rising) return Double.POSITIVE_INFINITY
            limit = bound
            open = if (want) strict else !strict
        }
        val acc = sumOf(state, factorId)
        if (acc.sum.overflowed) return 0.0
        val left = acc.sum.negatedResidual(limit).let { if (rising) it else -it }
        return maxOf(0.0, if (open) left - 2.0 * toleranceFor(state) else left)
    }

    internal fun solveForReal(state: LocalSearchState, factorId: Int, realVar: Int): Double {
        val c = realCoeff(realVar)
        if (c == 0.0 || !c.isFinite()) return Double.NaN
        val acc = sumOf(state, factorId)
        val cur = state.assignment.realValue(realVar)
        if (acc.sum.overflowed || !cur.isFinite() || !twoSumIntoCandidate(acc, -(c * cur), 0.0)) {
            freshSumIntoCandidate(state, acc, changedReal = realVar, realValue = 0.0)
        }
        val residual = acc.candidate.negatedResidual(bound)
        return if (residual.isFinite()) residual / c else Double.NaN
    }

    private fun intCoeff(v: Int): Double = intIndex[v].let { if (it < 0) 0.0 else intCoeffs[it] }

    private fun realCoeff(r: Int): Double = realIndex[r].let { if (it < 0) 0.0 else realCoeffs[it] }

    private fun isActive(state: LocalSearchState): Boolean =
        activatorVar < 0 || state.assignment.boolValue(activatorVar) == activeTruth

    private fun boolStep(state: LocalSearchState, boolVar: Int, alreadyFlipped: Boolean): Pair<Double, Double> {
        if (boolLits.isEmpty()) return 0.0 to 0.0
        val cur = state.assignment.boolValue(boolVar)
        val before = if (alreadyFlipped) !cur else cur
        val after = !before
        var removed = 0.0
        var added = 0.0
        for (k in boolLits.indices) {
            val lit = boolLits[k]
            if (Lit.variable(lit) != boolVar) continue
            val c = boolCoeffs[k]
            if (Lit.evaluate(lit, before)) removed += c
            if (Lit.evaluate(lit, after)) added += c
        }
        return removed to added
    }

    private fun loadCandidate(
        state: LocalSearchState,
        acc: FloatSum,
        oldTerm: Double,
        newTerm: Double,
        changedInt: Int = -1,
        intValue: Long = 0L,
        changedReal: Int = -1,
        realValue: Double = 0.0,
        flippedBool: Int = -1,
    ) {
        if (!acc.sum.overflowed && oldTerm.isFinite() && newTerm.isFinite()) {
            if (twoSumIntoCandidate(acc, -oldTerm, newTerm)) return
        }
        freshSumIntoCandidate(state, acc, changedInt, intValue, changedReal, realValue, flippedBool)
    }

    private fun freshSumIntoCandidate(
        state: LocalSearchState,
        acc: FloatSum,
        changedInt: Int = -1,
        intValue: Long = 0L,
        changedReal: Int = -1,
        realValue: Double = 0.0,
        flippedBool: Int = -1,
    ) {
        val cand = acc.candidate
        cand.clear()
        for (k in boolLits.indices) {
            val lit = boolLits[k]
            val v = Lit.variable(lit)
            val cur = state.assignment.boolValue(v)
            val truth = if (v == flippedBool) !cur else cur
            if (Lit.evaluate(lit, truth) && !cand.add(boolCoeffs[k])) return
        }
        for (i in intVars.indices) {
            val v = intVars[i]
            val value = if (v == changedInt) intValue else state.assignment.intValue(v)
            if (!cand.add(intCoeffs[i] * value.toDouble())) return
        }
        for (i in realVars.indices) {
            val r = realVars[i]
            val value = if (r == changedReal) realValue else state.assignment.realValue(r)
            if (!cand.add(realCoeffs[i] * value)) return
        }
    }

    private fun shortfall(hi: Double, lo: Double, tol: Double, u: Double): Double {
        if (!hi.isFinite() || !lo.isFinite()) return Double.POSITIVE_INFINITY
        if (interval != null) {
            val lower = interval.lower?.let { (it - hi) - lo }
            val upper = interval.upper?.let { (hi - it) + lo }
            val missingLower = lower?.let { sideShortfall(it, interval.lowerStrict, tol, u) } ?: 0.0
            val missingUpper = upper?.let { sideShortfall(it, interval.upperStrict, tol, u) } ?: 0.0
            return maxOf(missingLower, missingUpper)
        }
        val r = (hi - bound) + lo
        if (!r.isFinite()) return Double.POSITIVE_INFINITY
        return when (op) {
            LinearOp.LE -> if (strict) {
                if (exactStrictCheck) if (r < 0.0) 0.0 else maxOf(u, r)
                else maxOf(0.0, r + tol)
            } else if (r <= tol) {
                0.0
            } else {
                r
            }

            LinearOp.GE -> if (strict) {
                if (exactStrictCheck) if (r > 0.0) 0.0 else maxOf(u, -r)
                else maxOf(0.0, tol - r)
            } else if (-r <= tol) {
                0.0
            } else {
                -r
            }

            LinearOp.EQ -> if (abs(r) <= tol) 0.0 else abs(r)

            LinearOp.NE -> if (abs(r) > tol) 0.0 else if (exactStrictCheck) 1.0 else tol
        }
    }

    private fun sideShortfall(residual: Double, isStrict: Boolean, tol: Double, u: Double): Double = when {
        !residual.isFinite() -> Double.POSITIVE_INFINITY
        isStrict -> if (exactStrictCheck) if (residual < 0.0) 0.0 else maxOf(u, residual)
        else maxOf(0.0, residual + tol)
        residual <= tol -> 0.0
        else -> residual
    }

    private fun bodyDegree(hi: Double, lo: Double, softCap: Int, tol: Double, u: Double): Int {
        val miss = shortfall(hi, lo, tol, u)
        if (miss == 0.0) return 0
        if (!miss.isFinite()) return compressViolation(Long.MAX_VALUE, softCap)
        val units = ceil(miss / u)
        return compressViolation(
            if (units >= Long.MAX_VALUE.toDouble()) Long.MAX_VALUE else maxOf(1L, units.toLong()),
            softCap,
        )
    }

    private fun degree(sum: CompensatedDoubleSum, active: Boolean, state: LocalSearchState): Int {
        val softCap = state.violationSoftCap
        if (reification == Linear.Reification.IMPLIED && !active) return 0
        if (sum.overflowed) return compressViolation(Long.MAX_VALUE, softCap)
        val tol = toleranceFor(state)
        val u = unitFor(state)
        return when (reification) {
            Linear.Reification.NONE, Linear.Reification.IMPLIED -> bodyDegree(sum.hi, sum.lo, softCap, tol, u)
            Linear.Reification.EQUIVALENT -> reifiedDegree(active, shortfall(sum.hi, sum.lo, tol, u) == 0.0) {
                bodyDegree(sum.hi, sum.lo, softCap, tol, u)
            }
        }
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val acc = sumOf(state, factorId)
        val sum = acc.sum
        sum.clear()
        for (k in boolLits.indices) {
            val lit = boolLits[k]
            if (Lit.evaluate(lit, state.assignment.boolValue(Lit.variable(lit)))) sum.add(boolCoeffs[k])
        }
        for (i in intVars.indices) sum.add(intCoeffs[i] * state.assignment.intValue(intVars[i]).toDouble())
        for (i in realVars.indices) sum.add(realCoeffs[i] * state.assignment.realValue(realVars[i]))
        acc.writePayload(state, factorId)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = violationDegree(state, factorId) > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val acc = sumOf(state, factorId)
        return degree(acc.sum, isActive(state), state)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return 0
        val c = intCoeff(intVar)
        if (c == 0.0) return 0
        val acc = sumOf(state, factorId)
        val oldTerm = c * state.assignment.intValue(intVar).toDouble()
        val newTerm = c * newValue.toDouble()
        loadCandidate(state, acc, oldTerm, newTerm, changedInt = intVar, intValue = newValue)
        return degree(acc.candidate, active, state) - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val c = intCoeff(intVar)
        if (c == 0.0) return 0
        val acc = sumOf(state, factorId)
        val active = isActive(state)
        val before = degree(acc.sum, active, state)
        val oldTerm = c * oldValue.toDouble()
        val newTerm = c * state.assignment.intValue(intVar).toDouble()
        commitStep(state, factorId, acc, oldTerm, newTerm)
        return degree(acc.sum, active, state) - before
    }

    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return 0
        val c = realCoeff(realVar)
        if (c == 0.0) return 0
        val acc = sumOf(state, factorId)
        val oldTerm = c * state.assignment.realValue(realVar)
        val newTerm = c * newValue
        loadCandidate(state, acc, oldTerm, newTerm, changedReal = realVar, realValue = newValue)
        return degree(acc.candidate, active, state) - state.factorDegree[factorId]
    }

    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int {
        val c = realCoeff(realVar)
        if (c == 0.0) return 0
        val acc = sumOf(state, factorId)
        val active = isActive(state)
        val before = degree(acc.sum, active, state)
        val oldTerm = c * oldValue
        val newTerm = c * state.assignment.realValue(realVar)
        commitStep(state, factorId, acc, oldTerm, newTerm)
        return degree(acc.sum, active, state) - before
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val (removed, added) = boolStep(state, boolVar, alreadyFlipped = false)
        if (boolVar != activatorVar && removed == added) return 0
        val nextActive = if (boolVar == activatorVar) !isActive(state) else isActive(state)
        val acc = sumOf(state, factorId)
        return if (removed == added) {
            degree(acc.sum, nextActive, state) - state.factorDegree[factorId]
        } else {
            loadCandidate(state, acc, removed, added, flippedBool = boolVar)
            degree(acc.candidate, nextActive, state) - state.factorDegree[factorId]
        }
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val (removed, added) = boolStep(state, boolVar, alreadyFlipped = true)
        if (boolVar != activatorVar && removed == added) return 0
        val acc = sumOf(state, factorId)
        val activeNow = isActive(state)
        val activeBefore = if (boolVar == activatorVar) !activeNow else activeNow
        val before = degree(acc.sum, activeBefore, state)
        if (removed != added) commitStep(state, factorId, acc, removed, added)
        return degree(acc.sum, activeNow, state) - before
    }

    private fun commitStep(
        state: LocalSearchState,
        factorId: Int,
        acc: FloatSum,
        oldTerm: Double,
        newTerm: Double,
    ) {
        if (!acc.sum.overflowed && oldTerm.isFinite() && newTerm.isFinite()) {
            if (acc.sum.subtract(oldTerm) && acc.sum.add(newTerm)) {
                acc.writePayload(state, factorId)
                return
            }
        }
        initialize(state, factorId)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return
        val acc = sumOf(state, factorId)
        val sum = acc.sum.value()
        val want = reification != Linear.Reification.EQUIVALENT || active
        val tol = toleranceFor(state)
        val u = unitFor(state)
        if (!acc.sum.overflowed && (shortfall(acc.sum.hi, acc.sum.lo, tol, u) == 0.0) == want) return
        if (activatorVar >= 0) sink.addBoolFlip(activatorVar)
        if (!sum.isFinite()) return
        val goal = goalSum(want, acc.sum.hi, acc.sum.lo, tol, u) ?: return
        val needIncrease = goal > sum
        forEachRepairIndex(state, boolLits.size) { index ->
            val lit = boolLits[index]
            val v = Lit.variable(lit)
            val c = boolCoeffs[index]
            if (c == 0.0) return@forEachRepairIndex
            val holds = Lit.evaluate(lit, state.assignment.boolValue(v))
            val step = if (holds) -c else c
            if ((step > 0.0) == needIncrease || (op == LinearOp.NE && want)) sink.addBoolFlip(v)
        }
        forEachRepairIndex(state, realVars.size) { i ->
            val c = realCoeffs[i]
            if (c != 0.0) proposeRealStep(state, realVars[i], c, goal - sum, sink)
        }
        forEachRepairIndex(state, intVars.size) { i ->
            val c = intCoeffs[i]
            if (c != 0.0) proposeIntStep(state, intVars[i], c, goal - sum, sink)
        }
    }

    private fun proposeRealStep(state: LocalSearchState, r: Int, c: Double, shift: Double, sink: MoveSink) {
        val cur = state.assignment.realValue(r)
        val target = (cur + shift / c).coerceIn(state.problem.realLower[r], state.problem.realUpper[r])
        if (target.isFinite() && target != cur) sink.addRealSet(r, target)
    }

    private fun proposeIntStep(state: LocalSearchState, v: Int, c: Double, shift: Double, sink: MoveSink) {
        val cur = state.assignment.intValue(v)
        val exact = cur + shift / c
        if (!exact.isFinite()) return
        // Round so the term overshoots the goal rather than stopping short of it.
        val rounded = if ((shift >= 0.0) == (c > 0.0)) ceil(exact) else floor(exact)
        if (abs(rounded) >= Long.MAX_VALUE.toDouble()) return
        val clamped = state.rootDomains[v].clamp(rounded.toLong())
        if (clamped != cur) sink.addChannelingIntSet(state, v, clamped)
    }

    override fun proposeIntJumps(state: LocalSearchState, factorId: Int, intVar: Int, sink: MoveSink) {
        val c = intCoeff(intVar)
        if (c != 0.0) forEachJump(state, factorId) { shift -> proposeIntStep(state, intVar, c, shift, sink) }
    }

    override fun proposeRealJumps(state: LocalSearchState, factorId: Int, realVar: Int, sink: MoveSink) {
        val c = realCoeff(realVar)
        if (c != 0.0) forEachJump(state, factorId) { shift -> proposeRealStep(state, realVar, c, shift, sink) }
    }

    // Passes on each change of the sum that lands it on a side of the row it should satisfy.
    private inline fun forEachJump(state: LocalSearchState, factorId: Int, propose: (shift: Double) -> Unit) {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return
        val acc = sumOf(state, factorId)
        val sum = acc.sum.value()
        if (!sum.isFinite()) return
        val want = reification != Linear.Reification.EQUIVALENT || active
        val bounds = interval
        val tol = toleranceFor(state)
        val u = unitFor(state)
        if (bounds != null && want) {
            bounds.lower?.let { low ->
                if (low.isFinite()) propose((if (bounds.lowerStrict) low + u else low) - sum)
            }
            bounds.upper?.let { high ->
                if (high.isFinite()) propose((if (bounds.upperStrict) high - u else high) - sum)
            }
            return
        }
        val goal = jumpGoal(want, acc.sum.hi, acc.sum.lo, tol, u) ?: return
        propose(goal - sum)
    }

    private fun jumpGoal(want: Boolean, hi: Double, lo: Double, tol: Double, u: Double): Double? {
        goalSum(want, hi, lo, tol, u)?.let { return it }
        if (!want) return null
        return when (op) {
            LinearOp.LE -> if (strict) bound - u else bound
            LinearOp.GE -> if (strict) bound + u else bound
            LinearOp.EQ -> bound
            LinearOp.NE -> null
        }
    }

    // Coupled discrete-real shifts along a satisfied mixed row let feasible descent trade a discrete choice
    // against a continuous slack variable in one move (for example, fixed-charge `b + x ≥ 1`).
    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (state.realDefinitions?.isDefiningFactor(factorId) == true) return
        if (reification != Linear.Reification.NONE || realVars.isEmpty()) return
        if (op == LinearOp.NE || interval != null) return
        val acc = sumOf(state, factorId)
        val sum = acc.sum.value()
        val tol = toleranceFor(state)
        val u = unitFor(state)
        if (!sum.isFinite() || shortfall(acc.sum.hi, acc.sum.lo, tol, u) != 0.0) return
        val discreteLimit = minOf(intVars.size, REAL_ROW_COUPLED_DISCRETE_CAP)
        for (di in 0 until discreteLimit) {
            val v = intVars[di]
            val cv = intCoeffs[di]
            if (cv == 0.0) continue
            val cur = state.assignment.intValue(v)
            val dom = state.rootDomains[v]
            for (step in intArrayOf(-1, 1)) {
                val next = if (step > 0) {
                    if (cur >= dom.max) continue else dom.higher(cur)
                } else {
                    if (cur <= dom.min) continue else dom.lower(cur)
                }
                val drift = cv * (next - cur).toDouble()
                proposeCompensated(state, sink, sum, drift, tol, u) { Move.IntSet(v, next) }
            }
        }
        val boolLimit = minOf(boolLits.size, REAL_ROW_COUPLED_DISCRETE_CAP)
        for (bi in 0 until boolLimit) {
            val lit = boolLits[bi]
            val cb = boolCoeffs[bi]
            if (cb == 0.0) continue
            val bv = Lit.variable(lit)
            val holds = Lit.evaluate(lit, state.assignment.boolValue(bv))
            val drift = if (holds) -cb else cb
            proposeCompensated(state, sink, sum, drift, tol, u) { Move.BoolFlip(bv) }
        }
    }

    // Pairs a discrete move that shifts the sum by `drift` with each real column that can absorb it.
    private inline fun proposeCompensated(
        state: LocalSearchState,
        sink: MoveSink,
        sum: Double,
        drift: Double,
        tol: Double,
        u: Double,
        discrete: () -> Move,
    ) {
        for (ri in 0 until minOf(realVars.size, REAL_ROW_COUPLED_REAL_CAP)) {
            val r = realVars[ri]
            val cr = realCoeffs[ri]
            if (cr == 0.0) continue
            val curR = state.assignment.realValue(r)
            val targetR = (curR - drift / cr).coerceIn(state.problem.realLower[r], state.problem.realUpper[r])
            if (!targetR.isFinite() || targetR == curR) continue
            val newSum = sum + drift + cr * (targetR - curR)
            if (shortfall(newSum, 0.0, tol, u) == 0.0) sink.addCompound(listOf(discrete(), Move.RealSet(r, targetR)))
        }
    }

    // Twice the tolerance to spare, so the proposed sum is not lost to rounding.
    private fun goalSum(want: Boolean, hi: Double, lo: Double, tol: Double, u: Double): Double? {
        val margin = if (exactStrictCheck) {
            if (strict) u else 0.0
        } else {
            2.0 * tol
        }
        if (interval != null) {
            val lower = interval.lower
            val upper = interval.upper
            return when {
                lower != null && sideShortfall((lower - hi) - lo, interval.lowerStrict, tol, u) > 0.0 ->
                    lower + if (interval.lowerStrict) maxOf(margin, u) else 0.0
                upper != null && sideShortfall((hi - upper) + lo, interval.upperStrict, tol, u) > 0.0 ->
                    upper - if (interval.upperStrict) maxOf(margin, u) else 0.0
                else -> null
            }
        }
        val bump = maxOf(margin, u)
        return when (op) {
            LinearOp.LE -> if (want) bound - margin else bound + bump
            LinearOp.GE -> if (want) bound + margin else bound - bump
            LinearOp.EQ -> if (want) bound else bound + bump
            LinearOp.NE -> if (want) bound + bump else bound
        }
    }

    internal companion object {
        fun ofFloatStorage(factor: Linear, storage: LinearStorage.Float64): FloatLinearInvariant {
            val boolCount = factor.boolLits.size
            val boolCoeffs = DoubleArray(boolCount) { storage.discreteCoefficients.at(it) }
            val rawIntCoeffs = DoubleArray(factor.vars.size) { storage.discreteCoefficients.at(boolCount + it) }
            val rawRealCoeffs = storage.realCoefficients.toDoubleArray()
            val (ints, intCoeffs) = coalesce(factor.vars, rawIntCoeffs)
            val (reals, realCoeffs) = coalesce(factor.realVars, rawRealCoeffs)
            return FloatLinearInvariant(
                boolLits = factor.boolLits,
                boolCoeffs = boolCoeffs,
                intVars = ints,
                intCoeffs = intCoeffs,
                realVars = reals,
                realCoeffs = realCoeffs,
                op = if (storage.isRange) LinearOp.EQ else factor.op,
                bound = if (storage.isRange) 0.0 else storage.primaryConstants.bound,
                strict = !storage.isRange && factor.strict,
                reification = factor.reification,
                activatorLit = factor.activatorLit,
                interval = if (storage.isRange) storage.intervalOrNull else null,
                toleranceMode = if (reals.isEmpty()) ToleranceMode.STRICT_ZERO else ToleranceMode.NUMERICAL,
            )
        }

        fun ofExactMixed(
            factor: Linear,
            interval: LinearRowSet.Interval<BigInt>?,
        ): FloatLinearInvariant {
            val constants = factor.constants as IntegralConstants
            val boolCount = factor.boolLits.size
            val intCount = factor.vars.size
            val realCount = factor.realVars.size
            val totalTerms = boolCount + intCount + realCount
            var maximum = bigIntOf(1)
            val boundMag = constants.exactBound.abs()
            if (boundMag > maximum) maximum = boundMag
            interval?.lower?.abs()?.let { if (it > maximum) maximum = it }
            interval?.upper?.abs()?.let { if (it > maximum) maximum = it }
            for (k in 0 until totalTerms) {
                val mag = constants.exactCoeff(k).abs()
                if (mag > maximum) maximum = mag
            }
            fun scaled(v: BigInt): Double = BigFraction.of(v, maximum).toDouble()
            val boolCoeffs = DoubleArray(boolCount) { scaled(constants.exactCoeff(it)) }
            val rawIntCoeffs = DoubleArray(intCount) { scaled(constants.exactCoeff(boolCount + it)) }
            val rawRealCoeffs = DoubleArray(realCount) { scaled(constants.exactCoeff(boolCount + intCount + it)) }
            val (ints, intCoeffs) = coalesce(factor.vars, rawIntCoeffs)
            val (reals, realCoeffs) = coalesce(factor.realVars, rawRealCoeffs)
            val scaledInterval = interval?.let {
                LinearRowSet.Interval(
                    lower = it.lower?.let(::scaled),
                    upper = it.upper?.let(::scaled),
                    lowerStrict = it.lowerStrict,
                    upperStrict = it.upperStrict,
                )
            }
            return FloatLinearInvariant(
                boolLits = factor.boolLits,
                boolCoeffs = boolCoeffs,
                intVars = ints,
                intCoeffs = intCoeffs,
                realVars = reals,
                realCoeffs = realCoeffs,
                op = if (scaledInterval != null) LinearOp.EQ else factor.op,
                bound = if (scaledInterval != null) 0.0 else scaled(constants.exactBound),
                strict = scaledInterval == null && factor.strict,
                reification = factor.reification,
                activatorLit = factor.activatorLit,
                interval = scaledInterval,
                toleranceMode = ToleranceMode.EXACT_ROUNDING,
            )
        }

        private fun coalesce(vars: IntArray, coeffs: DoubleArray): Pair<IntArray, DoubleArray> {
            if (vars.size <= 1) return vars to coeffs
            val map = LinkedHashMap<Int, Double>(vars.size)
            for (i in vars.indices) {
                val v = vars[i]
                map[v] = (map[v] ?: 0.0) + coeffs[i]
            }
            if (map.size == vars.size) return vars to coeffs
            val outVars = IntArray(map.size)
            val outCoeffs = DoubleArray(map.size)
            var idx = 0
            for ((v, c) in map) {
                outVars[idx] = v
                outCoeffs[idx] = c
                idx++
            }
            return outVars to outCoeffs
        }

        private fun twoSumIntoCandidate(acc: FloatSum, delta1: Double, delta2: Double): Boolean {
            acc.candidate.copyFrom(acc.sum)
            return acc.candidate.add(delta1) && acc.candidate.add(delta2)
        }
    }
}

internal class RealProductInvariant(
    private val intOperand: Int,
    private val realOperand: Int,
    private val result: Int,
) : Invariant {

    private fun degree(k: Long, x: Double, y: Double, softCap: Int, solveTolerance: Double): Int =
        numericalEqualityDegree(k.toDouble() * x, y, softCap, solveTolerance)

    private fun current(state: LocalSearchState, k: Long = state.assignment.intValue(intOperand)): Int = degree(
        k,
        state.assignment.realValue(realOperand),
        state.assignment.realValue(result),
        state.violationSoftCap,
        state.realSolveTolerance,
    )

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = current(state) > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = current(state)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int =
        if (intVar == intOperand) current(state, newValue) - state.factorDegree[factorId] else 0

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int =
        if (intVar == intOperand) current(state) - current(state, oldValue) else 0

    override fun deltaIfRealSet(state: LocalSearchState, factorId: Int, realVar: Int, newValue: Double): Int {
        val k = state.assignment.intValue(intOperand)
        val x = if (realVar == realOperand) newValue else state.assignment.realValue(realOperand)
        val y = if (realVar == result) newValue else state.assignment.realValue(result)
        return degree(k, x, y, state.violationSoftCap, state.realSolveTolerance) - state.factorDegree[factorId]
    }

    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int {
        val k = state.assignment.intValue(intOperand)
        val x = state.assignment.realValue(realOperand)
        val y = state.assignment.realValue(result)
        val oldX = if (realVar == realOperand) oldValue else x
        val oldY = if (realVar == result) oldValue else y
        return degree(k, x, y, state.violationSoftCap, state.realSolveTolerance) -
            degree(k, oldX, oldY, state.violationSoftCap, state.realSolveTolerance)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (current(state) == 0) return
        val k = state.assignment.intValue(intOperand)
        val x = state.assignment.realValue(realOperand)
        val y = state.assignment.realValue(result)
        val lower = state.problem.realLower
        val upper = state.problem.realUpper
        val product = (k.toDouble() * x).coerceIn(lower[result], upper[result])
        if (product.isFinite()) sink.addRealSet(result, product)
        if (k != 0L) {
            val operand = (y / k.toDouble()).coerceIn(lower[realOperand], upper[realOperand])
            if (operand.isFinite()) sink.addRealSet(realOperand, operand)
        }
        if (x != 0.0) {
            val ratio = (y / x).let {
                if (it.isFinite() && abs(it) < Long.MAX_VALUE.toDouble()) it.roundToLong() else null
            }
            if (ratio != null) {
                val clamped = state.rootDomains[intOperand].clamp(ratio)
                if (clamped != k) sink.addChannelingIntSet(state, intOperand, clamped)
            }
        }
    }
}
