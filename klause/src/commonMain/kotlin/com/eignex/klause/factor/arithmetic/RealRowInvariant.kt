package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.VariableJumpInvariant
import com.eignex.util.collections.IntIntMap
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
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

    private val tolerance: Double = when (toleranceMode) {
        ToleranceMode.STRICT_ZERO -> 0.0
        ToleranceMode.EXACT_ROUNDING -> EXACT_ROUNDING_TOLERANCE * scale
        ToleranceMode.NUMERICAL -> TOLERANCE_PER_SCALE * scale
    }
    private val unit: Double = UNIT_PER_SCALE * scale

    // Double-double accumulator (Knuth TwoSum) with non-finite overflow guard.
    private class FloatSum {
        var hi: Double = 0.0
        var lo: Double = 0.0
        var overflowed: Boolean = false
        var lastWrittenBits: Long = 0L
        var candHi: Double = 0.0
        var candLo: Double = 0.0
        var candOverflowed: Boolean = false

        fun value(): Double = if (overflowed) Double.NaN else hi + lo

        fun reset() {
            hi = 0.0
            lo = 0.0
            overflowed = false
        }

        fun setCandidate(h: Double, l: Double, ov: Boolean) {
            candHi = h
            candLo = l
            candOverflowed = ov
        }

        fun syncFromPayload(payloadValue: Double) {
            val bits = payloadValue.toRawBits()
            if (bits == lastWrittenBits) return
            hi = payloadValue
            lo = 0.0
            overflowed = !payloadValue.isFinite()
            lastWrittenBits = bits
        }

        fun writePayload(state: LocalSearchState, factorId: Int): Double {
            val v = value()
            if (factorId < state.doublePayload.size) {
                state.doublePayload[factorId] = v
                lastWrittenBits = v.toRawBits()
            }
            return v
        }

        fun add(term: Double) {
            if (!term.isFinite()) {
                overflowed = true
                hi = Double.NaN
                lo = 0.0
                return
            }
            if (overflowed) return
            val s = hi + term
            if (!s.isFinite()) {
                overflowed = true
                hi = Double.NaN
                lo = 0.0
                return
            }
            val v = s - hi
            val e = (hi - (s - v)) + (term - v)
            val newLo = lo + e
            val normHi = s + newLo
            if (!normHi.isFinite()) {
                overflowed = true
                hi = Double.NaN
                lo = 0.0
                return
            }
            hi = normHi
            lo = newLo - (normHi - s)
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
            created.hi = payload
            created.overflowed = !payload.isFinite()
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

    internal fun solveForReal(state: LocalSearchState, factorId: Int, realVar: Int): Double {
        val c = realCoeff(realVar)
        if (c == 0.0 || !c.isFinite()) return Double.NaN
        val acc = sumOf(state, factorId)
        val cur = state.assignment.realValue(realVar)
        if (acc.overflowed || !cur.isFinite() || !twoSumIntoCandidate(acc, -(c * cur), 0.0)) {
            freshSumIntoCandidate(state, acc, changedReal = realVar, realValue = 0.0)
        }
        if (acc.candOverflowed) return Double.NaN
        val residual = (bound - acc.candHi) - acc.candLo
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
        if (!acc.overflowed && oldTerm.isFinite() && newTerm.isFinite()) {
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
        var hi = 0.0
        var lo = 0.0
        fun accum(term: Double): Boolean {
            if (!term.isFinite()) return false
            val s = hi + term
            if (!s.isFinite()) return false
            val v = s - hi
            val e = (hi - (s - v)) + (term - v)
            val newLo = lo + e
            val normHi = s + newLo
            if (!normHi.isFinite()) return false
            hi = normHi
            lo = newLo - (normHi - s)
            return true
        }
        for (k in boolLits.indices) {
            val lit = boolLits[k]
            val v = Lit.variable(lit)
            val cur = state.assignment.boolValue(v)
            val truth = if (v == flippedBool) !cur else cur
            if (Lit.evaluate(lit, truth) && !accum(boolCoeffs[k])) {
                acc.setCandidate(Double.NaN, 0.0, true)
                return
            }
        }
        for (i in intVars.indices) {
            val v = intVars[i]
            val value = if (v == changedInt) intValue else state.assignment.intValue(v)
            if (!accum(intCoeffs[i] * value.toDouble())) {
                acc.setCandidate(Double.NaN, 0.0, true)
                return
            }
        }
        for (i in realVars.indices) {
            val r = realVars[i]
            val value = if (r == changedReal) realValue else state.assignment.realValue(r)
            if (!accum(realCoeffs[i] * value)) {
                acc.setCandidate(Double.NaN, 0.0, true)
                return
            }
        }
        acc.setCandidate(hi, lo, false)
    }

    private fun shortfall(hi: Double, lo: Double): Double {
        if (!hi.isFinite() || !lo.isFinite()) return Double.POSITIVE_INFINITY
        if (interval != null) {
            val lower = interval.lower?.let { (it - hi) - lo }
            val upper = interval.upper?.let { (hi - it) + lo }
            val missingLower = lower?.let { sideShortfall(it, interval.lowerStrict) } ?: 0.0
            val missingUpper = upper?.let { sideShortfall(it, interval.upperStrict) } ?: 0.0
            return maxOf(missingLower, missingUpper)
        }
        val r = (hi - bound) + lo
        if (!r.isFinite()) return Double.POSITIVE_INFINITY
        return when (op) {
            LinearOp.LE -> if (strict) {
                if (exactStrictCheck) if (r < 0.0) 0.0 else maxOf(unit, r)
                else maxOf(0.0, r + tolerance)
            } else if (r <= tolerance) {
                0.0
            } else {
                r
            }

            LinearOp.GE -> if (strict) {
                if (exactStrictCheck) if (r > 0.0) 0.0 else maxOf(unit, -r)
                else maxOf(0.0, tolerance - r)
            } else if (-r <= tolerance) {
                0.0
            } else {
                -r
            }

            LinearOp.EQ -> if (abs(r) <= tolerance) 0.0 else abs(r)

            LinearOp.NE -> if (abs(r) > tolerance) 0.0 else if (exactStrictCheck) 1.0 else tolerance
        }
    }

    private fun sideShortfall(residual: Double, isStrict: Boolean): Double = when {
        !residual.isFinite() -> Double.POSITIVE_INFINITY
        isStrict -> if (exactStrictCheck) if (residual < 0.0) 0.0 else maxOf(unit, residual)
        else maxOf(0.0, residual + tolerance)
        residual <= tolerance -> 0.0
        else -> residual
    }

    private fun bodyDegree(hi: Double, lo: Double, softCap: Int): Int {
        val miss = shortfall(hi, lo)
        if (miss == 0.0) return 0
        if (!miss.isFinite()) return softCap
        val units = ceil(miss / unit)
        return compressViolation(
            if (units >= Long.MAX_VALUE.toDouble()) Long.MAX_VALUE else maxOf(1L, units.toLong()),
            softCap,
        )
    }

    private fun degree(hi: Double, lo: Double, overflowed: Boolean, active: Boolean, softCap: Int): Int {
        if (reification == Linear.Reification.IMPLIED && !active) return 0
        if (overflowed || !hi.isFinite() || !lo.isFinite()) return softCap
        return when (reification) {
            Linear.Reification.NONE, Linear.Reification.IMPLIED -> bodyDegree(hi, lo, softCap)
            Linear.Reification.EQUIVALENT -> reifiedDegree(active, shortfall(hi, lo) == 0.0) {
                bodyDegree(hi, lo, softCap)
            }
        }
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val acc = sumOf(state, factorId)
        acc.reset()
        for (k in boolLits.indices) {
            val lit = boolLits[k]
            if (Lit.evaluate(lit, state.assignment.boolValue(Lit.variable(lit)))) acc.add(boolCoeffs[k])
        }
        for (i in intVars.indices) acc.add(intCoeffs[i] * state.assignment.intValue(intVars[i]).toDouble())
        for (i in realVars.indices) acc.add(realCoeffs[i] * state.assignment.realValue(realVars[i]))
        acc.writePayload(state, factorId)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = violationDegree(state, factorId) > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val acc = sumOf(state, factorId)
        return degree(acc.hi, acc.lo, acc.overflowed, isActive(state), state.violationSoftCap)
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
        return degree(acc.candHi, acc.candLo, acc.candOverflowed, active, state.violationSoftCap) -
            state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val c = intCoeff(intVar)
        if (c == 0.0) return 0
        val acc = sumOf(state, factorId)
        val oldHi = acc.hi
        val oldLo = acc.lo
        val oldOv = acc.overflowed
        val oldTerm = c * oldValue.toDouble()
        val newTerm = c * state.assignment.intValue(intVar).toDouble()
        commitStep(state, factorId, acc, oldTerm, newTerm)
        val active = isActive(state)
        return degree(acc.hi, acc.lo, acc.overflowed, active, state.violationSoftCap) -
            degree(oldHi, oldLo, oldOv, active, state.violationSoftCap)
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
        return degree(acc.candHi, acc.candLo, acc.candOverflowed, active, state.violationSoftCap) -
            state.factorDegree[factorId]
    }

    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int {
        val c = realCoeff(realVar)
        if (c == 0.0) return 0
        val acc = sumOf(state, factorId)
        val oldHi = acc.hi
        val oldLo = acc.lo
        val oldOv = acc.overflowed
        val oldTerm = c * oldValue
        val newTerm = c * state.assignment.realValue(realVar)
        commitStep(state, factorId, acc, oldTerm, newTerm)
        val active = isActive(state)
        return degree(acc.hi, acc.lo, acc.overflowed, active, state.violationSoftCap) -
            degree(oldHi, oldLo, oldOv, active, state.violationSoftCap)
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val (removed, added) = boolStep(state, boolVar, alreadyFlipped = false)
        if (boolVar != activatorVar && removed == added) return 0
        val nextActive = if (boolVar == activatorVar) !isActive(state) else isActive(state)
        val acc = sumOf(state, factorId)
        return if (removed == added) {
            degree(acc.hi, acc.lo, acc.overflowed, nextActive, state.violationSoftCap) - state.factorDegree[factorId]
        } else {
            loadCandidate(state, acc, removed, added, flippedBool = boolVar)
            degree(acc.candHi, acc.candLo, acc.candOverflowed, nextActive, state.violationSoftCap) -
                state.factorDegree[factorId]
        }
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val (removed, added) = boolStep(state, boolVar, alreadyFlipped = true)
        if (boolVar != activatorVar && removed == added) return 0
        val acc = sumOf(state, factorId)
        val oldHi = acc.hi
        val oldLo = acc.lo
        val oldOv = acc.overflowed
        val activeNow = isActive(state)
        val activeBefore = if (boolVar == activatorVar) !activeNow else activeNow
        if (removed != added) commitStep(state, factorId, acc, removed, added)
        return degree(acc.hi, acc.lo, acc.overflowed, activeNow, state.violationSoftCap) -
            degree(oldHi, oldLo, oldOv, activeBefore, state.violationSoftCap)
    }

    private fun commitStep(
        state: LocalSearchState,
        factorId: Int,
        acc: FloatSum,
        oldTerm: Double,
        newTerm: Double,
    ) {
        if (!acc.overflowed && oldTerm.isFinite() && newTerm.isFinite()) {
            acc.add(-oldTerm)
            acc.add(newTerm)
            if (!acc.overflowed) {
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
        val sum = acc.value()
        val want = reification != Linear.Reification.EQUIVALENT || active
        if (!acc.overflowed && (shortfall(acc.hi, acc.lo) == 0.0) == want) return
        if (activatorVar >= 0) sink.addBoolFlip(activatorVar)
        if (!sum.isFinite()) return
        val goal = goalSum(want, acc.hi, acc.lo) ?: return
        val needIncrease = goal > sum
        if (boolLits.isNotEmpty()) {
            val m = boolLits.size
            val sampled = m > REPAIR_SAMPLE_CAP
            repeat(if (sampled) REPAIR_SAMPLE_CAP else m) { k ->
                val idx = if (sampled) state.rng.nextInt(m) else k
                val lit = boolLits[idx]
                val v = Lit.variable(lit)
                val c = boolCoeffs[idx]
                if (c == 0.0) return@repeat
                val holds = Lit.evaluate(lit, state.assignment.boolValue(v))
                val step = if (holds) -c else c
                if ((step > 0.0) == needIncrease || (op == LinearOp.NE && want)) sink.addBoolFlip(v)
            }
        }
        val rn = realVars.size
        val sampledReals = rn > REPAIR_SAMPLE_CAP
        repeat(if (sampledReals) REPAIR_SAMPLE_CAP else rn) { k ->
            val i = if (sampledReals) state.rng.nextInt(rn) else k
            val c = realCoeffs[i]
            if (c == 0.0) return@repeat
            val r = realVars[i]
            val cur = state.assignment.realValue(r)
            val target = (cur + (goal - sum) / c).coerceIn(state.problem.realLower[r], state.problem.realUpper[r])
            if (target.isFinite() && target != cur) sink.addRealSet(r, target)
        }
        val inN = intVars.size
        val sampledInts = inN > REPAIR_SAMPLE_CAP
        repeat(if (sampledInts) REPAIR_SAMPLE_CAP else inN) { k ->
            val i = if (sampledInts) state.rng.nextInt(inN) else k
            val c = intCoeffs[i]
            if (c == 0.0) return@repeat
            val v = intVars[i]
            val cur = state.assignment.intValue(v)
            val exact = cur + (goal - sum) / c
            if (!exact.isFinite()) return@repeat
            // Round so the term overshoots the goal rather than stopping short of it.
            val rounded = if ((goal >= sum) == (c > 0.0)) ceil(exact) else floor(exact)
            if (abs(rounded) >= Long.MAX_VALUE.toDouble()) return@repeat
            val clamped = state.rootDomains[v].clamp(rounded.toLong())
            if (clamped != cur) sink.addChannelingIntSet(state, v, clamped)
        }
    }

    override fun proposeIntJumps(state: LocalSearchState, factorId: Int, intVar: Int, sink: MoveSink) {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return
        val c = intCoeff(intVar)
        if (c == 0.0) return
        val acc = sumOf(state, factorId)
        val sum = acc.value()
        if (!sum.isFinite()) return
        val want = reification != Linear.Reification.EQUIVALENT || active
        val cur = state.assignment.intValue(intVar)
        val dom = state.rootDomains[intVar]
        fun emitForGoal(goal: Double) {
            val exact = cur + (goal - sum) / c
            if (!exact.isFinite()) return
            val rounded = if ((goal >= sum) == (c > 0.0)) ceil(exact) else floor(exact)
            if (abs(rounded) >= Long.MAX_VALUE.toDouble()) return
            val clamped = dom.clamp(rounded.toLong())
            if (clamped != cur) sink.addChannelingIntSet(state, intVar, clamped)
        }
        val bounds = interval
        if (bounds != null && want) {
            bounds.lower?.let { low -> if (low.isFinite()) emitForGoal(if (bounds.lowerStrict) low + unit else low) }
            bounds.upper?.let { high ->
                if (high.isFinite()) emitForGoal(if (bounds.upperStrict) high - unit else high)
            }
            return
        }
        val goal = jumpGoal(want, acc.hi, acc.lo) ?: return
        emitForGoal(goal)
    }

    override fun proposeRealJumps(state: LocalSearchState, factorId: Int, realVar: Int, sink: MoveSink) {
        val active = isActive(state)
        if (reification == Linear.Reification.IMPLIED && !active) return
        val c = realCoeff(realVar)
        if (c == 0.0) return
        val acc = sumOf(state, factorId)
        val sum = acc.value()
        if (!sum.isFinite()) return
        val want = reification != Linear.Reification.EQUIVALENT || active
        val cur = state.assignment.realValue(realVar)
        val lo = state.problem.realLower[realVar]
        val hi = state.problem.realUpper[realVar]
        fun emitForGoal(goal: Double) {
            val target = (cur + (goal - sum) / c).coerceIn(lo, hi)
            if (target.isFinite() && target != cur) sink.addRealSet(realVar, target)
        }
        val bounds = interval
        if (bounds != null && want) {
            bounds.lower?.let { low -> if (low.isFinite()) emitForGoal(if (bounds.lowerStrict) low + unit else low) }
            bounds.upper?.let { high ->
                if (high.isFinite()) emitForGoal(if (bounds.upperStrict) high - unit else high)
            }
            return
        }
        val goal = jumpGoal(want, acc.hi, acc.lo) ?: return
        emitForGoal(goal)
    }

    private fun jumpGoal(want: Boolean, hi: Double, lo: Double): Double? {
        goalSum(want, hi, lo)?.let { return it }
        if (!want) return null
        return when (op) {
            LinearOp.LE -> if (strict) bound - unit else bound
            LinearOp.GE -> if (strict) bound + unit else bound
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
        val sum = acc.value()
        if (!sum.isFinite() || shortfall(acc.hi, acc.lo) != 0.0) return
        val realLimit = minOf(realVars.size, COUPLED_REAL_CAP)
        val discreteLimit = minOf(intVars.size, COUPLED_DISCRETE_CAP)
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
                for (ri in 0 until realLimit) {
                    val r = realVars[ri]
                    val cr = realCoeffs[ri]
                    if (cr == 0.0) continue
                    val curR = state.assignment.realValue(r)
                    val targetR = (curR - drift / cr).coerceIn(state.problem.realLower[r], state.problem.realUpper[r])
                    if (!targetR.isFinite() || targetR == curR) continue
                    val newSum = sum + drift + cr * (targetR - curR)
                    if (shortfall(newSum, 0.0) == 0.0) {
                        sink.addCompound(listOf(Move.IntSet(v, next), Move.RealSet(r, targetR)))
                    }
                }
            }
        }
        val boolLimit = minOf(boolLits.size, COUPLED_DISCRETE_CAP)
        for (bi in 0 until boolLimit) {
            val lit = boolLits[bi]
            val cb = boolCoeffs[bi]
            if (cb == 0.0) continue
            val bv = Lit.variable(lit)
            val holds = Lit.evaluate(lit, state.assignment.boolValue(bv))
            val drift = if (holds) -cb else cb
            for (ri in 0 until realLimit) {
                val r = realVars[ri]
                val cr = realCoeffs[ri]
                if (cr == 0.0) continue
                val curR = state.assignment.realValue(r)
                val targetR = (curR - drift / cr).coerceIn(state.problem.realLower[r], state.problem.realUpper[r])
                if (!targetR.isFinite() || targetR == curR) continue
                val newSum = sum + drift + cr * (targetR - curR)
                if (shortfall(newSum, 0.0) == 0.0) {
                    sink.addCompound(listOf(Move.BoolFlip(bv), Move.RealSet(r, targetR)))
                }
            }
        }
    }

    // Twice the tolerance to spare, so the proposed sum is not lost to rounding.
    private fun goalSum(want: Boolean, hi: Double, lo: Double): Double? {
        val margin = if (exactStrictCheck) {
            if (strict) unit else 0.0
        } else {
            2.0 * tolerance
        }
        if (interval != null) {
            val lower = interval.lower
            val upper = interval.upper
            return when {
                lower != null && sideShortfall((lower - hi) - lo, interval.lowerStrict) > 0.0 ->
                    lower + if (interval.lowerStrict) maxOf(margin, unit) else 0.0
                upper != null && sideShortfall((hi - upper) + lo, interval.upperStrict) > 0.0 ->
                    upper - if (interval.upperStrict) maxOf(margin, unit) else 0.0
                else -> null
            }
        }
        val bump = maxOf(margin, unit)
        return when (op) {
            LinearOp.LE -> if (want) bound - margin else bound + bump
            LinearOp.GE -> if (want) bound + margin else bound - bump
            LinearOp.EQ -> if (want) bound else bound + bump
            LinearOp.NE -> if (want) bound + bump else bound
        }
    }

    internal companion object {
        const val EXACT_ROUNDING_TOLERANCE: Double = 1e-14
        const val TOLERANCE_PER_SCALE: Double = 1e-9
        const val UNIT_PER_SCALE: Double = 1e-6
        const val REPAIR_SAMPLE_CAP: Int = 256
        const val COUPLED_DISCRETE_CAP: Int = 16
        const val COUPLED_REAL_CAP: Int = 4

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
            var h = acc.hi
            var l = acc.lo
            fun step(term: Double): Boolean {
                val s = h + term
                if (!s.isFinite()) return false
                val v = s - h
                val e = (h - (s - v)) + (term - v)
                val newLo = l + e
                val normHi = s + newLo
                if (!normHi.isFinite()) return false
                h = normHi
                l = newLo - (normHi - s)
                return true
            }
            if (!step(delta1) || !step(delta2)) return false
            acc.setCandidate(h, l, false)
            return true
        }
    }
}

internal class RealProductInvariant(
    private val intOperand: Int,
    private val realOperand: Int,
    private val result: Int,
) : Invariant {

    private fun degree(k: Long, x: Double, y: Double, softCap: Int): Int =
        numericalEqualityDegree(k.toDouble() * x, y, softCap)

    private fun current(state: LocalSearchState, k: Long = state.assignment.intValue(intOperand)): Int = degree(
        k,
        state.assignment.realValue(realOperand),
        state.assignment.realValue(result),
        state.violationSoftCap,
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
        return degree(k, x, y, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyRealSet(state: LocalSearchState, factorId: Int, realVar: Int, oldValue: Double): Int {
        val k = state.assignment.intValue(intOperand)
        val x = state.assignment.realValue(realOperand)
        val y = state.assignment.realValue(result)
        val oldX = if (realVar == realOperand) oldValue else x
        val oldY = if (realVar == result) oldValue else y
        return degree(k, x, y, state.violationSoftCap) - degree(k, oldX, oldY, state.violationSoftCap)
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
