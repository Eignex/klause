package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRowSet
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.VariableJumpInvariant
import com.eignex.util.collections.IntIntMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.ExactIntSum
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLong
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.round

// For rows whose running sum may leave 64 bits. Keeps the activity in a reusable tiered `ExactIntSum`
// (`Long -> Int128 -> BigInt`) so scoring moves stays allocation-free within 64 and 128 bits.
internal class ExactLinearInvariant(
    constants: IntegralConstants,
    private val vars: IntArray,
    private val op: LinearOp,
    private val reification: Linear.Reification = Linear.Reification.NONE,
    private val activatorLit: Int = Lit.NONE,
    private val interval: LinearRowSet.Interval<BigInt>? = null,
    private val boolLits: IntArray = IntArray(0),
) : Invariant, VariableJumpInvariant {
    private val activatorVar: Int = if (activatorLit == Lit.NONE) -1 else Lit.variable(activatorLit)
    private val activeTruth: Boolean = activatorLit != Lit.NONE && Lit.isPositive(activatorLit)
    private val boolCoeffs: Array<BigInt> = Array(boolLits.size) { constants.exactCoeff(it) }
    private val coeffs: Array<BigInt> = Array(vars.size) { constants.exactCoeff(boolLits.size + it) }
    private val bound: BigInt = constants.exactBound

    // Null when a constant exceeds `Long` or Boolean terms are present.
    private val longCoeffs: LongArray? = if (boolLits.isNotEmpty()) null else
        (constants as? IntegerConstants)?.let { c -> LongArray(vars.size) { c.coeff(it) } }
    private val longBound: Long = (constants as? IntegerConstants)?.bound ?: 0L
    private val lowerWord = if (longCoeffs == null) null else interval?.lower?.toLong()
    private val upperWord = if (longCoeffs == null) null else interval?.upper?.toLong()

    private val index = IntIntMap.build(vars, IntArray(vars.size) { it }, absent = -1)

    // Carries scratch accumulators so scoring a move allocates nothing in 64- and 128-bit tiers.
    private class Sum {
        val value = ExactIntSum()
        val candidate = ExactIntSum()
        val residual = ExactIntSum()
    }

    private fun sumOf(state: LocalSearchState, factorId: Int): Sum = state.refPayload[factorId] as Sum

    fun exactActivity(state: LocalSearchState, factorId: Int): BigInt = sumOf(state, factorId).value.toBigInt()

    private fun coeffOf(intVar: Int): BigInt {
        val i = index[intVar]
        return if (i < 0) BIG_ZERO else coeffs[i]
    }

    private fun longCoeffOf(intVar: Int): Long {
        val i = index[intVar]
        return if (i < 0) 0L else checkNotNull(longCoeffs)[i]
    }

    // `sign` is the sign of `sum - bound`.
    private fun holdsSign(sign: Int): Boolean = when (op) {
        LinearOp.LE -> sign <= 0
        LinearOp.GE -> sign >= 0
        LinearOp.EQ -> sign == 0
        LinearOp.NE -> sign != 0
    }

    private fun bodyDegree(sign: Int, magnitude: Long, softCap: Int): Int = when (op) {
        LinearOp.NE -> if (sign != 0) 0 else 1
        else -> if (holdsSign(sign)) 0 else compressViolation(magnitude, softCap)
    }

    private fun degreeOf(sign: Int, magnitude: Long, aux: Boolean, softCap: Int): Int = when (reification) {
        Linear.Reification.NONE -> bodyDegree(sign, magnitude, softCap)
        Linear.Reification.IMPLIED -> if (!aux) 0 else bodyDegree(sign, magnitude, softCap)
        Linear.Reification.EQUIVALENT -> reifiedDegree(aux, holdsSign(sign)) { bodyDegree(sign, magnitude, softCap) }
    }

    private fun degree(value: ExactIntSum, scratch: ExactIntSum, aux: Boolean, softCap: Int): Int {
        if (reification == Linear.Reification.IMPLIED && !aux) return 0
        val bounds = interval
        if (bounds != null) {
            if (longCoeffs != null && value.fitsLong() && reification == Linear.Reification.NONE) {
                return intervalDegree(value.toLong(), softCap)
            }
            return intervalDegreeExact(value.toBigInt(), bounds, aux, softCap)
        }
        scratch.copyFrom(value)
        if (longCoeffs != null) scratch.subtract(longBound) else scratch.subtract(bound)
        return degreeOf(scratch.signum(), scratch.saturatedAbsLong(), aux, softCap)
    }

    private fun intervalDegreeExact(
        sum: BigInt,
        bounds: LinearRowSet.Interval<BigInt>,
        aux: Boolean,
        softCap: Int,
    ): Int {
        val distance = when {
            bounds.lower != null && sum < bounds.lower -> bounds.lower - sum
            bounds.upper != null && sum > bounds.upper -> sum - bounds.upper
            else -> BIG_ZERO
        }
        val inRange = distance == BIG_ZERO
        return if (reification == Linear.Reification.EQUIVALENT) {
            reifiedDegree(aux, inRange) { compressViolation(saturatedMagnitude(distance), softCap) }
        } else if (inRange) {
            0
        } else {
            compressViolation(saturatedMagnitude(distance), softCap)
        }
    }

    private fun intervalDegree(value: Long, softCap: Int): Int {
        val distance = when {
            lowerWord != null && value < lowerWord -> lowerWord - value
            upperWord != null && value > upperWord -> value - upperWord
            else -> return 0
        }
        return compressViolation(if (distance < 0L) Long.MAX_VALUE else distance, softCap)
    }

    private fun aux(state: LocalSearchState): Boolean =
        activatorVar >= 0 && state.assignment.boolValue(activatorVar) == activeTruth

    private fun boolDelta(state: LocalSearchState, boolVar: Int, alreadyFlipped: Boolean): BigInt {
        if (boolLits.isEmpty()) return BIG_ZERO
        var delta = BIG_ZERO
        val cur = state.assignment.boolValue(boolVar)
        val after = if (alreadyFlipped) cur else !cur
        for (k in boolLits.indices) {
            val lit = boolLits[k]
            if (Lit.variable(lit) != boolVar) continue
            val holdsAfter = Lit.evaluate(lit, after)
            delta = if (holdsAfter) delta + boolCoeffs[k] else delta - boolCoeffs[k]
        }
        return delta
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val sum = Sum().also { state.refPayload[factorId] = it }
        val acc = sum.value
        for (k in boolLits.indices) {
            val lit = boolLits[k]
            if (Lit.evaluate(lit, state.assignment.boolValue(Lit.variable(lit)))) acc.add(boolCoeffs[k])
        }
        val lc = longCoeffs
        if (lc != null) {
            for (i in vars.indices) acc.addProduct(lc[i], state.assignment.intValue(vars[i]))
        } else {
            for (i in vars.indices) acc.addProduct(coeffs[i], state.assignment.intValue(vars[i]))
        }
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val sum = sumOf(state, factorId)
        return degree(sum.value, sum.residual, aux(state), state.violationSoftCap) > 0
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val sum = sumOf(state, factorId)
        return degree(sum.value, sum.residual, aux(state), state.violationSoftCap)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val aux = aux(state)
        if (reification == Linear.Reification.IMPLIED && !aux) return 0
        val sum = sumOf(state, factorId)
        val old = state.assignment.intValue(intVar)
        sum.candidate.copyFrom(sum.value)
        if (longCoeffs != null) {
            sum.candidate.addDelta(longCoeffOf(intVar), old, newValue)
        } else {
            sum.candidate.addDelta(coeffOf(intVar), old, newValue)
        }
        return degree(sum.candidate, sum.residual, aux, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val sum = sumOf(state, factorId)
        val new = state.assignment.intValue(intVar)
        val aux = aux(state)
        val softCap = state.violationSoftCap
        val before = degree(sum.value, sum.residual, aux, softCap)
        if (longCoeffs != null) {
            sum.value.addDelta(longCoeffOf(intVar), oldValue, new)
        } else {
            sum.value.addDelta(coeffOf(intVar), oldValue, new)
        }
        return degree(sum.value, sum.residual, aux, softCap) - before
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val delta = boolDelta(state, boolVar, alreadyFlipped = false)
        if (boolVar != activatorVar && delta == BIG_ZERO) return 0
        val sum = sumOf(state, factorId)
        val nextAux = if (boolVar == activatorVar) !aux(state) else aux(state)
        val nextDegree = if (delta == BIG_ZERO) {
            degree(sum.value, sum.residual, nextAux, state.violationSoftCap)
        } else {
            sum.candidate.copyFrom(sum.value)
            sum.candidate.add(delta)
            degree(sum.candidate, sum.residual, nextAux, state.violationSoftCap)
        }
        return nextDegree - state.factorDegree[factorId]
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val delta = boolDelta(state, boolVar, alreadyFlipped = true)
        if (boolVar != activatorVar && delta == BIG_ZERO) return 0
        val sum = sumOf(state, factorId)
        val auxNow = aux(state)
        val auxBefore = if (boolVar == activatorVar) !auxNow else auxNow
        val before = degree(sum.value, sum.residual, auxBefore, state.violationSoftCap)
        if (delta != BIG_ZERO) sum.value.add(delta)
        return degree(sum.value, sum.residual, auxNow, state.violationSoftCap) - before
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val sum = sumOf(state, factorId)
        val aux = aux(state)
        if (reification == Linear.Reification.IMPLIED && !aux) return
        if (interval != null) {
            proposeIntervalRepairs(state, sum, aux, sink)
            return
        }
        val want = reification != Linear.Reification.EQUIVALENT || aux
        val sign = residualSign(sum)
        if (holdsSign(sign) == want) return
        if (activatorVar >= 0) sink.addBoolFlip(activatorVar)
        if (boolLits.isNotEmpty()) {
            val needIncrease = when (op) {
                LinearOp.LE -> !want
                LinearOp.GE -> want
                LinearOp.EQ -> want && sign < 0
                LinearOp.NE -> !want && sign < 0
            }
            val needAny = (op == LinearOp.NE && want) || (op == LinearOp.EQ && !want)
            val m = boolLits.size
            val sampledBools = m > LINEAR_REPAIR_SAMPLE_CAP
            repeat(if (sampledBools) LINEAR_REPAIR_SAMPLE_CAP else m) { k ->
                val idx = if (sampledBools) state.rng.nextInt(m) else k
                val lit = boolLits[idx]
                val v = Lit.variable(lit)
                val c = boolCoeffs[idx]
                if (c == BIG_ZERO) return@repeat
                val holds = Lit.evaluate(lit, state.assignment.boolValue(v))
                val stepPositive = if (holds) c < BIG_ZERO else c > BIG_ZERO
                if (needAny || stepPositive == needIncrease) sink.addBoolFlip(v)
            }
        }
        // A wide-constant row works its targets out exactly; every other row only proposes them, and each proposal
        // is scored exactly before it is taken, so a target that lands one value off costs a candidate, not a fact.
        val exactSum = if (longCoeffs == null) sum.value.toBigInt() else null
        val n = vars.size
        val sampled = n > LINEAR_REPAIR_SAMPLE_CAP
        repeat(if (sampled) LINEAR_REPAIR_SAMPLE_CAP else n) { k ->
            val i = if (sampled) state.rng.nextInt(n) else k
            val v = vars[i]
            val c = coeffs[i]
            if (c == BIG_ZERO) return@repeat
            val cur = state.assignment.intValue(v)
            val d = state.rootDomains[v]
            if (op == LinearOp.NE || (op == LinearOp.EQ && !want)) {
                if (cur > d.min) sink.addChannelingIntSet(state, v, d.lower(cur))
                if (cur < d.max) sink.addChannelingIntSet(state, v, d.higher(cur))
                return@repeat
            }
            val clamped = if (exactSum != null) {
                val target = target(c, bound - (exactSum - c * bigIntOf(cur)), want) ?: return@repeat
                clampExact(d, target)
            } else {
                d.clamp(proposedTarget(sum, checkNotNull(longCoeffs)[i], cur, want) ?: return@repeat)
            }
            if (clamped != cur) sink.addChannelingIntSet(state, v, clamped)
        }
    }

    override fun proposeIntJumps(state: LocalSearchState, factorId: Int, intVar: Int, sink: MoveSink) {
        val aux = aux(state)
        if (reification == Linear.Reification.IMPLIED && !aux) return
        val i = index[intVar]
        if (i < 0) return
        val c = coeffs[i]
        if (c == BIG_ZERO) return
        val cur = state.assignment.intValue(intVar)
        val d = state.rootDomains[intVar]
        val sum = sumOf(state, factorId)
        val want = reification != Linear.Reification.EQUIVALENT || aux
        val bounds = interval
        if (bounds != null) {
            if (!want) return
            val activity = sum.value.toBigInt()
            val cCur = c * bigIntOf(cur)
            bounds.lower?.let { low ->
                val residual = low - activity + cCur
                val target = if (c > BIG_ZERO) ceilDiv(residual, c) else floorDiv(residual, c)
                val clamped = clampExact(d, target)
                if (clamped != cur) sink.addChannelingIntSet(state, intVar, clamped)
            }
            bounds.upper?.let { high ->
                val residual = high - activity + cCur
                val target = if (c > BIG_ZERO) floorDiv(residual, c) else ceilDiv(residual, c)
                val clamped = clampExact(d, target)
                if (clamped != cur) sink.addChannelingIntSet(state, intVar, clamped)
            }
            return
        }
        val clamped = if (longCoeffs == null) {
            val remaining = bound - (sum.value.toBigInt() - c * bigIntOf(cur))
            val target = target(c, remaining, want) ?: return
            clampExact(d, target)
        } else {
            val target = proposedTarget(sum, longCoeffs[i], cur, want) ?: return
            d.clamp(target)
        }
        if (clamped != cur) sink.addChannelingIntSet(state, intVar, clamped)
    }

    private fun proposeIntervalRepairs(state: LocalSearchState, sum: Sum, aux: Boolean, sink: MoveSink) {
        val bounds = checkNotNull(interval)
        val activity = sum.value.toBigInt()
        val below = bounds.lower?.let { activity < it } == true
        val above = bounds.upper?.let { activity > it } == true
        val inRange = !below && !above
        val want = reification != Linear.Reification.EQUIVALENT || aux
        if (inRange == want) return
        if (activatorVar >= 0) sink.addBoolFlip(activatorVar)
        if (!want) return
        val endpoint = if (below) bounds.lower else bounds.upper
        if (endpoint == null) return
        if (boolLits.isNotEmpty()) {
            val m = boolLits.size
            val sampledBools = m > LINEAR_REPAIR_SAMPLE_CAP
            repeat(if (sampledBools) LINEAR_REPAIR_SAMPLE_CAP else m) { k ->
                val idx = if (sampledBools) state.rng.nextInt(m) else k
                val lit = boolLits[idx]
                val v = Lit.variable(lit)
                val c = boolCoeffs[idx]
                if (c == BIG_ZERO) return@repeat
                val holds = Lit.evaluate(lit, state.assignment.boolValue(v))
                val stepPositive = if (holds) c < BIG_ZERO else c > BIG_ZERO
                if (stepPositive == below) sink.addBoolFlip(v)
            }
        }
        val sampled = vars.size > LINEAR_REPAIR_SAMPLE_CAP
        repeat(if (sampled) LINEAR_REPAIR_SAMPLE_CAP else vars.size) { position ->
            val index = if (sampled) state.rng.nextInt(vars.size) else position
            val coefficient = coeffs[index]
            if (coefficient == BIG_ZERO) return@repeat
            val variable = vars[index]
            val current = state.assignment.intValue(variable)
            val residual = endpoint - activity + coefficient * bigIntOf(current)
            val target = if (below == (coefficient > BIG_ZERO)) ceilDiv(residual, coefficient)
            else floorDiv(residual, coefficient)
            val clamped = clampExact(state.rootDomains[variable], target)
            if (clamped != current) sink.addChannelingIntSet(state, variable, clamped)
        }
    }

    private fun residualSign(sum: Sum): Int =
        if (longCoeffs != null) sum.value.compareTo(longBound) else sum.value.compareTo(bound)

    // Exact when `bound − (sum − c·cur)` fits `Long`, otherwise estimated in `Double`.
    private fun proposedTarget(sum: Sum, c: Long, cur: Long, want: Boolean): Long? {
        val remaining = sum.candidate
        remaining.set(longBound)
        remaining.subtract(sum.value)
        remaining.addProduct(c, cur)
        if (remaining.fitsLong()) {
            val value = remaining.toLong()
            if (!(value == Long.MIN_VALUE && c == -1L)) return longTarget(c, value, want)
        }
        return doubleTarget(c, remaining.toDouble() / c.toDouble(), want)
    }

    private fun longTarget(c: Long, remaining: Long, want: Boolean): Long? {
        val positive = c > 0L
        val floor = remaining.floorDiv(c)
        val ceil = if (remaining % c == 0L) floor else floor + 1L
        return when (op) {
            LinearOp.EQ -> if (remaining % c == 0L) floor else null

            LinearOp.LE -> when {
                want -> if (positive) floor else ceil
                positive -> floor + 1L
                else -> ceil - 1L
            }

            LinearOp.GE -> when {
                want -> if (positive) ceil else floor
                positive -> ceil - 1L
                else -> floor + 1L
            }

            LinearOp.NE -> null
        }
    }

    private fun doubleTarget(c: Long, quotient: Double, want: Boolean): Long? {
        if (quotient.isNaN()) return null
        val positive = c > 0L
        val floor = saturatedLong(floor(quotient))
        val ceil = saturatedLong(ceil(quotient))
        return when (op) {
            LinearOp.EQ -> saturatedLong(round(quotient))

            LinearOp.LE -> when {
                want -> if (positive) floor else ceil
                positive -> floor + if (floor == Long.MAX_VALUE) 0L else 1L
                else -> ceil - if (ceil == Long.MIN_VALUE) 0L else 1L
            }

            LinearOp.GE -> when {
                want -> if (positive) ceil else floor
                positive -> ceil - if (ceil == Long.MIN_VALUE) 0L else 1L
                else -> floor + if (floor == Long.MAX_VALUE) 0L else 1L
            }

            LinearOp.NE -> null
        }
    }

    // `remaining` is bound minus the rest of the row. Mirrors snapLinearTarget.
    private fun target(c: BigInt, remaining: BigInt, want: Boolean): BigInt? {
        val positive = c > BIG_ZERO
        return when (op) {
            LinearOp.EQ -> if (remaining.remainderOf(c) == BIG_ZERO) remaining / c else null

            LinearOp.LE -> when {
                want -> if (positive) floorDiv(remaining, c) else ceilDiv(remaining, c)
                positive -> floorDiv(remaining, c) + BIG_ONE
                else -> ceilDiv(remaining, c) - BIG_ONE
            }

            LinearOp.GE -> when {
                want -> if (positive) ceilDiv(remaining, c) else floorDiv(remaining, c)
                positive -> ceilDiv(remaining, c) - BIG_ONE
                else -> floorDiv(remaining, c) + BIG_ONE
            }

            LinearOp.NE -> null
        }
    }

    private companion object {
        fun saturated(value: BigInt): Long = when {
            value.magnitudeBitLength() < Long.SIZE_BITS -> value.toLong()
            value.signum() > 0 -> Long.MAX_VALUE
            else -> Long.MIN_VALUE
        }

        fun saturatedMagnitude(value: BigInt): Long =
            if (value.magnitudeBitLength() < Long.SIZE_BITS) magnitude(value.toLong()) else Long.MAX_VALUE

        fun clampExact(d: IntDomain, target: BigInt): Long = d.clamp(saturated(target))

        fun saturatedLong(value: Double): Long = when {
            value >= Long.MAX_VALUE.toDouble() -> Long.MAX_VALUE
            value <= Long.MIN_VALUE.toDouble() -> Long.MIN_VALUE
            else -> value.toLong()
        }

        fun magnitude(value: Long): Long = if (value == Long.MIN_VALUE) Long.MAX_VALUE else abs(value)
    }
}

// True when `|bound| + Σ |coeff|·max(|min|, |max|)` reaches 2^61. Below that every partial sum and move delta
// fits a `Long`. The `Double` estimate's rounding is far inside the factor of two below the `Long` range.
internal fun needsExactSum(constants: IntegralConstants, vars: IntArray, domains: Array<IntDomain>): Boolean {
    if (constants !is IntegerConstants) return true
    var total = abs(constants.bound.toDouble())
    if (total >= EXACT_SUM_LIMIT) return true
    for (i in vars.indices) {
        val d = domains[vars[i]]
        val reach = maxOf(abs(d.min.toDouble()), abs(d.max.toDouble()))
        total += abs(constants.coeff(i).toDouble()) * reach
        if (total >= EXACT_SUM_LIMIT) return true
    }
    return false
}

private const val EXACT_SUM_LIMIT: Double = (1L shl 61).toDouble()
