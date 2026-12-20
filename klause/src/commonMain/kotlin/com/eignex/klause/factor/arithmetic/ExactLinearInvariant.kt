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
import com.eignex.util.numbers.Int128
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.ceilDiv
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.floorDiv
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.remainderOf
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLong
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.round
import kotlin.math.sign

// For rows whose running sum may leave 64 bits. The domain-wide worst case is rarely visited, so a row with
// `Long` constants keeps its sum in the narrowest exact form that holds it (`Long`, Int128, then BigInt) and
// returns to a narrower form when the sum does. A row with over-64-bit constants always sums in BigInt.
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

    // Null when a constant exceeds `Long` or Boolean terms are present, which forces the BigInt form.
    private val longCoeffs: LongArray? = if (boolLits.isNotEmpty()) null else
        (constants as? IntegerConstants)?.let { c -> LongArray(vars.size) { c.coeff(it) } }
    private val longBound: Long = (constants as? IntegerConstants)?.bound ?: 0L
    private val lowerWord = if (longCoeffs == null) null else interval?.lower?.toLong()
    private val upperWord = if (longCoeffs == null) null else interval?.upper?.toLong()

    // Read only.
    private val wideBound: Int128 = Int128().apply { addLong(longBound) }
    private val index = IntIntMap.build(vars, IntArray(vars.size) { it }, absent = -1)

    // Carries scratch space so scoring a move allocates nothing.
    private class Sum {
        var form: Int = LONG
        var long: Long = 0L
        val wide = Int128()
        var big: BigInt = BIG_ZERO

        val candidate = Int128()
        val term = Int128()
    }

    private fun sumOf(state: LocalSearchState, factorId: Int): Sum = state.refPayload[factorId] as Sum

    fun exactActivity(state: LocalSearchState, factorId: Int): BigInt = exact(sumOf(state, factorId))

    private fun coeffOf(intVar: Int): BigInt {
        val i = index[intVar]
        return if (i < 0) BIG_ZERO else coeffs[i]
    }

    private fun longCoeffOf(intVar: Int): Long {
        val i = index[intVar]
        return if (i < 0) 0L else checkNotNull(longCoeffs)[i]
    }

    private fun exact(sum: Sum): BigInt = when (sum.form) {
        LONG -> bigIntOf(sum.long)
        WIDE -> toBigInt(sum.wide)
        else -> sum.big
    }

    private fun store(sum: Sum, value: BigInt) {
        if (longCoeffs != null && value.magnitudeBitLength() < Long.SIZE_BITS) {
            sum.form = LONG
            sum.long = value.toLong()
        } else {
            sum.form = BIG
            sum.big = value
        }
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

    private fun degree(sum: BigInt, aux: Boolean, softCap: Int): Int {
        if (reification == Linear.Reification.IMPLIED && !aux) return 0
        interval?.let { bounds ->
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
        val residual = sum - bound
        return degreeOf(residual.signum(), saturatedMagnitude(residual), aux, softCap)
    }

    // Consumes `value` as scratch: it is turned into the residual.
    private fun degreeOfWide(value: Int128, aux: Boolean, softCap: Int): Int {
        val sign = wideResidualSign(value)
        val magnitude = if (value.fitsLong()) magnitude(value.lo) else Long.MAX_VALUE
        return degreeOf(sign, magnitude, aux, softCap)
    }

    private fun currentDegree(sum: Sum, aux: Boolean, softCap: Int): Int {
        if (reification == Linear.Reification.IMPLIED && !aux) return 0
        if (interval != null) {
            return if (sum.form == LONG && reification == Linear.Reification.NONE) {
                intervalDegree(sum.long, softCap)
            } else {
                degree(exact(sum), aux, softCap)
            }
        }
        when (sum.form) {
            LONG -> {
                val residual = sum.long - longBound
                if (!subOverflows(sum.long, longBound, residual)) {
                    return degreeOf(residual.sign, magnitude(residual), aux, softCap)
                }
                sum.candidate.clear()
                sum.candidate.addLong(sum.long)
                return degreeOfWide(sum.candidate, aux, softCap)
            }

            WIDE -> {
                sum.candidate.clear()
                sum.candidate.add(sum.wide)
                return degreeOfWide(sum.candidate, aux, softCap)
            }

            else -> return degree(sum.big, aux, softCap)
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

    // Leave in `Sum.candidate` the sum after `intVar` moves from `old` to `new`; false when that leaves 128 bits.
    private fun stepWide(sum: Sum, intVar: Int, old: Long, new: Long): Boolean {
        val c = longCoeffOf(intVar)
        val candidate = sum.candidate
        candidate.clear()
        if (sum.form == LONG) candidate.addLong(sum.long) else candidate.add(sum.wide)
        candidate.addProduct(c, new)
        sum.term.clear()
        sum.term.addProduct(c, old)
        candidate.subtract(sum.term)
        return !candidate.overflow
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
        var value = BIG_ZERO
        for (k in boolLits.indices) {
            val lit = boolLits[k]
            if (Lit.evaluate(lit, state.assignment.boolValue(Lit.variable(lit)))) value += boolCoeffs[k]
        }
        for (i in vars.indices) value += coeffs[i] * bigIntOf(state.assignment.intValue(vars[i]))
        store(Sum().also { state.refPayload[factorId] = it }, value)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        currentDegree(sumOf(state, factorId), aux(state), state.violationSoftCap) > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        currentDegree(sumOf(state, factorId), aux(state), state.violationSoftCap)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val aux = aux(state)
        if (reification == Linear.Reification.IMPLIED && !aux) return 0
        val sum = sumOf(state, factorId)
        val old = state.assignment.intValue(intVar)
        val softCap = state.violationSoftCap
        val c = if (longCoeffs != null) longCoeffOf(intVar) else 0L
        val degree = when {
            sum.form == LONG && longStep(sum.long, c, old, newValue) -> {
                val next = sum.long + c * (newValue - old)
                if (interval != null) return intervalDegree(next, softCap) - state.factorDegree[factorId]
                val residual = next - longBound
                if (subOverflows(next, longBound, residual)) {
                    sum.candidate.clear()
                    sum.candidate.addLong(next)
                    degreeOfWide(sum.candidate, aux, softCap)
                } else {
                    degreeOf(residual.sign, magnitude(residual), aux, softCap)
                }
            }

            sum.form != BIG && stepWide(sum, intVar, old, newValue) ->
                if (interval == null) degreeOfWide(sum.candidate, aux, softCap)
                else degree(toBigInt(sum.candidate), aux, softCap)

            else -> {
                val step = bigIntOf(newValue) - bigIntOf(old)
                degree(exact(sum) + coeffOf(intVar) * step, aux, softCap)
            }
        }
        return degree - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val sum = sumOf(state, factorId)
        val new = state.assignment.intValue(intVar)
        val aux = aux(state)
        val softCap = state.violationSoftCap
        val before = currentDegree(sum, aux, softCap)
        val c = if (longCoeffs != null) longCoeffOf(intVar) else 0L
        when {
            sum.form == LONG && longStep(sum.long, c, oldValue, new) -> sum.long += c * (new - oldValue)

            sum.form != BIG && stepWide(sum, intVar, oldValue, new) -> {
                if (sum.candidate.fitsLong()) {
                    sum.form = LONG
                    sum.long = sum.candidate.toLong()
                } else {
                    sum.form = WIDE
                    sum.wide.clear()
                    sum.wide.add(sum.candidate)
                }
            }

            else -> {
                val step = bigIntOf(new) - bigIntOf(oldValue)
                store(sum, exact(sum) + coeffOf(intVar) * step)
            }
        }
        return currentDegree(sum, aux, softCap) - before
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val delta = boolDelta(state, boolVar, alreadyFlipped = false)
        if (boolVar != activatorVar && delta == BIG_ZERO) return 0
        val sum = sumOf(state, factorId)
        val nextAux = if (boolVar == activatorVar) !aux(state) else aux(state)
        val nextDegree = if (delta == BIG_ZERO) {
            currentDegree(sum, nextAux, state.violationSoftCap)
        } else {
            degree(exact(sum) + delta, nextAux, state.violationSoftCap)
        }
        return nextDegree - state.factorDegree[factorId]
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val delta = boolDelta(state, boolVar, alreadyFlipped = true)
        if (boolVar != activatorVar && delta == BIG_ZERO) return 0
        val sum = sumOf(state, factorId)
        val auxNow = aux(state)
        val auxBefore = if (boolVar == activatorVar) !auxNow else auxNow
        val before = currentDegree(sum, auxBefore, state.violationSoftCap)
        if (delta != BIG_ZERO) store(sum, exact(sum) + delta)
        return currentDegree(sum, auxNow, state.violationSoftCap) - before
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
            val sampledBools = m > REPAIR_SAMPLE_CAP
            repeat(if (sampledBools) REPAIR_SAMPLE_CAP else m) { k ->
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
        val exactSum = if (longCoeffs == null) exact(sum) else null
        val n = vars.size
        val sampled = n > REPAIR_SAMPLE_CAP
        repeat(if (sampled) REPAIR_SAMPLE_CAP else n) { k ->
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
            val activity = exact(sum)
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
        val clamped = if (longCoeffs == null || sum.form == BIG) {
            val remaining = bound - (exact(sum) - c * bigIntOf(cur))
            val target = target(c, remaining, want) ?: return
            clampExact(d, target)
        } else {
            val target = proposedTarget(sum, checkNotNull(longCoeffs)[i], cur, want) ?: return
            d.clamp(target)
        }
        if (clamped != cur) sink.addChannelingIntSet(state, intVar, clamped)
    }

    private fun proposeIntervalRepairs(state: LocalSearchState, sum: Sum, aux: Boolean, sink: MoveSink) {
        val bounds = checkNotNull(interval)
        val activity = exact(sum)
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
            val sampledBools = m > REPAIR_SAMPLE_CAP
            repeat(if (sampledBools) REPAIR_SAMPLE_CAP else m) { k ->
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
        val sampled = vars.size > REPAIR_SAMPLE_CAP
        repeat(if (sampled) REPAIR_SAMPLE_CAP else vars.size) { position ->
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

    private fun residualSign(sum: Sum): Int = when (sum.form) {
        LONG -> {
            val residual = sum.long - longBound
            if (!subOverflows(sum.long, longBound, residual)) {
                residual.sign
            } else {
                // Overflow means the operands' signs differ, so the residual has the sign of the sum.
                sum.long.sign
            }
        }

        WIDE -> {
            sum.candidate.clear()
            sum.candidate.add(sum.wide)
            wideResidualSign(sum.candidate)
        }

        else -> (sum.big - bound).signum()
    }

    // Turns the in-range sum in `value` into its residual and returns the residual's sign. The bound fits `Long`, so a
    // subtraction that leaves 128 bits had operands of opposite signs: the residual keeps the sum's sign, the opposite
    // of the wrapped result's.
    private fun wideResidualSign(value: Int128): Int {
        value.subtract(wideBound)
        return when {
            value.overflow -> if (value.hi < 0L) 1 else -1
            value.hi < 0L -> -1
            value.hi == 0L && value.lo == 0L -> 0
            else -> 1
        }
    }

    // Exact if `bound − (sum − c·cur)` fits `Long`, otherwise estimated in `Double`.
    private fun proposedTarget(sum: Sum, c: Long, cur: Long, want: Boolean): Long? {
        if (sum.form == LONG) {
            val term = c * cur
            val rest = sum.long - term
            val remaining = longBound - rest
            val fits = !mulOverflows(c, cur, term) && !subOverflows(sum.long, term, rest) &&
                !subOverflows(longBound, rest, remaining) && !(remaining == Long.MIN_VALUE && c == -1L)
            if (fits) return longTarget(c, remaining, want)
        }
        val remaining = longBound.toDouble() - (approximate(sum) - c.toDouble() * cur.toDouble())
        return doubleTarget(c, remaining / c.toDouble(), want)
    }

    private fun approximate(sum: Sum): Double = when (sum.form) {
        LONG -> sum.long.toDouble()
        WIDE -> sum.wide.hi.toDouble() * TWO_TO_64_DOUBLE + sum.wide.lo.toULong().toDouble()
        else -> sum.big.toDouble()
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
        const val REPAIR_SAMPLE_CAP: Int = 256

        fun saturated(value: BigInt): Long = when {
            value.magnitudeBitLength() < Long.SIZE_BITS -> value.toLong()
            value.signum() > 0 -> Long.MAX_VALUE
            else -> Long.MIN_VALUE
        }

        fun saturatedMagnitude(value: BigInt): Long =
            if (value.magnitudeBitLength() < Long.SIZE_BITS) magnitude(value.toLong()) else Long.MAX_VALUE

        fun clampExact(d: IntDomain, target: BigInt): Long = d.clamp(saturated(target))

        const val LONG: Int = 0
        const val WIDE: Int = 1
        const val BIG: Int = 2

        val TWO_TO_64: BigInt = BIG_ONE shl 64
        const val TWO_TO_64_DOUBLE: Double = 18446744073709551616.0

        fun saturatedLong(value: Double): Long = when {
            value >= Long.MAX_VALUE.toDouble() -> Long.MAX_VALUE
            value <= Long.MIN_VALUE.toDouble() -> Long.MIN_VALUE
            else -> value.toLong()
        }

        fun longStep(sum: Long, c: Long, old: Long, new: Long): Boolean {
            val step = new - old
            if (subOverflows(new, old, step)) return false
            val term = c * step
            if (mulOverflows(c, step, term)) return false
            return !addOverflows(sum, term, sum + term)
        }

        fun toBigInt(value: Int128): BigInt = bigIntOf(value.hi) * TWO_TO_64 + bigIntOf(value.lo.toULong())

        fun addOverflows(a: Long, b: Long, sum: Long): Boolean = (a xor sum) and (b xor sum) < 0L

        fun subOverflows(a: Long, b: Long, difference: Long): Boolean = (a xor b) and (a xor difference) < 0L

        // Two factors under 2^31 in magnitude cannot overflow, which spares the division on the common step.
        fun mulOverflows(a: Long, b: Long, product: Long): Boolean {
            if (((a + HALF_RANGE) or (b + HALF_RANGE)) ushr 32 == 0L) return false
            return a != 0L && (product / a != b || (a == -1L && b == Long.MIN_VALUE))
        }

        const val HALF_RANGE: Long = 1L shl 31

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
