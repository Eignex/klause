package com.eignex.klause.util.numeric

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.AlgebraicArithmeticFactory
import com.eignex.klause.util.AlgebraicArithmeticSession
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.TWO_POW_63
import com.eignex.klause.util.real.RationalInterval
import com.eignex.klause.util.work.ArithmeticInterrupted
import com.eignex.klause.util.work.ArithmeticResourceLimit
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp

// How an isolating interval stands against binary64 round-to-nearest, ties to even.
@InternalKlauseApi
sealed interface BinaryRounding {
    // Every point the interval can hold rounds to `value`, so the root inside does too.
    @InternalKlauseApi
    class Determined(val value: Double) : BinaryRounding

    // A rounding bound, or zero, lies strictly inside the interval at `at`; `approximate` rounds the midpoint.
    @InternalKlauseApi
    class Split(val at: BigFraction, val approximate: Double) : BinaryRounding
}

// The rounding of a point interval's value, or of the root strictly inside a nonpoint one. A nonpoint interval is
// determined once it lies within the rounding cell of its midpoint's value; until then the split is that cell's bound
// inside it. Zero is split on first, since the root's sign picks between the two zeros.
internal fun roundToBinary64(interval: RationalInterval): BinaryRounding {
    val (lower, upper) = interval
    if (interval.isPoint) return BinaryRounding.Determined(nearestBinary64(lower))
    val midpoint = (lower + upper) * HALF
    val rounded = round(midpoint, midpoint.toDouble())
    val candidate = rounded.value
    if (candidate == 0.0 && lower.signum() < 0 && upper.signum() > 0) {
        return BinaryRounding.Split(BigFraction.ZERO, candidate)
    }
    val below = rounded.cell.lower
    val above = rounded.cell.upper
    val split = below?.takeIf { lower < it && it < upper } ?: above?.takeIf { lower < it && it < upper }
    if (split != null) return BinaryRounding.Split(split, candidate)
    if ((below == null || below <= lower) && (above == null || upper <= above)) {
        return BinaryRounding.Determined(if (candidate == 0.0 && upper.signum() <= 0) -0.0 else candidate)
    }
    return BinaryRounding.Split(midpoint, candidate)
}

// `value` correctly rounded to binary64: the double whose exact rounding cell holds `value`, with a tie going to the
// even significand and past the largest finite value to infinity. `seed` only starts the search, so a platform
// conversion that is off by a few units in the last place costs a few steps and not correctness.
@InternalKlauseApi
fun nearestBinary64(value: BigFraction, seed: Double = value.toDouble()): Double = round(value, seed).value

// The double nearest this value with the closest doubles around it, a side past the finite range being infinite.
// `toDouble` rounds to nearest, so stepping once from it encloses the value.
@InternalKlauseApi
inline fun <R> BigFraction.enclosedBy(use: (nearest: Double, below: Double, above: Double) -> R): R {
    val nearest = toDouble()
    val side = BigFraction.ofDouble(nearest)?.compareTo(this) ?: if (nearest > 0.0) 1 else -1
    return use(nearest, if (side > 0) nearest.nextDown() else nearest, if (side < 0) nearest.nextUp() else nearest)
}

// Largest double at or below this integer; past 2⁵³ widening rounds to nearest and can round up.
@InternalKlauseApi
fun Long.floorDouble(): Double {
    val nearest = toDouble()
    return if (nearest >= TWO_POW_63 || nearest.toLong() > this) nearest.nextDown() else nearest
}

// Largest double at or below this value, so a rounded bound stays proved: finite above the largest one.
@InternalKlauseApi
fun BigFraction.floorDouble(): Double = enclosedBy { _, below, _ -> below }

// Smallest double at or above this value: infinite past the largest finite double, finite below the smallest one.
@InternalKlauseApi
fun BigFraction.ceilingDouble(): Double = enclosedBy { _, _, above -> above }

@InternalKlauseApi
fun BigFraction.toOutwardLowerDouble(): Double =
    enclosedBy { nearest, below, _ -> if (nearest.isFinite()) below else Double.NEGATIVE_INFINITY }

@InternalKlauseApi
fun BigFraction.lowerBoundDouble(): Double? = toOutwardLowerDouble().takeIf { it.isFinite() }

@InternalKlauseApi
fun BigFraction.toOutwardUpperDouble(): Double =
    enclosedBy { nearest, _, above -> if (nearest.isFinite()) above else Double.POSITIVE_INFINITY }

@InternalKlauseApi
fun BigFraction.toInwardLowerDouble(): Double =
    enclosedBy { nearest, _, above -> if (nearest.isFinite()) above else nearest }

@InternalKlauseApi
fun BigFraction.toInwardUpperDouble(): Double =
    enclosedBy { nearest, below, _ -> if (nearest.isFinite()) below else nearest }

private class Rounded(val value: Double, val cell: RoundingCell)

private fun round(value: BigFraction, seed: Double): Rounded {
    var candidate = if (seed.isNaN()) 0.0 else seed
    while (true) {
        val cell = roundingCell(candidate)
        val below = cell.lower
        val above = cell.upper
        val tie = when {
            below != null && value < below -> {
                candidate = candidate.nextDown()
                continue
            }
            above != null && value > above -> {
                candidate = candidate.nextUp()
                continue
            }
            value == below -> tieToEven(candidate, candidate.nextDown())
            value == above -> tieToEven(candidate, candidate.nextUp())
            else -> candidate
        }
        return Rounded(signed(tie, value), if (tie == candidate) cell else roundingCell(tie))
    }
}

private fun signed(rounded: Double, value: BigFraction): Double =
    if (rounded == 0.0) (if (value.signum() < 0) -0.0 else 0.0) else rounded

private fun tieToEven(first: Double, second: Double): Double = when {
    first.isInfinite() -> first
    second.isInfinite() -> second
    (first.toRawBits() and 1L) == 0L -> first
    else -> second
}

internal class RoundingCell(val lower: BigFraction?, val upper: BigFraction?)

private val HALF = BigFraction.ofLong(2).reciprocal()

// The reals that round to `value` lie between these bounds, a bound itself going to whichever side is even. An
// infinity's cell is unbounded on its far side, and its near bound is where finite values overflow.
internal fun roundingCell(value: Double): RoundingCell {
    fun exact(value: Double) = requireNotNull(BigFraction.ofDouble(value))
    if (value.isInfinite()) {
        val largest = exact(Double.MAX_VALUE)
        val overflow = largest + (largest - exact(Double.MAX_VALUE.nextDown())) * HALF
        return if (value > 0) RoundingCell(overflow, null) else RoundingCell(null, overflow.negated())
    }
    val point = exact(value)
    val below = value.nextDown()
    val above = value.nextUp()
    val lowerGap = if (below.isFinite()) point - exact(below) else exact(above) - point
    val upperGap = if (above.isFinite()) exact(above) - point else point - exact(below)
    return RoundingCell(point - lowerGap * HALF, point + upperGap * HALF)
}

// How the isolating interval stands against binary64 rounding; see `roundToBinary64`.
@InternalKlauseApi
fun AlgebraicReal.binaryRounding(): BinaryRounding = roundToBinary64(interval)

// The binary64 value nearest this root, or null while the isolating interval spans more than one rounding cell.
@InternalKlauseApi
val AlgebraicReal.nearestDouble: Double? get() = (binaryRounding() as? BinaryRounding.Determined)?.value

// A cheap guide for search: the rational's conversion, or the mean of the converted interval endpoints.
@InternalKlauseApi
val AlgebraicReal.guideDouble: Double
    get() = rational?.toDouble() ?: (interval.lower.toDouble() / 2 + interval.upper.toDouble() / 2)

// `nearestDouble` when the interval settles it, otherwise the rounding of the interval's midpoint.
@InternalKlauseApi
val AlgebraicReal.approximateDouble: Double get() = when (val rounding = binaryRounding()) {
    is BinaryRounding.Determined -> rounding.value
    is BinaryRounding.Split -> rounding.approximate
}

// Narrow this root under `control` through its backing algebraic session until `nearestDouble` settles.
@InternalKlauseApi
fun AlgebraicReal.narrowToNearestDouble(control: ExecutionControl): AlgebraicReal =
    if (nearestDouble != null) this else narrowToNearestDoubles(listOf(this), control).single()

// `values` with each root narrowed under `control` until `AlgebraicReal.nearestDouble` is settled. Each split
// removes a rounding bound from the isolating interval and lands within one unit in the last place of its midpoint,
// so a wide interval halves per split and every root settles after finitely many splits, one on a bound included. A
// split that makes no progress ends that root's narrowing. A stop or a representation limit keeps every interval
// narrowed so far. Returns `values` itself when every root is already settled.
@InternalKlauseApi
fun narrowToNearestDoubles(
    values: List<AlgebraicReal>,
    control: ExecutionControl,
): List<AlgebraicReal> {
    if (values.all { it.nearestDouble != null }) return values
    val narrowed = values.toMutableList()
    var session: AlgebraicArithmeticSession? = null
    var factory: AlgebraicArithmeticFactory? = null
    try {
        for (id in narrowed.indices) {
            var current = narrowed[id]
            if (current.nearestDouble != null) continue
            val required = current.arithmeticFactory ?: continue
            val active = if (session != null && factory === required) session else {
                factory = required
                required.open(control).also { session = it }
            }
            while (true) {
                val split = (current.binaryRounding() as? BinaryRounding.Split)?.at ?: break
                val next = active.splitAt(current, split)
                if (next.interval == current.interval) break
                current = next
                narrowed[id] = next
            }
        }
    } catch (_: ArithmeticInterrupted) {
        // Every coordinate keeps the narrowest interval it reached.
    } catch (_: ArithmeticResourceLimit) {
        // As for a stop: the exact roots are unchanged.
    }
    return narrowed
}
