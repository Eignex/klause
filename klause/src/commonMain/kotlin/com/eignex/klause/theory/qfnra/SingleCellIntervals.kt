package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.util.AlgebraicReal
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

internal class ActiveAtom(
    val atomId: Int,
    val polynomial: Polynomial,
    val relation: PolynomialRelation,
    val level: Int,
    val secondLevel: Int,
    val isEquation: Boolean,
) {
    fun holds(sign: Int): Boolean = PolynomialAtom(polynomial, relation).holds(sign)
}

internal data class RootExpr(val polynomial: Polynomial, val rootIndex: Int)

internal sealed interface LevelCell {
    data class Section(val root: RootExpr) : LevelCell
    data class Sector(val lower: RootExpr?, val upper: RootExpr?) : LevelCell
}

internal class LearnedCell(
    val topCell: LevelCell,
    val guardLevels: IntArray,
    val guardCells: Array<LevelCell>,
    val coreAtoms: IntArray,
)

internal class Endpoint(val value: AlgebraicReal, val closed: Boolean, val polynomial: Polynomial)

internal class InfeasibleInterval(
    from: Endpoint?,
    to: Endpoint?,
    val sourceAtom: ActiveAtom?,
    val sourceCell: LearnedCell?,
) {
    val lower: AlgebraicReal? = from?.value
    val lowerClosed: Boolean = from != null && from.closed
    val lowerPoly: Polynomial? = from?.polynomial
    val upper: AlgebraicReal? = to?.value
    val upperClosed: Boolean = to != null && to.closed
    val upperPoly: Polynomial? = to?.polynomial
    val isFullLine: Boolean get() = lower == null && upper == null
}

internal class SingleCellIntervals(
    private val arithmetic: PolynomialArithmetic,
    private val algebraic: AlgebraicArithmetic,
    private val activeOrder: IntArray,
    private val trialZero: AlgebraicReal,
) {
    fun isSimplerAtom(candidate: ActiveAtom, current: ActiveAtom): Boolean =
        simplerPoly(candidate.polynomial, current.polynomial, activeOrder[candidate.level])

    fun simplerPoly(candidate: Polynomial, current: Polynomial, variable: Int): Boolean {
        val d1 = candidate.degree(variable)
        val d2 = current.degree(variable)
        if (d1 != d2) return d1 < d2
        return candidate.termCount < current.termCount
    }

    fun addAtomInfeasibleIntervals(
        atom: ActiveAtom,
        reductum: Polynomial,
        roots: List<AlgebraicReal>,
        sectorSigns: IntArray,
        out: MutableList<InfeasibleInterval>,
    ) {
        val rootFails = !atom.holds(0)
        // Walk alternating sectors (even slots 0, 2, ..., 2*k) and root sections (odd slots 1, 3, ..., 2*k-1).
        val totalSlots = 2 * roots.size + 1
        var slot = 0
        while (slot < totalSlots) {
            arithmetic.step()
            val fails = if (slot and 1 == 0) !atom.holds(sectorSigns[slot / 2]) else rootFails
            if (!fails) {
                slot++
                continue
            }
            val startSlot = slot
            while (slot + 1 < totalSlots) {
                val nextSlot = slot + 1
                val nextFails = if (nextSlot and 1 == 0) !atom.holds(sectorSigns[nextSlot / 2]) else rootFails
                if (!nextFails) break
                slot = nextSlot
            }
            val lower = if (startSlot == 0) null else {
                Endpoint(roots[(startSlot - 1) / 2], startSlot and 1 == 1, reductum)
            }
            val upper = if (slot == totalSlots - 1) null else Endpoint(roots[slot / 2], slot and 1 == 1, reductum)
            out.add(InfeasibleInterval(lower, upper, atom, null))
            slot++
        }
    }

    fun selectSimplestFullLine(intervals: List<InfeasibleInterval>): InfeasibleInterval? {
        var best: InfeasibleInterval? = null
        for (i in intervals.indices) {
            arithmetic.step()
            val iv = intervals[i]
            if (!iv.isFullLine) continue
            if (best == null || isSimplerInterval(iv, best)) best = iv
        }
        return best
    }

    private fun isSimplerInterval(candidate: InfeasibleInterval, current: InfeasibleInterval): Boolean {
        val cRank = when {
            candidate.sourceAtom != null -> 0
            candidate.sourceCell != null -> 1
            else -> 2
        }
        val curRank = when {
            current.sourceAtom != null -> 0
            current.sourceCell != null -> 1
            else -> 2
        }
        if (cRank != curRank) return cRank < curRank
        if (candidate.sourceAtom != null && current.sourceAtom != null) {
            return isSimplerAtom(candidate.sourceAtom, current.sourceAtom)
        }
        if (candidate.sourceCell != null && current.sourceCell != null) {
            return candidate.sourceCell.coreAtoms.size < current.sourceCell.coreAtoms.size
        }
        return false
    }

    private fun compareLowerEndpoints(a: InfeasibleInterval, b: InfeasibleInterval): Int {
        val la = a.lower
        val lb = b.lower
        if (la == null && lb == null) return 0
        if (la == null) return -1
        if (lb == null) return 1
        val cmp = algebraic.compare(la, lb)
        if (cmp != 0) return cmp
        if (a.lowerClosed != b.lowerClosed) return if (a.lowerClosed) -1 else 1
        return 0
    }

    private fun compareUpperEndpoints(a: InfeasibleInterval, b: InfeasibleInterval): Int {
        val ua = a.upper
        val ub = b.upper
        if (ua == null && ub == null) return 0
        if (ua == null) return 1
        if (ub == null) return -1
        val cmp = algebraic.compare(ua, ub)
        if (cmp != 0) return cmp
        if (a.upperClosed != b.upperClosed) return if (a.upperClosed) 1 else -1
        return 0
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun findFeasibleSampleFromIntervals(
        intervals: List<InfeasibleInterval>,
        requireInteger: Boolean = false,
    ): AlgebraicReal? {
        if (intervals.isEmpty()) return trialZero
        val sorted = intervals.sortedWith { a, b ->
            arithmetic.step()
            compareLowerEndpoints(a, b)
        }
        val first = sorted[0]
        if (first.lower != null) {
            return sampleInFeasibleInterval(null, false, first.lower, false, algebraic)
        }
        var frontierVal: AlgebraicReal? = first.upper
        var frontierClosed = first.upperClosed
        if (frontierVal == null) return null
        // Prefer open-sector integers, then closed integer endpoints/points, then fractional open sectors, then
        // isolated non-integer points so real relaxations avoid spurious fractional coordinates in integer B&B.
        var bestIntSector: AlgebraicReal? = null
        var bestIntPoint: AlgebraicReal? = null
        var bestFracSector: AlgebraicReal? = null
        var bestOtherPoint: AlgebraicReal? = null
        for (i in 1 until sorted.size) {
            arithmetic.step()
            val iv = sorted[i]
            val curVal = frontierVal ?: return null
            val ivLow = iv.lower
            if (ivLow != null) {
                val cmp = algebraic.compare(ivLow, curVal)
                if (cmp > 0) {
                    val intSample = sampleIntegerInOpenInterval(curVal, ivLow, algebraic)
                    if (intSample != null) {
                        if (intSample.rational?.isZero == true) return intSample
                        if (bestIntSector == null) bestIntSector = intSample
                    } else if (bestIntSector == null) {
                        if (bestIntPoint == null && !frontierClosed) {
                            bestIntPoint = exactIntegerReal(curVal)
                        }
                        if (bestIntPoint == null && !iv.lowerClosed) {
                            bestIntPoint = exactIntegerReal(ivLow)
                        }
                        if (!requireInteger && bestIntPoint == null && bestFracSector == null) {
                            bestFracSector = algebraic.rational(algebraic.sampleBetween(curVal, ivLow))
                        }
                    }
                } else if (cmp == 0 && !frontierClosed && !iv.lowerClosed && bestIntSector == null) {
                    val intPoint = if (bestIntPoint == null) exactIntegerReal(curVal) else null
                    if (intPoint != null) {
                        bestIntPoint = intPoint
                    } else if (!requireInteger &&
                        (bestOtherPoint == null || (bestOtherPoint.rational == null && curVal.rational != null))
                    ) {
                        bestOtherPoint = curVal
                    }
                }
            }
            if (iv.upper == null) {
                frontierVal = null
                break
            }
            val cmpUp = algebraic.compare(iv.upper, curVal)
            if (cmpUp > 0) {
                frontierVal = iv.upper
                frontierClosed = iv.upperClosed
            } else if (cmpUp == 0 && iv.upperClosed) {
                frontierClosed = true
            }
        }
        if (frontierVal != null) {
            val sample = sampleInFeasibleInterval(frontierVal, false, null, false, algebraic)
            if (sample.rational?.isZero == true) return sample
            if (bestIntSector == null) bestIntSector = sample
        }
        return if (requireInteger) bestIntSector ?: bestIntPoint
        else bestIntSector ?: bestIntPoint ?: bestFracSector ?: bestOtherPoint
    }

    // Bridge every bounded real-feasible gap that contains no integer with the open integer-gap interval (k, k + 1).
    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    fun withIntegerGaps(
        variable: Int,
        intervals: List<InfeasibleInterval>,
    ): List<InfeasibleInterval> {
        if (intervals.isEmpty()) return intervals
        val sorted = intervals.sortedWith { a, b ->
            arithmetic.step()
            compareLowerEndpoints(a, b)
        }
        var frontierVal = sorted[0].upper ?: return intervals
        var frontierClosed = sorted[0].upperClosed
        var augmented: ArrayList<InfeasibleInterval>? = null
        val xPoly = Polynomial.variable(variable)
        for (i in 1 until sorted.size) {
            arithmetic.step()
            val iv = sorted[i]
            val ivLow = iv.lower
            if (ivLow != null) {
                val cmp = algebraic.compare(ivLow, frontierVal)
                if (cmp > 0 || (cmp == 0 && !frontierClosed && !iv.lowerClosed)) {
                    val exactFrontier = algebraic.exactInteger(frontierVal)
                    val floorInt = exactFrontier ?: (algebraic.ceilInteger(frontierVal) - BIG_ONE)
                    val gap = InfeasibleInterval(
                        integerEndpoint(xPoly, floorInt), integerEndpoint(xPoly, floorInt + BIG_ONE), null, null,
                    )
                    (augmented ?: ArrayList<InfeasibleInterval>(intervals.size + 4).also {
                        it.addAll(intervals)
                        augmented = it
                    }).add(gap)
                }
            }
            val ivUp = iv.upper ?: break
            val cmpUp = algebraic.compare(ivUp, frontierVal)
            if (cmpUp > 0) {
                frontierVal = ivUp
                frontierClosed = iv.upperClosed
            } else if (cmpUp == 0 && iv.upperClosed) {
                frontierClosed = true
            }
        }
        return augmented ?: intervals
    }

    private fun integerEndpoint(variable: Polynomial, value: BigInt): Endpoint {
        val rational = BigFraction.ofInteger(value)
        return Endpoint(
            algebraic.rational(rational), false, arithmetic.subtract(variable, Polynomial.constant(rational)),
        )
    }

    private fun exactIntegerReal(value: AlgebraicReal): AlgebraicReal? =
        algebraic.exactInteger(value)?.let { algebraic.rational(BigFraction.ofInteger(it)) }

    @Suppress("CyclomaticComplexMethod")
    fun computeMinimalCover(intervals: List<InfeasibleInterval>): List<InfeasibleInterval> {
        val cover = ArrayList<InfeasibleInterval>()
        var bestFirst: InfeasibleInterval? = null
        for (i in intervals.indices) {
            arithmetic.step()
            val iv = intervals[i]
            if (iv.lower != null) continue
            if (bestFirst == null || isBetterReach(iv, bestFirst)) bestFirst = iv
        }
        var current = checkNotNull(bestFirst)
        cover.add(current)
        while (current.upper != null) {
            arithmetic.step()
            val frontierVal = current.upper
            val frontierClosed = current.upperClosed
            var bestNext: InfeasibleInterval? = null
            for (i in intervals.indices) {
                arithmetic.step()
                val iv = intervals[i]
                val eligible = if (iv.lower == null) {
                    true
                } else {
                    val cmp = algebraic.compare(iv.lower, frontierVal)
                    cmp < 0 || (cmp == 0 && (frontierClosed || iv.lowerClosed))
                }
                if (!eligible) continue
                val extends = if (iv.upper == null) {
                    true
                } else {
                    val cmpUp = algebraic.compare(iv.upper, frontierVal)
                    cmpUp > 0 || (cmpUp == 0 && !frontierClosed && iv.upperClosed)
                }
                if (!extends) continue
                if (bestNext == null || isBetterReach(iv, bestNext)) bestNext = iv
            }
            current = checkNotNull(bestNext)
            cover.add(current)
        }
        return cover
    }

    private fun isBetterReach(candidate: InfeasibleInterval, current: InfeasibleInterval): Boolean {
        val cmp = compareUpperEndpoints(candidate, current)
        if (cmp != 0) return cmp > 0
        return isSimplerInterval(candidate, current)
    }
}

internal fun sampleIntegerInOpenInterval(
    lower: AlgebraicReal,
    upper: AlgebraicReal,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal? {
    if (algebraic.sign(lower) < 0 && algebraic.sign(upper) > 0) {
        return algebraic.rational(BigFraction.ZERO)
    }
    val loInt = strictLowerInteger(lower, algebraic)
    val hiInt = algebraic.ceilInteger(upper) - BIG_ONE
    return closestIntegerInRange(loInt, hiInt, algebraic)
}

@Suppress("ReturnCount")
internal fun sampleInFeasibleInterval(
    lower: AlgebraicReal?,
    lowerClosed: Boolean,
    upper: AlgebraicReal?,
    upperClosed: Boolean,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal {
    if (lower == null && upper == null) return algebraic.rational(BigFraction.ZERO)
    if (lower == null) return sampleUpperBoundedInterval(checkNotNull(upper), upperClosed, algebraic)
    if (upper == null) return sampleLowerBoundedInterval(lower, lowerClosed, algebraic)
    val minInt = if (lowerClosed) algebraic.ceilInteger(lower) else strictLowerInteger(lower, algebraic)
    val maxInt = if (upperClosed) weakUpperInteger(upper, algebraic) else algebraic.ceilInteger(upper) - BIG_ONE
    closestIntegerInRange(minInt, maxInt, algebraic)?.let { return it }
    return algebraic.rational(algebraic.sampleBetween(lower, upper))
}

private fun sampleUpperBoundedInterval(
    upper: AlgebraicReal,
    upperClosed: Boolean,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal {
    val s = algebraic.sign(upper)
    if (s > 0 || (s == 0 && upperClosed)) return algebraic.rational(BigFraction.ZERO)
    val chosen = if (upperClosed) weakUpperInteger(upper, algebraic) else algebraic.ceilInteger(upper) - BIG_ONE
    return algebraic.rational(BigFraction.ofInteger(chosen))
}

private fun sampleLowerBoundedInterval(
    lower: AlgebraicReal,
    lowerClosed: Boolean,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal {
    val s = algebraic.sign(lower)
    if (s < 0 || (s == 0 && lowerClosed)) return algebraic.rational(BigFraction.ZERO)
    val chosen = if (lowerClosed) algebraic.ceilInteger(lower) else strictLowerInteger(lower, algebraic)
    return algebraic.rational(BigFraction.ofInteger(chosen))
}

private fun strictLowerInteger(value: AlgebraicReal, algebraic: AlgebraicArithmetic): BigInt {
    val c = algebraic.ceilInteger(value)
    return if (algebraic.compare(value, algebraic.rational(BigFraction.ofInteger(c))) == 0) c + BIG_ONE else c
}

private fun weakUpperInteger(value: AlgebraicReal, algebraic: AlgebraicArithmetic): BigInt {
    val c = algebraic.ceilInteger(value)
    return if (algebraic.compare(value, algebraic.rational(BigFraction.ofInteger(c))) == 0) c else c - BIG_ONE
}

private fun closestIntegerInRange(
    loInt: BigInt,
    hiInt: BigInt,
    algebraic: AlgebraicArithmetic,
): AlgebraicReal? {
    if (loInt > hiInt) return null
    val chosen = when {
        loInt.signum() <= 0 && hiInt.signum() >= 0 -> BigFraction.ZERO
        loInt.signum() > 0 -> BigFraction.ofInteger(loInt)
        else -> BigFraction.ofInteger(hiInt)
    }
    return algebraic.rational(chosen)
}
