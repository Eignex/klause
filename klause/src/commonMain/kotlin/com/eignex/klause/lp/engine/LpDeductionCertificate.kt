package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction

internal interface LpDeductionCertificate {
    fun belongsTo(model: LpModel, observer: LpCertificationObserver? = null): Boolean
    fun exactMultipliers(): List<BigFraction>
    fun exactMultiplier(row: Int): BigFraction
    fun exactReducedCost(col: Int): BigFraction
    fun exactObjectiveBound(): BigFraction
    fun integralObjectiveRows(): IntArray? = null
    fun usesRationalArithmetic(): Boolean = false
    fun fixingColumns(): IntArray? = null

    fun dualNonzeroRow(row: Int): Boolean = !exactMultiplier(row).isZero

    fun reducedCostSign(col: Int): Int = exactReducedCost(col).signum()

    // Bounds read beyond the reduced cost's minimizing side: bit 0 lower, bit 1 upper.
    fun extraCitedSides(col: Int): Int = 0

    // ⌈objective + extraConstant⌉, or null when it does not fit a Long (the caller keeps the node).
    fun objectiveBoundCeil(extraConstant: Long): Long? =
        (exactObjectiveBound() + BigFraction.ofLong(extraConstant)).ceilLongOrNull()

    // improvingMax ≥ objective + sourceConstant.
    fun improvingGapNonNegative(improvingMax: Long, sourceConstant: Long): Boolean =
        exactGap(BigFraction.ofLong(improvingMax), sourceConstant) >= BigFraction.ZERO

    fun fixSteps(col: Int, improvingMax: Long, sourceConstant: Long): Long? =
        fixStepsAtCutoff(col, BigFraction.ofLong(improvingMax), sourceConstant)

    fun rationalFixingWork(col: Int, cutoff: BigFraction): Long {
        val bits = maxOf(Long.SIZE_BITS, exactBits(listOf(cutoff, exactObjectiveBound(), exactReducedCost(col))))
        val words = (bits.toLong() + Long.SIZE_BITS - 1L) / Long.SIZE_BITS
        return 12L * words * words
    }

    fun permitsMovement(col: Int, steps: Long, cutoff: Long, sourceConstant: Long): Boolean =
        permitsMovementWithin(col, steps, exactGap(BigFraction.ofLong(cutoff), sourceConstant))

    fun permitsMovementWithin(col: Int, steps: Long, gap: BigFraction): Boolean {
        val reduced = exactReducedCost(col)
        val cost = if (reduced.signum() < 0) reduced.negated() else reduced
        return cost * BigFraction.ofLong(steps) <= gap
    }

    fun fixStepsForGap(col: Int, gap: BigFraction): Long? {
        val reduced = exactReducedCost(col)
        if (reduced.isZero) return null
        val cost = if (reduced.signum() < 0) reduced.negated() else reduced
        return (gap * cost.reciprocal()).floorLongOrNull()
    }

    fun fixStepsAtCutoff(col: Int, cutoff: BigFraction, sourceConstant: Long): Long? =
        fixStepsForGap(col, exactGap(cutoff, sourceConstant))

    private fun exactGap(cutoff: BigFraction, sourceConstant: Long): BigFraction =
        cutoff - BigFraction.ofLong(sourceConstant) - exactObjectiveBound()
}
