package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.nextDown

// Exact Lagrangian bound from candidate duals, projected down to a finite Double. Inputs are read from the
// authoritative Long or binary view: Long models use bounded integer multipliers, Double models binary duals in the
// rational reader. Reconstruction and floating summation cannot authorize it. A negative reduced cost needs a finite
// upper side, and a missing lower side needs a nonpositive reduced cost.
internal fun safeObjectiveLowerBound(
    model: LpModel,
    y: DoubleArray,
    observer: LpCertificationObserver? = null,
): Double? {
    val scans = LpScanCount(model)
    return safeObjectiveLowerBoundUnchecked(model, y, scans).also {
        observer?.observe(LpCertifier.SAFE_OBJECTIVE, it != null, scans.cost())
    }
}

private fun safeObjectiveLowerBoundUnchecked(model: LpModel, y: DoubleArray, scans: LpScanCount): Double? {
    if (y.size != model.m || y.any { !it.isFinite() }) return null
    if (model.exactState != null || !model.hasContinuous) {
        scans.scan()
        val certificate = integerCertify(model, y)
        val numerator = certificate?.objectiveNumerator()
        if (numerator != null && numerator.fitsLong()) {
            return lowerBoundAsDouble(numerator.toLong()) / (1L shl certificate.objectiveScaleBits).toDouble()
        }
    }
    val exact = if (!model.hasContinuous) {
        scans.scan()
        certifyLpBound(model, y)?.value ?: run {
            val multipliers = y.map { checkNotNull(BigFraction.ofDouble(it)) }
            scans.scan(exactBits(multipliers))
            exactLagrangian(model, multipliers)
        }
    } else {
        val multipliers = y.map { checkNotNull(BigFraction.ofDouble(it)) }
        scans.scan(exactBits(multipliers))
        exactLagrangian(model, multipliers)
    } ?: return null
    return exact.lowerBoundDouble()
}

internal fun BigFraction.lowerBoundDouble(): Double? {
    var candidate = toDouble()
    if (!candidate.isFinite()) return null
    // The quotient conversion itself may round twice. The comparison, not a rounding estimate, accepts it.
    repeat(4) {
        if (checkNotNull(BigFraction.ofDouble(candidate)) <= this) return candidate
        candidate = candidate.nextDown()
        if (!candidate.isFinite()) return null
    }
    return null
}

// Integer bound on a single-column objective's max (when `maximize`) or min from a solved `result`; null when no
// finite bound is certified. The objective must be that single column with cost ±1 and no constant.
internal fun LpModel.safeVariableBound(
    result: FloatLpResult,
    maximize: Boolean,
    observer: LpCertificationObserver? = null,
): Long? {
    if (!hasIntegralObjective()) return null
    val objMin = safeObjectiveLowerBound(this, result.duals, observer) ?: return null
    return orientedVariableBound(objMin, maximize)
}

internal fun LpModel.numericalVariableBound(
    result: FloatLpResult,
    maximize: Boolean,
    observer: LpCertificationObserver?,
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    rowAbsoluteTolerance: Double = 0.0,
): Long? {
    if (!result.optimal || result.exactState !== exactState) return null
    val cert = FloatDeductionCertificate.of(
        this, result.duals, observer, requireOpenSideSupport = true, feasibilityTolerance = feasibilityTolerance,
    ) ?: return null
    var slackMargin = 0.0
    if (rowAbsoluteTolerance > 0.0) {
        val rowMax = DoubleArray(m)
        for (j in 0 until n) {
            forEachInColumnD(j) { row, value ->
                val mag = abs(value)
                if (mag > rowMax[row]) rowMax[row] = mag
            }
        }
        for (i in 0 until m) {
            val weight = abs(cert.multiplier(i))
            if (weight == 0.0) continue
            slackMargin += weight * rowAbsoluteTolerance * maxOf(1.0, 2.0 * rowMax[i])
        }
    }
    return orientedVariableBound(cert.lowerBound - slackMargin, maximize)
}

private fun orientedVariableBound(objMin: Double, maximize: Boolean): Long? {
    val ceilMin = ceil(objMin)
    if (!ceilMin.isFinite() || ceilMin < Long.MIN_VALUE.toDouble() || ceilMin >= Long.MAX_VALUE.toDouble()) {
        return null
    }
    return orientedVariableBound(ceilMin.toLong(), maximize)
}

// The source objective must have an integer lattice. Null on unsupported scaling, overflow or missing finite support.
internal fun LpModel.exactVariableBound(
    result: FloatLpResult,
    maximize: Boolean,
    observer: LpCertificationObserver? = null,
): Long? {
    val ceilMin = exactObjectiveLowerBoundCeil(result.duals, observer) ?: return null
    return orientedVariableBound(ceilMin, maximize)
}

// Orients ⌈L⌉ on the minimized objective (`ceilMin`) to the requested sense.
private fun orientedVariableBound(ceilMin: Long, maximize: Boolean): Long? = if (maximize) {
    if (ceilMin == Long.MIN_VALUE) null else -ceilMin
} else {
    ceilMin
}

// ⌈L⌉ from approximate duals `y`, evaluated exactly by `integerDualLowerBoundCeil`, or with continuous columns by
// `rationalizedDualLowerBoundCeil`. Declines without a verified integer source objective lattice, since a ceiling
// may exceed a continuous optimum. Null on 128-bit overflow or a model that does not rationalize.
internal fun LpModel.exactObjectiveLowerBoundCeil(y: DoubleArray, observer: LpCertificationObserver? = null): Long? =
    if (!hasIntegralObjective()) {
        null
    } else if (exactState != null) {
        integerDualLowerBoundCeil(this, y, observer = observer)
            ?: certifyLpBound(this, y, observer)?.value?.ceilLongOrNull()
    } else if (hasContinuous) {
        rationalizedDualLowerBoundCeil(this, y, observer = observer)
    } else {
        integerDualLowerBoundCeil(this, y, observer = observer)
    }

// Past 2⁵³ widening rounds to nearest; a lower bound that grew in the conversion would be unsound.
internal fun lowerBoundAsDouble(v: Long): Double {
    val d = v.toDouble()
    return if (d == Long.MAX_VALUE.toDouble() || d.toLong() > v) d.nextDown() else d
}
