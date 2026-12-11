package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.numbers.subExact
import kotlin.math.abs

internal fun hasZeroLogicalGain(
    point: LpScalingView,
    basis: Basis,
    duals: DoubleArray,
    pivotalRow: IndexedVector,
    downViolation: Double,
    upViolation: Double,
    tolerance: Double,
    cancellation: ExecutionControl,
): Boolean {
    var visited = 0
    pivotalRow.forEachStored { row, coefficient ->
        if (visited++ % 256 == 0 && cancellation()) return false
        val column = point.n + row
        val seat = basis.status[column]
        if (seat == VarStatus.BASIC || seat == VarStatus.FIXED) return@forEachStored
        val magnitude = abs(coefficient)
        if (!magnitude.isFinite() || magnitude <= tolerance) return@forEachStored
        val orientation = if (seat == VarStatus.AT_UPPER) -1.0 else 1.0
        val price = orientation * (point.costD(column) - duals[row])
        val maximumPrice = if (seat == VarStatus.FREE) tolerance else 0.0
        if (!(price >= -tolerance && price <= maximumPrice)) return@forEachStored
        val range = point.boundRangeD(column)
        val span = if (range == Double.MAX_VALUE) Double.POSITIVE_INFINITY else magnitude * range
        val violation = when {
            seat == VarStatus.FREE -> minOf(downViolation, upViolation)
            orientation * coefficient > 0.0 -> downViolation
            else -> upViolation
        }
        // A zero-price logical column that absorbs the whole violation makes this direction unprofitable.
        if (violation.isFinite() && violation > 0.0 && span >= violation) return true
    }
    return false
}

internal class LpRetainedDualLine(
    private val point: LpScalingView,
    private val basis: Basis,
    private val duals: DoubleArray,
    private val pivotalRow: IndexedVector,
    private val slot: Int,
    private val tolerance: Double,
    private val cancellation: ExecutionControl,
) {
    private val ratio = DoubleArray(point.numVars)
    private val displacement = DoubleArray(point.numVars)
    private val effects = DoubleArray(point.numVars)
    private val columns = IntArray(point.numVars)
    private val order = IntArray(point.numVars)
    private val sortScratch = IntArray(point.numVars)

    class Proposal(val duals: DoubleArray, val basis: Basis, val gain: Double)

    fun price(): Boolean {
        for (column in basis.status.indices) {
            if (column % 256 == 0 && cancellation()) return false
            val seat = basis.status[column]
            if (seat == VarStatus.BASIC || seat == VarStatus.FIXED) continue
            var coefficient = 0.0
            var reduced = point.costD(column)
            if (column < point.n) {
                point.forEachInColumn(column) { row, value ->
                    coefficient += value * pivotalRow[row]
                    reduced -= value * duals[row]
                }
            } else {
                val row = column - point.n
                coefficient = pivotalRow[row]
                reduced -= duals[row]
            }
            if (!coefficient.isFinite() || !reduced.isFinite()) return false
            if (abs(coefficient) <= tolerance) continue
            val orientation = if (seat == VarStatus.AT_UPPER) -1.0 else 1.0
            val price = orientation * reduced
            if (price < -tolerance || (seat == VarStatus.FREE && abs(price) > tolerance)) return false
            effects[column] = orientation * coefficient
            ratio[column] = if (seat == VarStatus.FREE) 0.0 else maxOf(0.0, price) / abs(coefficient)
            val range = point.boundRangeD(column)
            displacement[column] = if (range == Double.MAX_VALUE) Double.POSITIVE_INFINITY
            else abs(coefficient) * range
        }
        return !cancellation()
    }

    // Finite bound flips consume part of the violation before a breakpoint stops the dual step.
    fun proposal(upper: Boolean, violation: Double, fundSort: ((Int) -> Boolean)? = null): Proposal? {
        val direction = if (upper) 1.0 else -1.0
        var count = 0
        for (column in effects.indices) {
            if (effects[column] * direction > 0.0 ||
                (basis.status[column] == VarStatus.FREE && effects[column] != 0.0)
            ) columns[count++] = column
        }
        if (count == 0 || fundSort?.invoke(count) == false) return null
        val sorted = argsortBy(count, order, sortScratch) { left, right ->
            ratio[columns[left]].compareTo(ratio[columns[right]])
        }
        var remaining = violation
        var previousRatio = 0.0
        var gain = 0.0
        for (index in 0 until count) {
            if (index % 256 == 0 && cancellation()) return null
            val entering = columns[sorted[index]]
            val span = displacement[entering]
            val nextRatio = ratio[entering]
            gain += remaining * (nextRatio - previousRatio)
            if (span >= remaining || index + 1 == count) {
                val step = nextRatio * direction
                if (!step.isFinite() || !gain.isFinite()) return null
                val multipliers = DoubleArray(duals.size) { row ->
                    point.sourceDual(row, duals[row] + step * pivotalRow[row])
                }
                val headings = basis.basicVars.copyOf()
                val statuses = basis.status.copyOf()
                statuses[headings[slot]] = if (upper) VarStatus.AT_UPPER else VarStatus.AT_LOWER
                headings[slot] = entering
                statuses[entering] = VarStatus.BASIC
                return Proposal(multipliers, Basis(headings, statuses), gain)
            }
            remaining -= span
            previousRatio = nextRatio
        }
        return null
    }
}

internal fun certifyRetainedDualPair(
    state: LpExactState, column: Int, split: Long, down: LpRetainedDualLine.Proposal, up: LpRetainedDualLine.Proposal,
    grant: LpCertificationGrant, limits: ReconstructionLimits, policy: LpCertificationPolicy,
    cancellation: ExecutionControl, observe: (LpProbeMetrics) -> Unit,
): LpDirectionalBounds? {
    val matrix = ProbeReconstructionMatrix()
    var work = grant.work
    var allocation = grant.allocation
    fun check(
        hint: LpRetainedDualLine.Proposal, endpoint: Long, upper: Boolean,
    ): CertifiedLpBound? {
        return certifyRetainedBound(hint, LpCertificationGrant(work, allocation), limits, policy, cancellation,
            matrix, { meter -> state.probeBound(column, upper, endpoint, meter) }) {
            work -= it.work
            allocation -= it.certificateAllocation
            observe(it)
        }
    }
    val below = check(down, split, upper = true) ?: return null
    val above = check(up, split + 1L, upper = false) ?: return null
    return LpDirectionalBounds(below, above)
}

internal fun certifyRetainedBound(
    hint: LpRetainedDualLine.Proposal, grant: LpCertificationGrant, limits: ReconstructionLimits,
    policy: LpCertificationPolicy, cancellation: ExecutionControl, matrix: ProbeReconstructionMatrix,
    project: (LpProjectionMeter) -> LpExactState?, boundCheck: LpBoundCheck = LpBoundCheck.SCALED_VALUE,
    preferBasis: Boolean = true, requireNonnegativeBound: Boolean = false,
    observe: (LpProbeMetrics) -> Unit,
): CertifiedLpBound? {
    val projection = LpProjectionMeter(grant.work, grant.allocation, cancellation)
    val child = try {
        project(projection)
    } catch (_: LpProjectionStop) {
        null
    } finally {
        observe(LpProbeMetrics(projection.work, 0L, 0, certificateAllocation = projection.allocation))
    }
    val work = grant.work - projection.work
    val allocation = grant.allocation - projection.allocation
    if (child == null || work == 0L || allocation == 0L) {
        observe(LpProbeMetrics(0L, 0L, 0,
            if (cancellation()) LpProbeDecline.CANCELLED else LpProbeDecline.ALLOWANCE))
        return null
    }
    val checked = certifyLpProbeBound(
        child, hint.duals, hint.basis, LpCertificationGrant(work, allocation).restrict(limits),
        policy, cancellation, matrix, boundCheck, preferBasis, requireNonnegativeBound,
    )
    val metrics = checked.metrics
    val decline = if (checked.bound != null) null else when (metrics.decline) {
        ReconstructionDecline.WORK, ReconstructionDecline.ALLOCATION -> LpProbeDecline.ALLOWANCE
        ReconstructionDecline.CANCELLED -> LpProbeDecline.CANCELLED
        else -> LpProbeDecline.CERTIFICATE
    }
    observe(LpProbeMetrics(0L, 0L, if (decline == null) 1 else 0, decline, certificateWork = metrics.work,
        certificateAllocation = metrics.allocation, certificateBasisWork = metrics.basisWork,
        certificateRestarts = metrics.verificationRestarts, reconstruction = metrics))
    return checked.bound.takeUnless { cancellation() }
}

internal fun checkNumericalDualPair(
    model: LpModel, column: Int, split: Long,
    down: LpRetainedDualLine.Proposal?, up: LpRetainedDualLine.Proposal?, allowance: Long,
    cancellation: ExecutionControl, retainDeductions: Boolean, observe: (LpProbeMetrics) -> Unit,
): LpNumericalDirectionalBounds? {
    val origin = model.exactState?.model?.column(column)?.origin?.exactLong() ?: return null
    val relative = subExact(split, origin)
    val exactLimit = 1L shl 53
    if (relative !in -exactLimit until exactLimit) return null
    val meter = LpProjectionMeter(allowance, minOf(allowance, Long.MAX_VALUE / 16L) * 16L, cancellation)
    val checker = FloatDeductionCertificate.ChildBounds(model, meter, retainDeductions)

    fun child(dual: DoubleArray, endpoint: Long, upper: Boolean): Double? {
        if (cancellation()) {
            observe(LpProbeMetrics(0L, 0L, 0, LpProbeDecline.CANCELLED))
            return null
        }
        val workBefore = meter.work
        val bytesBefore = meter.allocation
        val bound = try {
            checker.lowerBound(dual, FloatChildSide(column, upper, endpoint.toDouble()))
        } catch (_: LpProjectionStop) {
            null
        }
        val decline = when {
            cancellation() -> LpProbeDecline.CANCELLED
            meter.decline != null -> LpProbeDecline.ALLOWANCE
            bound == null -> LpProbeDecline.CERTIFICATE
            else -> null
        }
        observe(LpProbeMetrics(0L, 0L, if (decline == null) 1 else 0, decline,
            certificateWork = meter.work - workBefore, certificateAllocation = meter.allocation - bytesBefore))
        return bound.takeIf { decline == null }
    }
    val below = down?.let { child(it.duals, relative, upper = true) }
    val above = up?.takeIf { meter.decline == null }?.let { child(it.duals, relative + 1L, upper = false) }
    return if (below == null && above == null) null else LpNumericalDirectionalBounds(below, above)
}
