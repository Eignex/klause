package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.IndexedVector
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import kotlin.math.abs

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
    private val downColumns = IntArray(point.numVars)
    private val upColumns = IntArray(point.numVars)
    private var downSize = 0
    private var upSize = 0

    class Proposal(val duals: DoubleArray, val basis: Basis)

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
            val effect = orientation * coefficient
            if (effect > 0.0 || seat == VarStatus.FREE) downColumns[downSize++] = column
            if (effect < 0.0 || seat == VarStatus.FREE) upColumns[upSize++] = column
            ratio[column] = if (seat == VarStatus.FREE) 0.0 else maxOf(0.0, price) / abs(coefficient)
            val range = point.boundRangeD(column)
            displacement[column] = if (range == Double.MAX_VALUE) Double.POSITIVE_INFINITY
            else abs(coefficient) * range
        }
        return !cancellation()
    }

    // Finite bound flips consume part of the violation before a breakpoint stops the dual step.
    fun proposal(upper: Boolean, violation: Double, chargeSort: (Int) -> Boolean): Proposal? {
        val direction = if (upper) 1.0 else -1.0
        val columns = if (upper) downColumns else upColumns
        val count = if (upper) downSize else upSize
        if (count == 0 || !chargeSort(count)) return null
        val sorted = argsortBy(count, IntArray(count), IntArray(count)) { left, right ->
            ratio[columns[left]].compareTo(ratio[columns[right]])
        }
        var remaining = violation
        for (index in 0 until count) {
            if (index % 256 == 0 && cancellation()) return null
            val entering = columns[sorted[index]]
            val span = displacement[entering]
            if (span >= remaining || index + 1 == count) {
                val step = ratio[entering] * direction
                if (!step.isFinite()) return null
                val multipliers = DoubleArray(duals.size) { row ->
                    point.sourceDual(row, duals[row] + step * pivotalRow[row])
                }
                val headings = basis.basicVars.copyOf()
                val statuses = basis.status.copyOf()
                statuses[headings[slot]] = if (upper) VarStatus.AT_UPPER else VarStatus.AT_LOWER
                headings[slot] = entering
                statuses[entering] = VarStatus.BASIC
                return Proposal(multipliers, Basis(headings, statuses))
            }
            remaining -= span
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
        val projection = LpProjectionMeter(work, allocation, cancellation)
        val model = try {
            state.probeBound(column, upper, endpoint, projection)?.ownerWorkingModel(projection)
        } catch (_: LpProjectionStop) {
            null
        } finally {
            work -= projection.work
            allocation -= projection.allocation
            observe(LpProbeMetrics(projection.work, 0L, 0, certificateAllocation = projection.allocation))
        }
        if (model == null || work == 0L || allocation == 0L) {
            observe(LpProbeMetrics(0L, 0L, 0,
                if (cancellation()) LpProbeDecline.CANCELLED else LpProbeDecline.ALLOWANCE))
            return null
        }
        val checked = certifyLpBoundOnly(model, hint.duals, LpCertificationGrant(work, allocation).restrict(limits),
            cancellation, policy = policy, basis = hint.basis, preferBasis = true, probeMatrix = matrix)
        val metrics = checked.metrics
        work -= metrics.work
        allocation -= metrics.allocation
        val decline = if (checked.bound != null) null else when (metrics.decline) {
            ReconstructionDecline.WORK, ReconstructionDecline.ALLOCATION -> LpProbeDecline.ALLOWANCE
            ReconstructionDecline.CANCELLED -> LpProbeDecline.CANCELLED
            else -> LpProbeDecline.CERTIFICATE
        }
        observe(LpProbeMetrics(0L, 0L, if (decline == null) 1 else 0, decline, certificateWork = metrics.work,
            certificateAllocation = metrics.allocation, certificateBasisWork = metrics.basisWork,
            certificateRestarts = metrics.verificationRestarts, certificateDecline = metrics.decline))
        return checked.bound.takeUnless { cancellation() }
    }
    val below = check(down, split, upper = true) ?: return null
    val above = check(up, split + 1L, upper = false) ?: return null
    return LpDirectionalBounds(below, above)
}
