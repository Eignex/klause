package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.RationalBasisLimits
import com.eignex.klause.util.ExecutionControl

/** Owns a private solver whose immutable rows and initial factors came from a paid parent. */
internal class DetachedFixedCursor(
    private val solver: RevisedSimplex,
    private val model: LpModel,
    private val basis: Basis,
    private val limit: Long,
    private val entries: Long,
    private val observe: (preparation: Long, solve: Long, allocation: Long, termination: LpFloatTermination?) -> Unit,
) : AutoCloseable {
    private var cursor: LpSolveCursor<FloatLpResult?>? = null
    private var paid = 0L
    private var paidFactors = 0L
    private var completedBasis: Basis? = null
    private var closed = false

    fun advance(work: Long, checking: ExecutionControl): LpSolveStep<DoubleArray?> {
        check(!closed)
        if (work <= 0L || checking()) {
            return if (cursor == null) LpSolveStep.Completed(null) else LpSolveStep.Paused
        }
        val factorReserve = minOf(entries - paidFactors, work / 4L)
        val next = paid + minOf(work - factorReserve, limit - paid)
        if (next <= paid) return LpSolveStep.Completed(null)
        val active = cursor ?: solver.openWarmSolve(basis, null,
            retainFundingStop = true).also { cursor = it }
        val step = try {
            active.advance(workLimit = next - paid, shouldPause = { checking() })
        } catch (_: BasisArithmeticException) {
            LpSolveStep.Completed(null)
        } finally {
            observeProgress()
        }
        return when (step) {
            LpSolveStep.Paused -> {
                // A source factor copy is tied to the parent's generation until the child installs it.
                if (paid >= limit || !solver.hasImportedFactors || solver.lastTermination == LpFloatTermination.PIVOTS) {
                    LpSolveStep.Completed(null)
                } else LpSolveStep.Paused
            }
            is LpSolveStep.Completed -> {
                val result = step.value?.takeIf { it.optimal && paid <= next && !checking() }
                completedBasis = result?.basis
                LpSolveStep.Completed(result?.primal)
            }
        }
    }

    fun certify(grant: LpCertificationGrant, checking: ExecutionControl): ExactBasisVerification? {
        check(!closed)
        val result = completedBasis ?: return null
        if (grant.work <= 0L || grant.allocation <= 0L || checking()) return null
        val limits = ExactBasisLimits(RationalBasisLimits(dimension = model.m),
            ReconstructionLimits(maxWork = grant.work, maxAllocation = grant.allocation))
        return verifyExactBasis(model, result, cancellation = checking, limits = grant.restrict(limits),
            primalOnly = true)
    }

    fun captureBasis(opening: Boolean, valueLimit: Int, byteLimit: Int, checking: ExecutionControl): ByteArray? {
        check(!closed)
        val state = model.exactState ?: return null
        val result = if (opening) basis else completedBasis ?: return null
        val label = if (opening) "detached-opening-basis" else "detached-completed-basis"
        val settings = LpReplaySettings(label, 0L,
            solverKind = LpReplaySolverKind.PERSISTENT, componentSplit = false, workLimit = limit)
        return LpExactCapture.capture(state, settings, listOf(LpExactReplayEvent.Solve(result)))
            .encodeWithin(valueLimit, byteLimit, checking)
    }

    private fun observeProgress() {
        val metrics = solver.lastMetrics
        val total = maxOf(paid, metrics.workOps)
        val factors = maxOf(paidFactors, if (metrics.basisBuildUnmeasured > 0L) entries
        else minOf(entries, metrics.factorEntriesBuilt))
        val work = total - paid
        val preparation = factors - paidFactors
        paid = total
        paidFactors = factors
        observe(preparation, work, 32L * (work + preparation), solver.lastTermination)
    }

    override fun close() {
        if (closed) return
        closed = true
        try {
            cursor?.close()
        } finally {
            solver.close()
        }
    }
}
