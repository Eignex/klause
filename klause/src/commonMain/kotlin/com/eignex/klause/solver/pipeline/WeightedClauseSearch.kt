package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.GapBoundedSearch
import com.eignex.klause.solver.IncumbentBootstrapSearch
import com.eignex.klause.solver.InstructionSlicedSearch
import com.eignex.klause.solver.ReseedGuard
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.SlicePausableSearch
import com.eignex.klause.solver.SliceWorkAccounting
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl

internal class WeightedClauseSearch(
    private val child: ResumableSearch,
    private val project: (MinimizeResult) -> MinimizeResult,
    private val finish: (MinimizeResult) -> MinimizeResult = project,
) : ResumableSearch by child, SlicePausableSearch, InstructionSlicedSearch, IncumbentBootstrapSearch, GapBoundedSearch,
    ReseedGuard, SliceWorkAccounting {
    override val chargedInstructions: Long
        get() = instructions?.chargedInstructions ?: child.stats.ls.moves.sum.toLong()
    override val auxiliaryWork: Long get() = instructions?.auxiliaryWork ?: 0L
    override val appliedOptimalityGap: Boolean get() = bounds?.appliedOptimalityGap == true
    override val gapFloor: Double get() = bounds?.gapFloor ?: Double.POSITIVE_INFINITY
    override val exhaustionBound: Double get() = bounds?.exhaustionBound ?: Double.NaN
    override val canReseed: Boolean get() = reseed?.canReseed ?: true
    override val canContinuePreparation: Boolean get() = reseed?.canContinuePreparation == true
    override val incumbentTrialPending: Boolean get() = reseed?.incumbentTrialPending == true
    override val bootstrapPending: Boolean get() = (child as? IncumbentBootstrapSearch)?.bootstrapPending == true
    override val repaidWork: Long? get() = (child as? SliceWorkAccounting)?.repaidWork

    private val instructions get() = child as? InstructionSlicedSearch
    private val bounds get() = child as? GapBoundedSearch
    private val reseed get() = child as? ReseedGuard

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = runSlice(global, sliceMillis, -1, onIncumbent)

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = runSliceWithPause(global, sliceMillis, sliceNodes, Cancellation.Never, onIncumbent)

    override fun runSliceWithPause(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        pause: Cancellation,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val report = sourcePublication(onIncumbent)
        val result = if (child is SlicePausableSearch) {
            child.runSliceWithPause(global, sliceMillis, sliceNodes, pause, report)
        } else child.runSlice(global, sliceMillis, sliceNodes, report)
        return result?.let(finish)
    }

    override fun runInstructionSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val report = sourcePublication(onIncumbent)
        val counted = instructions
        val result = if (counted == null) child.runSlice(global, sliceMillis, sliceInstructions, report)
        else counted.runInstructionSlice(global, sliceMillis, sliceInstructions, report)
        return result?.let(finish)
    }

    override fun runScheduledSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceInstructions: Long,
        sliceWork: Long,
        instructionsPerWork: Double,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val report = sourcePublication(onIncumbent)
        val counted = instructions
        val result = if (counted == null) child.runSlice(global, sliceMillis, sliceWork, report)
        else counted.runScheduledSlice(global, sliceMillis, sliceInstructions, sliceWork, instructionsPerWork, report)
        return result?.let(finish)
    }

    private fun sourcePublication(
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): (MinimizeResult.WithSample) -> Unit = { point ->
        (project(point) as? MinimizeResult.WithSample)?.let(onIncumbent)
    }
}
