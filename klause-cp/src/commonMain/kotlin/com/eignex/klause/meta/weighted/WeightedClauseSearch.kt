package com.eignex.klause.meta.weighted

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.engine.GapBoundedSearch
import com.eignex.klause.engine.IncumbentBootstrapSearch
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.engine.SliceWorkAccounting
import com.eignex.klause.engine.runWithin
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
class WeightedClauseSearch(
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
    override val bootstrapPending: Boolean get() = (child as? IncumbentBootstrapSearch)?.bootstrapPending == true
    override val repaidWork: Long? get() = (child as? SliceWorkAccounting)?.repaidWork

    private val instructions get() = child as? InstructionSlicedSearch
    private val bounds get() = child as? GapBoundedSearch
    private val reseed get() = child as? ReseedGuard

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = runSlice(SliceAllowance(global, sliceMillis, sliceNodes), onIncumbent)

    override fun runSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val result = child.runWithin(allowance) { point ->
            (project(point) as? MinimizeResult.WithSample)?.let(onIncumbent)
        }
        return result?.let(finish)
    }
}
