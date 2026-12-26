package com.eignex.klause.lp

import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.ReconstructionLimits

internal data class SparseSourceLpPolicy(
    val preparation: SparseSourceLpLimits = SparseSourceLpLimits(),
    val floating: LpFloatAllowance? = null,
    val quantum: Long = LpTuning.DEFAULT.sourceLpWorkQuantum,
    val certificate: ReconstructionLimits? = null,
    val rowPolicy: SparseSourceLpRowPolicy = SparseSourceLpRowPolicy.IDENTITY,
) {
    init {
        require((floating == null || floating.work > 0L) && quantum > 0L)
    }

    fun funded(work: Long): LpFloatAllowance {
        require(work > 0L)
        val baseline = floating ?: return LpFloatAllowance(work, 0)
        if (baseline.iterations == 0) return LpFloatAllowance(work, 0)
        val blocks = work / baseline.work + if (work % baseline.work == 0L) 0L else 1L
        val iterations = if (blocks > Int.MAX_VALUE / baseline.iterations) Int.MAX_VALUE
        else (blocks * baseline.iterations).toInt()
        return LpFloatAllowance(work, iterations)
    }
}
