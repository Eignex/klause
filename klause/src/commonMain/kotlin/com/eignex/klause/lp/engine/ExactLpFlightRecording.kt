package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.Frac128

internal expect fun beginExactLpStage(stage: String, depth: Int, detail: String): (() -> Unit)?

internal expect fun recordExactLpPointTransition(
    authority: ReconstructionAuthority,
    coordinates: List<Frac128>,
    statuses: Array<VarStatus>?,
)

internal inline fun <T> recordExactLpStage(stage: String, depth: Int, detail: String = "", action: () -> T): T {
    val finish = beginExactLpStage(stage, depth, detail) ?: return action()
    try {
        return action()
    } finally {
        finish()
    }
}
