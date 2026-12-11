package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.Frac128

internal actual fun beginExactLpStage(stage: String, depth: Int, detail: String): (() -> Unit)? = null

internal actual fun recordExactLpPointTransition(
    authority: ReconstructionAuthority,
    coordinates: List<Frac128>,
    statuses: Array<VarStatus>?,
) = Unit
