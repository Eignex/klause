package com.eignex.klause.theory

import com.eignex.klause.lp.engine.LpRefinementLimits
import com.eignex.klause.simplex.exact.ExactContinuationLimits

// Every tuning constant of the shared theory layer, in one place so that each can be read against the others.

// Limits of the refinement and of the exact continuation of one real cell; caller work funding and cancellation bound
// both, while exceeding refinement rounds falls back to exact simplex.
internal val CELL_REFINEMENT: LpRefinementLimits = LpRefinementLimits(
    maxRounds = 64,
    maxCoordinates = Int.MAX_VALUE,
    maxEntries = Int.MAX_VALUE,
    maxBits = Int.MAX_VALUE,
    maxWork = Long.MAX_VALUE,
    maxAllocation = Long.MAX_VALUE,
    maxPivots = Int.MAX_VALUE,
    maxBasisDimension = Int.MAX_VALUE,
    maxBasisFill = Int.MAX_VALUE,
)

internal val CELL_CONTINUATION: ExactContinuationLimits = ExactContinuationLimits(
    maxColumns = Int.MAX_VALUE,
    maxCells = Int.MAX_VALUE,
    maxBits = Int.MAX_VALUE,
    maxWork = Long.MAX_VALUE,
    maxAllocation = Long.MAX_VALUE,
    maxImportPivots = Int.MAX_VALUE,
    maxPivots = Int.MAX_VALUE,
)

// Most cases a factor is split into to make it linear under each of them; factors needing more cases decline
// conditioned-linear encoding and fall back to polynomial completion or CP ownership.
internal const val MAX_CONDITIONED_LINEAR_CASES: Int = 4096
