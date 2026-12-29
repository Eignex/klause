package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.PreparingSatisfaction
import com.eignex.klause.solver.execution.PinnedSearchCompletion
import com.eignex.klause.solver.execution.finitePins
import com.eignex.klause.solver.source.SourcePointCompletion

// Completes a source point in the finite problem the portfolio searches. A real column of the point is left to the
// leaf, whose relaxation decides it.
internal fun finitePointCompletion(solver: BacktrackSolver, params: BacktrackParams): SourcePointCompletion =
    PinnedSearchCompletion(params.cancellation) { point, slice ->
        val pins = point.finitePins(solver.problem)
        if (pins.isEmpty) null
        else PreparingSatisfaction(solver, params.copy(assumptions = pins, nativeSat = false), containingSlice = slice)
    }
