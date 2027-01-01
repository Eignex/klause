package com.eignex.klause.formats.flatzinc

import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.stats.LpStats

internal fun FlatZincProgram.sourceAttachment(): SourceAttachment =
    SourceAttachment(problem, definitionHints, searchHints)

internal fun FlatZincProgram.prepareSourceExecution(request: SourceSetupRequest): PreparedSourceInvocation {
    require(request.source.originalSource === problem) { "FlatZinc request belongs to another source" }
    return SourceSetup.prepare(request)
}

internal fun FlatZincProgram.prepareSourceExecution(
    request: SourceSetupRequest,
    onLpStats: (LpStats) -> Unit,
): PreparedSourceInvocation {
    require(request.source.originalSource === problem) { "FlatZinc request belongs to another source" }
    return SourceSetup.prepare(request, onLpStats)
}
