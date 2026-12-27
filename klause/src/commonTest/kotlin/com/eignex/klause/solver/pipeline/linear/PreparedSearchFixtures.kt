package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.solver.execution.PlannedSearch
import com.eignex.klause.solver.execution.PreparedSearchRegistrations
import com.eignex.klause.solver.search.SearchLearnedDbParams
import com.eignex.klause.util.ExecutionControl

internal fun PreparedSearchRegistrations.openUnlimited(): PlannedSearch =
    open(Long.MAX_VALUE, ExecutionControl.Never, SearchLearnedDbParams(), null, null)
