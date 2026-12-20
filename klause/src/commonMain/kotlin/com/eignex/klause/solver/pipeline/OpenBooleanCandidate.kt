package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.result.OpenHintUsageSink
import com.eignex.klause.solver.search.SearchCandidateHints

internal fun observedCandidateHints(
    caller: SearchCandidateHints,
    component: SearchCandidateHints,
    usage: OpenHintUsageSink,
): SearchCandidateHints {
    if (caller === SearchCandidateHints.None && component === SearchCandidateHints.None) {
        return SearchCandidateHints.None
    }
    return SearchCandidateHints { variable ->
        if (caller !== SearchCandidateHints.None) {
            usage.callerConsulted()
            val preferred = caller.preferredBool(variable)
            if (preferred != null) {
                usage.callerSelected()
                return@SearchCandidateHints preferred
            }
        }
        if (component === SearchCandidateHints.None) return@SearchCandidateHints null
        usage.componentConsulted()
        component.preferredBool(variable)?.also {
            usage.componentSelected(null, false)
        }
    }
}
