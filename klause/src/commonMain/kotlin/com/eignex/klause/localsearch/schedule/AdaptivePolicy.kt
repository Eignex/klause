package com.eignex.klause.localsearch.schedule

/** A local-search policy that retunes itself while the search runs. */
interface AdaptivePolicy {
    /** Reset to the initial configuration. */
    fun reset()
}
