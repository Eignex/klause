package com.eignex.klause.propagation

import com.eignex.klause.solver.search.LearnedPolicyRows

internal class NativeLearnedMetadata : LearnedPolicyRows(columns = 9, objectColumns = false) {
    fun add(lbd: Int, permanent: Boolean, origin: Int, admission: Long) =
        add(0, lbd, permanent, origin, admission, null)

    companion object {
        const val SCAN = 6
        const val WATCH_FIRST = 7
        const val WATCH_SECOND = 8
    }
}
