package com.eignex.klause.propagation

internal class NativeLearnedMetadata : LearnedPolicyRows(columns = 9, retiredFlag = 4, objectColumns = false) {
    fun add(lbd: Int, permanent: Boolean, origin: Int, admission: Long) =
        add(0, lbd, permanent, origin, admission, null)

    companion object {
        const val LBD = 0
        const val PERMANENT = 1
        const val TIER = 2
        const val BOOL_REASONS = 3
        const val STAGES = 4
        const val ORIGIN = 5
        const val SCAN = 6
        const val WATCH_FIRST = 7
        const val WATCH_SECOND = 8
    }
}
