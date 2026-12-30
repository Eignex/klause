package com.eignex.klause.propagation.factor.global.internals

internal class InverseCache(val fRegin: ReginCache = ReginCache(), val gRegin: ReginCache = ReginCache()) {
    var initialized: Boolean = false
    var conflictVars: IntArray? = null
    var allDifferentConflict: AllDifferentConflict? = null
}
