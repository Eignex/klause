package com.eignex.klause.propagation.factor.global.internals

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
class InverseCache(val fRegin: ReginCache = ReginCache(), val gRegin: ReginCache = ReginCache()) {
    var initialized: Boolean = false
    var conflictVars: IntArray? = null
    var allDifferentConflict: AllDifferentConflict? = null
}
