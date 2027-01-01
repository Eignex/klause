package com.eignex.klause.theory

import com.eignex.klause.InternalKlauseApi

// A permanent entry added below the root. Retracting past the lowest level that has seen it drops what that level
// derived from it, so `retractLate` hands it to `reindex` again until the root has seen it.
@InternalKlauseApi
interface LateEntry {
    var minSeenLevel: Int
}

@InternalKlauseApi
inline fun <T : LateEntry> ArrayList<T>.retractLate(level: Int, reindex: (T) -> Unit) {
    var write = 0
    for (index in indices) {
        val late = this[index]
        if (late.minSeenLevel > level) {
            late.minSeenLevel = level
            reindex(late)
        }
        if (late.minSeenLevel > 0) this[write++] = late
    }
    while (size > write) removeAt(lastIndex)
}
