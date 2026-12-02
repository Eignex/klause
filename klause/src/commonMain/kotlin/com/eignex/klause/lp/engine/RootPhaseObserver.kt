package com.eignex.klause.lp.engine

import com.eignex.klause.util.monotonicNanos

internal inline fun <T> observeRootPhase(name: String, depth: Int, block: () -> T): T {
    if (depth != 0) return block()
    val start = monotonicNanos()
    try {
        return block()
    } finally {
        println("LP_ROOT phase=$name start=$start end=${monotonicNanos()}")
    }
}
