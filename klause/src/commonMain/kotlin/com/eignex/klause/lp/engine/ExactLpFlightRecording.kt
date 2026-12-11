package com.eignex.klause.lp.engine

internal expect fun beginExactLpStage(stage: String, depth: Int, detail: String): (() -> Unit)?

internal inline fun <T> recordExactLpStage(stage: String, depth: Int, detail: String = "", action: () -> T): T {
    val finish = beginExactLpStage(stage, depth, detail) ?: return action()
    try {
        return action()
    } finally {
        finish()
    }
}

internal inline fun <T> recordExactLpRootStage(stage: String, depth: Int, detail: String = "", action: () -> T): T =
    if (depth == 0) recordExactLpStage(stage, depth, detail, action) else action()
