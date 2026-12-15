package com.eignex.klause.theory

internal expect fun beginExactOpeningStage(stage: String): (() -> Unit)?

internal inline fun <T> recordExactOpeningStage(stage: String, action: () -> T): T {
    val finish = beginExactOpeningStage(stage) ?: return action()
    try {
        return action()
    } finally {
        finish()
    }
}
