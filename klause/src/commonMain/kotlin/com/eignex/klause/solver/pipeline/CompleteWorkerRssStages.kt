package com.eignex.klause.solver.pipeline

internal expect fun recordCompleteWorkerRss(stage: String)

internal inline fun <T> observeCompleteWorkerRss(stage: String, action: () -> T): T {
    recordCompleteWorkerRss(stage + ".before")
    try {
        return action()
    } finally {
        recordCompleteWorkerRss(stage + ".after")
    }
}
