package com.eignex.klause.solver.pipeline

internal actual fun recordCompleteWorkerRss(stage: String) {
    System.err.println("WORKER_CLOCK stage=$stage ns=${System.nanoTime()}")
}
