package com.eignex.klause.util

import platform.posix.sched_yield

internal actual fun yieldWorker() {
    sched_yield()
}
