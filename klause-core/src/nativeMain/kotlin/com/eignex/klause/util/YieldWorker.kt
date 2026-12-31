package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import platform.posix.sched_yield

@InternalKlauseApi
actual fun yieldWorker() {
    sched_yield()
}
