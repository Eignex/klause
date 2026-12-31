package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
actual fun yieldWorker() {
    Thread.yield()
}
