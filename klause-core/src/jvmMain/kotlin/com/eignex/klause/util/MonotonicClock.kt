package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
actual fun monotonicNanos(): Long = System.nanoTime()
