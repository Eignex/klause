package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import kotlin.time.TimeSource

private val origin = TimeSource.Monotonic.markNow()

@InternalKlauseApi
actual fun monotonicNanos(): Long = origin.elapsedNow().inWholeNanoseconds
