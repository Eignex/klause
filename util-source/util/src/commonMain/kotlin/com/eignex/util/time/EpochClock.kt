package com.eignex.util.time

import kotlin.time.Clock
import kotlin.time.TimeSource

// One anchor per process keeps every library's stamps on the same origin. Advancing it by the monotonic
// clock never steps backwards and leaves the hot path free of shared mutable state.
private val epochStart = Clock.System.now()
private val monotonicStart = TimeSource.Monotonic.markNow()
private val epochStartNanos = epochStart.epochSeconds * 1_000_000_000L + epochStart.nanosecondsOfSecond

/**
 * Nanoseconds since the Unix epoch, never decreasing within a process.
 *
 * The wall clock is read once per process and advanced by the monotonic clock, so stamps stay
 * comparable across processes. Later wall-clock adjustments, and time the host spends suspended
 * where the monotonic clock excludes it, are not reflected.
 */
fun epochNanos(): Long = epochStartNanos + monotonicStart.elapsedNow().inWholeNanoseconds
