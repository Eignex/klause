package com.eignex.klause.portfolio

import com.eignex.klause.ir.Factor
import com.eignex.klause.localsearch.Invariant

internal actual val sheepCensus = false
internal actual fun sheepHeapCheckpoint(phase: String, detail: String) = Unit
internal actual fun sheepBackingBytes(array: Any?): Long = 0L
internal actual fun sheepIntArrayBytes(length: Int): Long = 0L
internal actual fun sheepCachedWeights(factor: Factor): LongArray? = null
internal actual fun sheepSignedBackingBytes(invariant: Invariant): Long = 0L
