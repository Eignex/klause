package com.eignex.klause.util

import kotlin.native.concurrent.ThreadLocal

@ThreadLocal
internal actual var activePrimaryWorkerClock: PrimaryWorkerClock? = null

internal actual fun primaryWorkerAllocationCounter(): (() -> Long)? = null
