package com.eignex.klause.util

private val workerClock = ThreadLocal<PrimaryWorkerClock>()

internal actual var activePrimaryWorkerClock: PrimaryWorkerClock?
    get() = workerClock.get()
    set(value) {
        if (value == null) workerClock.remove() else workerClock.set(value)
    }
