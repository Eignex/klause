package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.util.concurrent.Mutex

// Each additional tree worker can displace one probe. Only the probe itself can
// give up its lane, between walks, after another probe installed an incumbent.
internal class SpatialProbeAllocation {
    private val lock = Mutex(concurrent = true)
    private val contributors = mutableSetOf<Int>()
    private val retried = mutableSetOf<Int>()
    private var helpers = 0
    private val retired = mutableSetOf<Int>()

    fun helperOpened() = lock.withLock { helpers += 1 }

    fun improved(arm: Int) = lock.withLock {
        contributors += arm
    }

    fun retireBeforeRestart(arm: Int): Boolean = lock.withLock {
        if (arm in retired) return@withLock true
        if (contributors.isEmpty() || arm in contributors || retired.size >= helpers) return@withLock false
        // A probe that has not contributed gets another walk with a fresh start.
        if (retried.add(arm)) return@withLock false
        retired.add(arm)
    }
}
