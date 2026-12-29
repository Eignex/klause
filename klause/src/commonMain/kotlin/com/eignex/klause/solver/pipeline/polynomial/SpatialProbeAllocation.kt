package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.util.concurrent.Mutex

// Each additional tree worker can displace one probe. Only the probe itself can
// give up its lane, between walks, after another probe installed an incumbent.
internal class SpatialProbeAllocation {
    private val lock = Mutex(concurrent = true)
    private var leader: Int? = null
    private var helpers = 0
    private val retired = mutableSetOf<Int>()

    fun helperOpened() = lock.withLock { helpers += 1 }

    fun improved(arm: Int) = lock.withLock {
        if (arm !in retired) leader = arm
    }

    fun retireBeforeRestart(arm: Int): Boolean = lock.withLock {
        if (arm in retired) return@withLock true
        if (leader == null || leader == arm || retired.size >= helpers) return@withLock false
        retired.add(arm)
    }
}
