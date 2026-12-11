package com.eignex.klause.backtrack.lp

internal class LpCheckedRestartWindow {
    private val checked = LongArray(CHECKED_POINTS) { -1L }
    private var next = 0
    private var node = 0L
    private var latestRestart = -1L
    private var previousRestart = -1L
    var epoch: Int = 0
        private set

    fun beginNode() {
        node++
    }

    fun checkedPoint() {
        if (checked[(next + CHECKED_POINTS - 1) % CHECKED_POINTS] == node) return
        checked[next] = node
        next = (next + 1) % CHECKED_POINTS
    }

    fun restart() {
        previousRestart = latestRestart
        latestRestart = node
        epoch++
    }

    fun clearPoints() {
        checked.fill(-1L)
        next = 0
    }

    fun fresh(observed: Long, recent: Boolean): Boolean =
        if (observed > latestRestart) recent else canCarry(observed)

    fun canCarry(observed: Long): Boolean =
        observed > previousRestart && observed <= latestRestart && node - observed <= MAX_NODE_GAP && observed in checked

    private companion object {
        const val CHECKED_POINTS = 4
        const val MAX_NODE_GAP = 2_048L
    }
}
