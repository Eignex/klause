package com.eignex.klause.backtrack

import com.eignex.klause.solver.search.SearchRestartPolicy

// LBD-adaptive restarts (Audemard and Simon, "Predicting Learnt Clauses Quality in Modern SAT Solvers",
// IJCAI 2009, https://www.ijcai.org/Proceedings/09/Papers/074.pdf; trail blocking from "Refining Restarts
// Strategies for SAT and UNSAT", CP 2012, https://doi.org/10.1007/978-3-642-33558-7_11). Restart when the
// recent LBD window runs hotter than the global average (`recentLbdAvg · restartMargin > globalLbdAvg`), only
// once the window is full. Block when `trailSize > blockingFactor · recentTrailAvg`: the search is assigning
// deep toward a model. A restart clears the LBD window; a block clears both windows, so it defers rather than
// skips.
internal class GlucoseRestart(
    lbdWindow: Int = 50,
    trailWindow: Int = 5000,
    private val restartMargin: Double = 0.8,
    private val blockingFactor: Double = 1.4,
) : SearchRestartPolicy {
    init {
        require(lbdWindow > 0) { "lbdWindow must be positive, got $lbdWindow" }
        require(trailWindow > 0) { "trailWindow must be positive, got $trailWindow" }
        require(restartMargin > 0.0) { "restartMargin must be positive, got $restartMargin" }
        require(blockingFactor > 0.0) { "blockingFactor must be positive, got $blockingFactor" }
    }

    private val recentLbd = RecentWindow(lbdWindow)
    private val recentTrail = RecentWindow(trailWindow)
    private var globalLbdSum = 0L
    private var conflicts = 0L
    private var restartRequested = false

    override fun beginRun() {
        restartRequested = false
    }

    override fun recordConflict(lbd: Int, trailSize: Int) {
        conflicts++
        globalLbdSum += lbd
        recentLbd.push(lbd)
        recentTrail.push(trailSize)

        // A trail far above its recent average means the solver is driving deep toward a model:
        // defer the restart and reset the LBD window so it must refill before it can trigger again.
        if (recentTrail.isFull && trailSize.toDouble() > blockingFactor * recentTrail.mean) {
            recentTrail.clear()
            recentLbd.clear()
            return
        }

        if (recentLbd.isFull) {
            val globalAvg = globalLbdSum.toDouble() / conflicts
            if (recentLbd.mean * restartMargin > globalAvg) {
                recentLbd.clear()
                restartRequested = true
            }
        }
    }

    // No per-run budget: restarts fire on learned-clause quality.
    override fun shouldRestart(decisionsThisRun: Long): Boolean = restartRequested

    override fun onRestart() {
        restartRequested = false
    }
}

// The last `capacity` values pushed since the window was cleared.
private class RecentWindow(private val capacity: Int) {
    private val values = IntArray(capacity)
    private var count = 0
    private var head = 0
    private var sum = 0L

    val isFull: Boolean get() = count == capacity
    val mean: Double get() = sum.toDouble() / count

    fun push(value: Int) {
        if (count < capacity) {
            values[(head + count) % capacity] = value
            sum += value
            count++
        } else {
            sum += value - values[head]
            values[head] = value
            head = (head + 1) % capacity
        }
    }

    fun clear() {
        count = 0
        head = 0
        sum = 0L
    }
}
