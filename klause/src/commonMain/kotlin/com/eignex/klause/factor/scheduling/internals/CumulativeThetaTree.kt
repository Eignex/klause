package com.eignex.klause.factor.scheduling.internals

import com.eignex.util.arrays.argsortBy

/**
 * Θ-tree for cumulative scheduling envelope reasoning — the data-structure half of the edge-finding
 * propagator on `Cumulative` (P. Vilím, "Edge Finding Filtering Algorithm for Discrete Cumulative
 * Resources in O(kn log n)", CP 2009, https://doi.org/10.1007/978-3-642-04244-7_62).
 *
 * Tasks keep a stable id `0..n-1`. The envelope of Ω ⊆ Θ is `Env(Ω) = C · est(Ω) + e(Ω)`, and with
 * active leaves in non-decreasing EST order each node keeps `e(v) = e(L) + e(R)` and
 * `env(v) = max(env(L) + e(R), env(R))`. Internal sweeps pre-order leaves via `setTasksByStart` for
 * O(log n) updates; public callers may activate tasks in any EST order and the tree reorders lazily
 * on query when an activation violates leaf order.
 */
class CumulativeThetaTree(private val n: Int, capacity: Long) {

    init {
        require(n in 0..MAX_TASKS) { "task count must be in 0..$MAX_TASKS, got $n" }
        require(capacity >= 0) { "capacity must be non-negative, got $capacity" }
    }

    private val capacityL: Long = capacity

    internal fun matches(tasks: Int, capacity: Long): Boolean = tasks == n && capacity == capacityL

    private val leafBase: Int = if (n <= 1) 1 else 1 shl (Int.SIZE_BITS - (n - 1).countLeadingZeroBits())

    private val treeSize: Int = leafBase * 2
    private val energy = LongArray(treeSize)
    private val env = LongArray(treeSize) { NO_ENV }
    private val active = BooleanArray(treeSize)
    private val minEst = LongArray(treeSize)
    private val maxEst = LongArray(treeSize)

    private val leafOf = IntArray(n) { leafBase + it }
    private val taskActive = BooleanArray(n)
    private val taskEst = LongArray(n)
    private val taskEnergyValues = LongArray(n)
    private var activeCount = 0
    private var orderDirty = false

    // Consume the active prefix before the sweep reuses the sort buffers for completion times.
    internal fun setTasksByStart(tasks: IntArray) {
        for (pos in 0 until n) leafOf[tasks[pos]] = leafBase + pos
        if (activeCount > 0) orderDirty = true
    }

    /** Deactivates every task. */
    fun clear() {
        for (k in 0 until treeSize) {
            energy[k] = 0L
            env[k] = NO_ENV
            active[k] = false
            minEst[k] = 0L
            maxEst[k] = 0L
        }
        for (id in 0 until n) {
            taskActive[id] = false
            taskEst[id] = 0L
            taskEnergyValues[id] = 0L
        }
        activeCount = 0
        orderDirty = false
    }

    /** Activates or updates task [id] with [est] and non-negative [taskEnergy]. */
    fun activate(id: Int, est: Long, taskEnergy: Long) {
        require(id in 0 until n) { "task id $id out of 0..${n - 1}" }
        require(taskEnergy >= 0L) { "task energy must be non-negative, got $taskEnergy" }
        if (!taskActive[id]) {
            taskActive[id] = true
            activeCount++
        }
        taskEst[id] = est
        taskEnergyValues[id] = taskEnergy
        if (orderDirty) return
        val k = leafOf[id]
        active[k] = true
        energy[k] = taskEnergy
        env[k] = capacityL * est + taskEnergy
        minEst[k] = est
        maxEst[k] = est
        siftUp(k)
    }

    /** Removes task [id] from Θ. */
    fun deactivate(id: Int) {
        require(id in 0 until n) { "task id $id out of 0..${n - 1}" }
        if (!taskActive[id]) return
        taskActive[id] = false
        activeCount--
        if (orderDirty) return
        val k = leafOf[id]
        active[k] = false
        energy[k] = 0L
        env[k] = NO_ENV
        siftUp(k)
    }

    /** Whether task [id] currently contributes to Θ. */
    fun isActive(id: Int): Boolean = id in 0 until n && taskActive[id]

    /** `max(C · est(Ω) + e(Ω))` over non-empty Ω ⊆ Θ, or [NO_ENV] when Θ is empty. */
    fun envOfTheta(): Long {
        if (activeCount == 0) return NO_ENV
        if (orderDirty) rebuildInStartOrder()
        return env[1]
    }

    /** Root envelope if [id] were activated with (`est`, [taskEnergy]), without mutating the tree. */
    fun envIfActivated(id: Int, est: Long, taskEnergy: Long): Long {
        require(id in 0 until n) { "task id $id out of 0..${n - 1}" }
        require(taskEnergy >= 0L) { "task energy must be non-negative, got $taskEnergy" }
        if (orderDirty) rebuildInStartOrder()
        var k = leafOf[id]
        var e = taskEnergy
        var ev = capacityL * est + taskEnergy
        var lo = est
        var hi = est
        while (k > 1) {
            val parent = k ushr 1
            val left = parent shl 1
            val right = left or 1
            if (k == left) {
                if (active[right]) {
                    if (hi > minEst[right]) return envIfActivatedOrdered(id, est, taskEnergy)
                    hi = maxEst[right]
                    ev = maxOf(ev + energy[right], env[right])
                    e += energy[right]
                }
            } else if (active[left]) {
                if (maxEst[left] > lo) return envIfActivatedOrdered(id, est, taskEnergy)
                lo = minEst[left]
                ev = maxOf(env[left] + e, ev)
                e += energy[left]
            }
            k = parent
        }
        return ev
    }

    // Exact O(log n) non-mutating fold when the hypothetical `est` falls out of `leafOf[id]`'s EST slot.
    private fun envIfActivatedOrdered(id: Int, est: Long, taskEnergy: Long): Long {
        val excludeLeaf = if (taskActive[id]) leafOf[id] else -1
        val leftBlock = Block()
        val rightBlock = Block()

        fun visit(k: Int, nodeLo: Int, nodeHi: Int) {
            if (!active[k]) return
            if (nodeLo == nodeHi) {
                if (k == excludeLeaf) return
                val target = if (minEst[k] <= est) leftBlock else rightBlock
                target.append(energy[k], env[k])
                return
            }
            if (excludeLeaf !in nodeLo..nodeHi) {
                if (maxEst[k] <= est) {
                    leftBlock.append(energy[k], env[k])
                    return
                }
                if (minEst[k] > est) {
                    rightBlock.append(energy[k], env[k])
                    return
                }
            }
            val mid = (nodeLo + nodeHi) ushr 1
            visit(k shl 1, nodeLo, mid)
            visit((k shl 1) or 1, mid + 1, nodeHi)
        }

        visit(1, leafBase, treeSize - 1)
        leftBlock.append(taskEnergy, capacityL * est + taskEnergy)
        if (rightBlock.active) leftBlock.append(rightBlock.energy, rightBlock.env)
        return leftBlock.env
    }

    private class Block {
        var active = false
        var energy = 0L
        var env = NO_ENV

        fun append(nodeEnergy: Long, nodeEnv: Long) {
            if (active) {
                env = maxOf(env + nodeEnergy, nodeEnv)
                energy += nodeEnergy
            } else {
                active = true
                energy = nodeEnergy
                env = nodeEnv
            }
        }
    }

    private fun siftUp(start: Int) {
        var k = start ushr 1
        while (k >= 1) {
            if (!combineNode(k)) {
                orderDirty = true
                return
            }
            k = k ushr 1
        }
    }

    // Returns false when active children violate non-decreasing EST order across this node.
    private fun combineNode(k: Int): Boolean {
        val l = k shl 1
        val r = l or 1
        val activeL = active[l]
        val activeR = active[r]
        active[k] = activeL || activeR
        energy[k] = energy[l] + energy[r]
        when {
            activeL && activeR -> {
                if (maxEst[l] > minEst[r]) return false
                minEst[k] = minEst[l]
                maxEst[k] = maxEst[r]
                env[k] = maxOf(env[l] + energy[r], env[r])
            }
            activeL -> {
                minEst[k] = minEst[l]
                maxEst[k] = maxEst[l]
                env[k] = env[l]
            }
            activeR -> {
                minEst[k] = minEst[r]
                maxEst[k] = maxEst[r]
                env[k] = env[r]
            }
            else -> {
                env[k] = NO_ENV
            }
        }
        return true
    }

    private fun rebuildInStartOrder() {
        val activeIds = IntArray(activeCount)
        var w = 0
        for (id in 0 until n) if (taskActive[id]) activeIds[w++] = id
        val sorted = argsortBy(activeCount, IntArray(activeCount), IntArray(activeCount)) { a, b ->
            taskEst[activeIds[a]].compareTo(taskEst[activeIds[b]])
        }
        for (k in leafBase until treeSize) {
            active[k] = false
            energy[k] = 0L
            env[k] = NO_ENV
        }
        var pos = 0
        while (pos < activeCount) {
            val id = activeIds[sorted[pos]]
            val leaf = leafBase + pos
            leafOf[id] = leaf
            val est = taskEst[id]
            val e = taskEnergyValues[id]
            active[leaf] = true
            energy[leaf] = e
            env[leaf] = capacityL * est + e
            minEst[leaf] = est
            maxEst[leaf] = est
            pos++
        }
        for (id in 0 until n) {
            if (!taskActive[id]) leafOf[id] = leafBase + pos++
        }
        for (k in leafBase - 1 downTo 1) combineNode(k)
        orderDirty = false
    }

    /** Shared constants. */
    companion object {
        /** Envelope returned by [envOfTheta] when Θ is empty. */
        const val NO_ENV: Long = Long.MIN_VALUE / 2

        // Backing arrays hold 2 * leafBase entries where leafBase is the next power of two >= n.
        private const val MAX_TASKS: Int = 1 shl 29
    }
}
