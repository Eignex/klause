package com.eignex.klause.factor.scheduling.internals

import com.eignex.util.arrays.argsortBy
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.maxOf
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.times
import com.eignex.util.numbers.toLong

/**
 * Θ-tree for cumulative scheduling envelope reasoning — the data-structure half of the edge-finding
 * propagator on `Cumulative` (P. Vilím, "Edge Finding Filtering Algorithm for Discrete Cumulative
 * Resources in O(kn log n)", CP 2009, https://doi.org/10.1007/978-3-642-04244-7_62).
 *
 * Tasks keep a stable id `0..n-1`. The envelope of Ω ⊆ Θ is `Env(Ω) = C · est(Ω) + e(Ω)`, and with
 * active leaves in non-decreasing EST order each node keeps `e(v) = e(L) + e(R)` and
 * `env(v) = max(env(L) + e(R), env(R))`. Internal sweeps pre-order leaves via `setTasksByStart` for
 * O(log n) updates; public callers may activate tasks in any EST order and the tree reorders lazily
 * on query when an activation violates leaf order. Only the final maximum is clamped to the [Long] range.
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

    // A wide child can lose the maximum or return to range after a later block adds its energy.
    private var wide: Array<Block?>? = null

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
        wide = null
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
        setLeaf(k, est, taskEnergy)
        siftUp(k)
    }

    private fun setLeaf(k: Int, est: Long, taskEnergy: Long) {
        active[k] = true
        minEst[k] = est
        maxEst[k] = est
        energy[k] = taskEnergy
        try {
            env[k] = addExact(mulExact(capacityL, est), taskEnergy)
            wide?.set(k, null)
        } catch (_: CheckedLongOverflowException) {
            storeWide(k, taskBlock(est, taskEnergy))
        }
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
        wide?.set(k, null)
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
        return wide?.get(1)?.envelope() ?: env[1]
    }

    /** Root envelope if [id] were activated with (`est`, [taskEnergy]), without mutating the tree. */
    fun envIfActivated(id: Int, est: Long, taskEnergy: Long): Long {
        require(id in 0 until n) { "task id $id out of 0..${n - 1}" }
        require(taskEnergy >= 0L) { "task energy must be non-negative, got $taskEnergy" }
        if (orderDirty) rebuildInStartOrder()
        if (wide?.get(1) != null) return envIfActivatedOrdered(id, est, taskEnergy)
        return try {
            envIfActivatedNarrow(id, est, taskEnergy)
        } catch (_: CheckedLongOverflowException) {
            envIfActivatedOrdered(id, est, taskEnergy)
        }
    }

    private fun envIfActivatedNarrow(id: Int, est: Long, taskEnergy: Long): Long {
        var k = leafOf[id]
        var e = taskEnergy
        var ev = addExact(mulExact(capacityL, est), taskEnergy)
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
                    ev = maxOf(addExact(ev, energy[right]), env[right])
                    e = addExact(e, energy[right])
                }
            } else if (active[left]) {
                if (maxEst[left] > lo) return envIfActivatedOrdered(id, est, taskEnergy)
                lo = minEst[left]
                ev = maxOf(addExact(env[left], e), ev)
                e = addExact(e, energy[left])
            }
            k = parent
        }
        return ev
    }

    // Only the paths to the excluded leaf and the insertion point need to be split.
    private fun envIfActivatedOrdered(id: Int, est: Long, taskEnergy: Long): Long {
        val excludeLeaf = if (taskActive[id]) leafOf[id] else -1
        var left: Block? = null
        var right: Block? = null

        fun visit(k: Int, nodeLo: Int, nodeHi: Int) {
            if (!active[k]) return
            if (excludeLeaf !in nodeLo..nodeHi) {
                if (maxEst[k] <= est) {
                    left = left.then(block(k))
                    return
                }
                if (minEst[k] > est) {
                    right = right.then(block(k))
                    return
                }
            }
            if (nodeLo == nodeHi) return
            val mid = (nodeLo + nodeHi) ushr 1
            visit(k shl 1, nodeLo, mid)
            visit((k shl 1) or 1, mid + 1, nodeHi)
        }

        visit(1, leafBase, treeSize - 1)
        val prefix = left.then(taskBlock(est, taskEnergy))
        return (right?.let { prefix.then(it) } ?: prefix).envelope()
    }

    private class Block(val energy: BigInt, val env: BigInt) {
        fun envelope(): Long = when {
            env.fitsLong() -> env.toLong()
            env.signum() < 0 -> Long.MIN_VALUE
            else -> Long.MAX_VALUE
        }
    }

    private fun Block?.then(next: Block): Block =
        if (this == null) next else Block(energy + next.energy, maxOf(env + next.energy, next.env))

    private fun taskBlock(est: Long, taskEnergy: Long): Block {
        val e = bigIntOf(taskEnergy)
        return Block(e, bigIntOf(capacityL) * bigIntOf(est) + e)
    }

    private fun block(k: Int): Block = wide?.get(k) ?: Block(bigIntOf(energy[k]), bigIntOf(env[k]))

    private fun storeWide(k: Int, block: Block) {
        val blocks = wide ?: arrayOfNulls<Block>(treeSize).also { wide = it }
        blocks[k] = block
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
        if (activeL && activeR) {
            if (maxEst[l] > minEst[r]) return false
            minEst[k] = minEst[l]
            maxEst[k] = maxEst[r]
            combineBlocks(k, l, r)
        } else {
            val child = if (activeL) l else r
            minEst[k] = minEst[child]
            maxEst[k] = maxEst[child]
            energy[k] = energy[child]
            env[k] = env[child]
            wide?.let { it[k] = it[child] }
        }
        return true
    }

    private fun combineBlocks(k: Int, l: Int, r: Int) {
        if (wide?.get(l) == null && wide?.get(r) == null) {
            // The right energy is non-negative, so both additions have the same upper bound.
            val room = Long.MAX_VALUE - energy[r]
            if (energy[l] <= room && env[l] <= room) {
                energy[k] = energy[l] + energy[r]
                env[k] = maxOf(env[l] + energy[r], env[r])
                wide?.set(k, null)
                return
            }
        }
        storeWide(k, block(l).then(block(r)))
    }

    private fun rebuildInStartOrder() {
        val activeIds = IntArray(activeCount)
        var w = 0
        for (id in 0 until n) if (taskActive[id]) activeIds[w++] = id
        val sorted = argsortBy(activeCount, IntArray(activeCount), IntArray(activeCount)) { a, b ->
            taskEst[activeIds[a]].compareTo(taskEst[activeIds[b]])
        }
        wide = null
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
            setLeaf(leaf, taskEst[id], taskEnergyValues[id])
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
