package com.eignex.klause.propagation

import com.eignex.klause.util.work.paused
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList

internal class PropagationQueue private constructor(
    private val entries: IntArrayDeque,
    private var stamps: IntArray,
    private val rootQueued: DynamicBits?,
    private val splitStamps: Boolean,
) {
    // At a one-shot Boolean root the initial FIFO prefix is contiguous. Only subsequent wakes need queue slots.
    private var rootInitialNext = 0
    private var rootInitialEnd = 0
    private val rootInitialPending: Boolean get() = rootInitialNext < rootInitialEnd

    val pending: Boolean get() = rootInitialPending || entries.isNotEmpty()
    val size: Int get() = entries.size

    private var appendedStamps = emptyIntArray()
    private var generation: Int = 0
    var schedule: PropagationSchedule? = null

    // Set by [remove]: true when the dequeued factor was woken by a variable at the current decision level, so its
    // effective level is guaranteed to equal the current decision count without scanning all of its variables.
    var lastRemovedAtCurrentLevel: Boolean = false
        private set

    fun begin(factorCount: Int) {
        val queued = rootQueued
        if (queued == null) {
            beginStamps(factorCount)
        } else {
            queued.clear()
            queued.resize(factorCount)
            rootInitialNext = 0
            rootInitialEnd = 0
        }
        entries.clear()
        lastRemovedAtCurrentLevel = false
        schedule?.begin()
    }

    private fun beginStamps(factorCount: Int) {
        if (stamps.size < factorCount) {
            if (splitStamps) {
                val additional = factorCount - stamps.size
                if (additional > appendedStamps.size) {
                    // This fixpoint starts a new generation, so the appended stamps need no copy.
                    val grown = nextStampCapacity(appendedStamps.size, additional)
                    appendedStamps = IntArray(maxOf(8, additional, grown))
                }
            } else {
                var n = stamps.size
                while (n < factorCount) n = nextStampCapacity(n, factorCount)
                stamps = stamps.copyOf(n)
            }
        }
        if (generation >= Int.MAX_VALUE - 2) {
            stamps.fill(0)
            appendedStamps.fill(0)
            generation = 0
        }
        generation += 2
    }

    private fun stampAt(fid: Int): Int =
        if (fid < stamps.size) stamps[fid] else appendedStamps[fid - stamps.size]

    private fun setStamp(fid: Int, generation: Int) {
        if (fid < stamps.size) stamps[fid] = generation
        else appendedStamps[fid - stamps.size] = generation
    }

    fun contains(fid: Int): Boolean {
        val queued = rootQueued ?: return stampAt(fid) >= generation
        return (fid >= rootInitialNext && fid < rootInitialEnd) || queued[fid]
    }

    fun enqueue(fid: Int, atCurrentLevel: Boolean = false) {
        val queued = rootQueued
        if (queued == null) {
            val target = if (atCurrentLevel) generation + 1 else generation
            val current = stampAt(fid)
            if (current >= generation) {
                if (target > current) setStamp(fid, target)
                return
            }
            setStamp(fid, target)
            entries.addLast(fid)
            return
        }
        if (contains(fid)) return
        queued.set(fid)
        entries.addLast(fid)
    }

    fun seedPrefix(baseCount: Int): Int {
        if (rootQueued != null && schedule == null) rootInitialEnd = baseCount
        return rootInitialEnd
    }

    inline fun remove(charge: (Long) -> Unit, crossinline family: (Int) -> FactorFamily): Int {
        if (rootInitialPending) {
            lastRemovedAtCurrentLevel = false
            return rootInitialNext++
        }
        val policy = schedule
        val fid = if (policy == null) entries.removeFirst() else {
            val selected = policy.remove(entries) { family(it) }
            charge(policy.selectionWork)
            selected
        }
        val queued = rootQueued
        if (queued == null) {
            lastRemovedAtCurrentLevel = stampAt(fid) == generation + 1
            setStamp(fid, generation - 1)
        } else {
            lastRemovedAtCurrentLevel = false
            queued.clear(fid)
        }
        return fid
    }

    inline fun drainExplicit(action: (Int) -> Unit) {
        rootInitialNext = rootInitialEnd
        while (entries.isNotEmpty()) action(entries.removeFirst())
    }

    fun remap(remap: IntArray, refBase: Int) {
        entries.remapFactors(remap, refBase)
    }

    companion object {
        fun nextStampCapacity(current: Int, required: Int): Int =
            if (current > Int.MAX_VALUE / 2) required else current * 2

        fun create(projection: PropagationProblem, native: Boolean, compactRoot: Boolean): PropagationQueue =
            build(projection, native, compactRoot, staged = false) {}

        suspend fun <T> SequenceScope<T?>.prepareQueue(projection: PropagationProblem): PropagationQueue =
            paused(build(projection, native = false, compactRoot = false, staged = true) { yield(null) })

        private inline fun build(
            projection: PropagationProblem,
            native: Boolean,
            compactRoot: Boolean,
            staged: Boolean,
            checkpoint: () -> Unit,
        ): PropagationQueue {
            val problem = projection.problem
            val small = !staged && (native || compactRoot)
            // Mixed base clauses run on the native trail, but stamps still address every source ID.
            val queue = propagationDeque(problem.numFactors, small || (staged && projection.mixedClauseWatches))
            checkpoint()
            val stamps = IntArray(if (small) 8 else problem.numFactors.coerceAtLeast(8))
            return PropagationQueue(
                queue, stamps, if (compactRoot) DynamicBits(problem.numFactors) else null,
                splitStamps = staged && !native && problem.numIntVars == 0 && problem.numRealVars == 0,
            )
        }
    }
}

internal fun propagationDeque(size: Int, compact: Boolean = false): IntArrayDeque =
    IntArrayDeque(initialCapacity = if (compact) 8 else size.coerceAtLeast(8))

internal fun IntArrayDeque.remapFactors(remap: IntArray, refBase: Int) {
    if (isEmpty()) return
    val drained = IntArrayList(size)
    while (isNotEmpty()) drained.add(removeFirst())
    for (i in 0 until drained.size) {
        val fid = remappedFactor(drained[i], remap, refBase)
        if (fid >= 0) addLast(fid)
    }
}
