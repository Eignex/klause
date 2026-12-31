package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.AffineXorSeed
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.factor.bool.AffineXorPropagator
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// Routes Boolean trail assignments and retractions only to the attached parity systems containing
// each variable. When a single system is attached, skips building the CSR routing index.
internal class AttachedParities(
    parities: List<GaussianXor>,
    initialPinOrderSize: Int,
) {
    private class ParitySystem(factor: GaussianXor) {
        val seed: AffineXorSeed = checkNotNull(factor.affineSeed) {
            "in-search GaussianXor requires an affine seed"
        }
        val propagator = AffineXorPropagator(seed)
        val cache = AffineXorPropagator.Cache(seed)
    }

    private val systems = Array(parities.size) { ParitySystem(parities[it]) }
    private val routing: ParityRoutingIndex? = if (systems.size > 1) buildRoutingIndex(systems) else null
    private var trailHead: Int = initialPinOrderSize
    private val dirtySystems: IntArray = if (systems.size > 1) IntArray(systems.size) { it } else emptyIntArray()
    private val isDirty: BooleanArray = if (systems.size > 1) BooleanArray(systems.size) { true } else BooleanArray(0)
    private var dirtyCount: Int = systems.size
    private var activeSystem: Int = -1

    init {
        require(parities.isNotEmpty())
    }

    val size: Int get() = systems.size

    fun hasWork(pinOrderSize: Int): Boolean = dirtyCount > 0 || trailHead < pinOrderSize

    fun onBoolUnassigned(variable: Int) {
        val router = routing
        if (router == null) {
            val seed = systems[0].seed
            val local = seed.localIndex(variable)
            if (local >= 0 && seed.localCoordinates[local] != Int.MIN_VALUE) {
                systems[0].cache.valid = false
                dirtyCount = 1
            }
            return
        }
        val slot = router.slotOf(variable)
        if (slot < 0) return
        for (k in router.varOffsets[slot] until router.varOffsets[slot + 1]) {
            val s = router.postingSystem[k]
            systems[s].cache.valid = false
            markDirty(s)
        }
    }

    fun onTrailTruncated(pinOrderSize: Int) {
        if (trailHead > pinOrderSize) trailHead = pinOrderSize
    }

    fun propagate(state: PropagationState, cancellation: ExecutionControl): IntArray? {
        if (!hasWork(state.boolPinOrder.size)) return null
        val previousCancellation = state.finiteWork.cancellation
        state.finiteWork.cancellation = cancellation
        state.currentFactor = -1
        state.currentLevel = state.levelToDecisionVar.size
        state.finiteWork.begin()
        activeSystem = -1
        try {
            state.finiteWork.checkNow()
            val router = routing
            if (router == null) return propagateSingle(state)
            routeTrailSuffix(state, router)?.let { return it }
            return drainDirty(state)
        } catch (_: FinitePropagationInterrupted) {
            state.runCancelled = true
            val interrupted = activeSystem
            if (interrupted >= 0) {
                systems[interrupted].cache.valid = false
                if (routing == null) dirtyCount = 1 else markDirty(interrupted)
            }
            return null
        } finally {
            activeSystem = -1
            state.finiteWork.cancellation = previousCancellation
            state.currentFactor = -1
        }
    }

    private fun propagateSingle(state: PropagationState): IntArray? {
        val s0 = systems[0]
        val trail = state.boolPinOrder
        if (!s0.cache.valid) {
            trailHead = trail.size
        } else {
            while (trailHead < trail.size) {
                state.checkFiniteWork()
                val local = s0.seed.localIndex(trail[trailHead])
                if (local >= 0) {
                    ingestOne(state, 0, local)?.let { return it }
                }
                trailHead++
            }
        }
        if (dirtyCount > 0) {
            activeSystem = 0
            val ok = s0.propagator.propagateDirty(state, s0.cache)
            activeSystem = -1
            if (!ok) return recordConflict(state, s0.cache.conflict)
            dirtyCount = 0
            trailHead = trail.size
        }
        return null
    }

    private fun routeTrailSuffix(state: PropagationState, router: ParityRoutingIndex): IntArray? {
        val trail = state.boolPinOrder
        while (trailHead < trail.size) {
            state.checkFiniteWork()
            val slot = router.slotOf(trail[trailHead])
            if (slot >= 0) {
                for (k in router.varOffsets[slot] until router.varOffsets[slot + 1]) {
                    val s = router.postingSystem[k]
                    if (systems[s].cache.valid) {
                        ingestOne(state, s, router.postingLocal[k])?.let { return it }
                    }
                }
            }
            trailHead++
        }
        return null
    }

    private fun ingestOne(state: PropagationState, s: Int, local: Int): IntArray? {
        val parity = systems[s]
        activeSystem = s
        val ok = parity.propagator.ingestAssigned(state, parity.cache, local)
        activeSystem = -1
        if (!ok) return recordConflict(state, parity.cache.conflict)
        if (parity.cache.queriedRank != parity.cache.rank) {
            if (routing == null) dirtyCount = 1 else markDirty(s)
        }
        return null
    }

    private fun drainDirty(state: PropagationState): IntArray? {
        if (dirtyCount > 1) dirtySystems.sort(0, dirtyCount)
        var index = 0
        while (index < dirtyCount) {
            val s = dirtySystems[index]
            activeSystem = s
            val ok = try {
                systems[s].propagator.propagateDirty(state, systems[s].cache)
            } catch (interrupted: FinitePropagationInterrupted) {
                compactDirtyFrom(index)
                throw interrupted
            }
            activeSystem = -1
            if (!ok) {
                compactDirtyFrom(index)
                return recordConflict(state, systems[s].cache.conflict)
            }
            isDirty[s] = false
            index++
        }
        dirtyCount = 0
        return null
    }

    private fun markDirty(system: Int) {
        if (!isDirty[system]) {
            isDirty[system] = true
            dirtySystems[dirtyCount++] = system
        }
    }

    private fun compactDirtyFrom(start: Int) {
        val remaining = dirtyCount - start
        if (start > 0 && remaining > 0) {
            dirtySystems.copyInto(dirtySystems, destinationOffset = 0, startIndex = start, endIndex = dirtyCount)
        }
        dirtyCount = remaining
    }

    private fun recordConflict(state: PropagationState, reason: IntArray?): IntArray {
        state.nativeConflictClause = -1
        state.nativeConflictReason = reason
        val levels = if (reason == null || reason.isEmpty()) {
            emptyIntArray()
        } else {
            state.distinctLevels(reason.size) { state.booleanReasons.levelAt(Lit.variable(reason[it])) }
        }
        state.conflictLevels = levels
        return levels
    }

    private inline fun forEachActiveVar(systems: Array<ParitySystem>, action: (Int, Int, Int) -> Unit) {
        for (s in systems.indices) {
            val seed = systems[s].seed
            val coords = seed.localCoordinates
            val vars = seed.variables
            for (local in vars.indices) if (coords[local] != Int.MIN_VALUE) action(s, local, vars[local])
        }
    }

    private fun buildRoutingIndex(systems: Array<ParitySystem>): ParityRoutingIndex {
        var totalPostings = 0
        var maxVar = -1
        forEachActiveVar(systems) { _, _, v ->
            totalPostings++
            if (v > maxVar) maxVar = v
        }
        if (totalPostings == 0) {
            return ParityRoutingIndex(0, null, emptyIntArray(), emptyIntArray(), emptyIntArray())
        }
        val dense = maxVar.toLong() <=
            totalPostings.toLong() * PARITY_ROUTING_DENSE_FACTOR + PARITY_ROUTING_DENSE_SLACK
        val sparse: MutableIntIntMap?
        val offsets: IntArray
        if (dense) {
            sparse = null
            offsets = IntArray(maxVar + 2)
            forEachActiveVar(systems) { _, _, v -> offsets[v + 1]++ }
        } else {
            sparse = MutableIntIntMap(totalPostings * 2)
            val counts = IntArrayList()
            forEachActiveVar(systems) { _, _, v ->
                val id = sparse.getOrDefault(v, -1)
                if (id < 0) {
                    sparse.put(v, counts.size)
                    counts.add(1)
                } else {
                    counts[id] = counts[id] + 1
                }
            }
            offsets = IntArray(counts.size + 1)
            for (id in 0 until counts.size) offsets[id + 1] = counts[id]
        }
        for (i in 1 until offsets.size) offsets[i] += offsets[i - 1]
        val postSys = IntArray(totalPostings)
        val postLoc = IntArray(totalPostings)
        forEachActiveVar(systems) { s, local, v ->
            val pos = offsets[sparse?.getOrDefault(v, -1) ?: v]++
            postSys[pos] = s
            postLoc[pos] = local
        }
        for (i in offsets.size - 2 downTo 1) offsets[i] = offsets[i - 1]
        offsets[0] = 0
        return ParityRoutingIndex(if (dense) maxVar + 1 else 0, sparse, offsets, postSys, postLoc)
    }
}

// Compact CSR posting index from Boolean variable id to `(systemIndex, localIndex)` pairs.
private class ParityRoutingIndex(
    private val denseLimit: Int,
    private val sparseVarId: MutableIntIntMap?,
    val varOffsets: IntArray,
    val postingSystem: IntArray,
    val postingLocal: IntArray,
) {
    fun slotOf(variable: Int): Int {
        val sparse = sparseVarId
        if (sparse != null) return sparse.getOrDefault(variable, -1)
        return if (variable in 0 until denseLimit) variable else -1
    }
}
