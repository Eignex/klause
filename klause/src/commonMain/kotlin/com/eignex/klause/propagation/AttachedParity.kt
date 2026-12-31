package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.AffineXorSeed
import com.eignex.klause.factor.bool.GaussianXor
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.factor.bool.AffineXorPropagator
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// Per-session in-search GaussianXor component attached to a live PropagationState at a safe root.
// Fires alongside native or general clause propagation and explains deductions and conflicts with
// minimal assigned-support clauses over the original Boolean namespace.
internal class AttachedParity(val factor: GaussianXor) {
    internal val seed: AffineXorSeed = checkNotNull(factor.affineSeed) {
        "in-search GaussianXor requires an affine seed"
    }
    private val propagator = AffineXorPropagator(seed)
    private val cache = AffineXorPropagator.Cache(seed)

    val isValid: Boolean get() = cache.valid
    val needsDeduction: Boolean get() = cache.queriedRank != cache.rank

    fun hasWork(pinOrderSize: Int): Boolean = !cache.valid || cache.trailHead < pinOrderSize

    fun propagate(state: PropagationState, cancellation: ExecutionControl): IntArray? {
        if (cache.valid && cache.trailHead >= state.boolPinOrder.size) return null
        val previousCancellation = state.finiteWork.cancellation
        state.finiteWork.cancellation = cancellation
        state.currentFactor = -1
        state.currentLevel = state.levelToDecisionVar.size
        try {
            if (propagator.propagate(state, cache)) return null
            return recordConflict(state)
        } catch (_: FinitePropagationInterrupted) {
            state.runCancelled = true
            cache.valid = false
            return null
        } finally {
            state.finiteWork.cancellation = previousCancellation
            state.currentFactor = -1
        }
    }

    fun ingestAssigned(state: PropagationState, local: Int): IntArray? =
        if (propagator.ingestAssigned(state, cache, local)) null else recordConflict(state)

    fun propagateDirty(state: PropagationState): IntArray? =
        if (propagator.propagateDirty(state, cache)) null else recordConflict(state)

    fun invalidate() {
        cache.valid = false
    }

    fun onBoolUnassigned(variable: Int) {
        val local = seed.localIndex(variable)
        if (local >= 0 && seed.localCoordinates[local] != Int.MIN_VALUE) cache.valid = false
    }

    fun onTrailTruncated(pinOrderSize: Int) {
        if (cache.trailHead > pinOrderSize) cache.trailHead = pinOrderSize
    }

    private fun recordConflict(state: PropagationState): IntArray {
        val reason = cache.conflict
        state.nativeConflictClause = -1
        state.nativeConflictReason = reason
        val levels = conflictLevelsOf(state, reason)
        state.conflictLevels = levels
        return levels
    }

    private fun conflictLevelsOf(state: PropagationState, reason: IntArray?): IntArray {
        if (reason == null || reason.isEmpty()) return emptyIntArray()
        return state.distinctLevels(reason.size) { state.booleanReasons.levelAt(Lit.variable(reason[it])) }
    }
}

// Routes Boolean trail assignments and retractions only to the attached parity systems containing
// each variable. When a single system is attached, delegates directly to it with no routing index.
internal class AttachedParities(
    parities: List<GaussianXor>,
    initialPinOrderSize: Int,
) {
    private val systems = Array(parities.size) { AttachedParity(parities[it]) }
    private val single: AttachedParity? = if (systems.size == 1) systems[0] else null
    private val routing: ParityRoutingIndex? = if (systems.size > 1) ParityRoutingIndex.build(systems) else null

    // Shared trail cursor and dirty-system queue used when multiple parity systems are attached.
    private var trailHead: Int = initialPinOrderSize
    private val dirtySystems: IntArray = if (systems.size > 1) IntArray(systems.size) { it } else emptyIntArray()
    private val isDirty: BooleanArray = if (systems.size > 1) BooleanArray(systems.size) { true } else BooleanArray(0)
    private var dirtyCount: Int = if (systems.size > 1) systems.size else 0
    private var activeSystem: Int = -1

    init {
        require(parities.isNotEmpty())
    }

    val size: Int get() = systems.size

    fun hasWork(pinOrderSize: Int): Boolean {
        val one = single
        if (one != null) return one.hasWork(pinOrderSize)
        return dirtyCount > 0 || trailHead < pinOrderSize
    }

    fun onBoolUnassigned(variable: Int) {
        val one = single
        if (one != null) {
            one.onBoolUnassigned(variable)
            return
        }
        val router = routing ?: return
        val slot = router.slotOf(variable)
        if (slot < 0) return
        val start = router.varOffsets[slot]
        val end = router.varOffsets[slot + 1]
        for (k in start until end) {
            val s = router.postingSystem[k]
            systems[s].invalidate()
            markDirty(s)
        }
    }

    fun onTrailTruncated(pinOrderSize: Int) {
        val one = single
        if (one != null) {
            one.onTrailTruncated(pinOrderSize)
            return
        }
        if (trailHead > pinOrderSize) trailHead = pinOrderSize
    }

    fun propagate(state: PropagationState, cancellation: ExecutionControl): IntArray? {
        val one = single
        if (one != null) return one.propagate(state, cancellation)
        val router = routing ?: return null
        if (dirtyCount == 0 && trailHead >= state.boolPinOrder.size) return null

        val previousCancellation = state.finiteWork.cancellation
        state.finiteWork.cancellation = cancellation
        state.currentFactor = -1
        state.currentLevel = state.levelToDecisionVar.size
        state.finiteWork.begin()
        activeSystem = -1
        try {
            state.finiteWork.checkNow()
            routeTrailSuffix(state, router)?.let { return it }
            return drainDirty(state)
        } catch (_: FinitePropagationInterrupted) {
            state.runCancelled = true
            val interrupted = activeSystem
            if (interrupted >= 0) {
                systems[interrupted].invalidate()
                markDirty(interrupted)
            }
            return null
        } finally {
            activeSystem = -1
            state.finiteWork.cancellation = previousCancellation
            state.currentFactor = -1
        }
    }

    private fun routeTrailSuffix(state: PropagationState, router: ParityRoutingIndex): IntArray? {
        val trail = state.boolPinOrder
        while (trailHead < trail.size) {
            state.checkFiniteWork()
            val slot = router.slotOf(trail[trailHead])
            if (slot >= 0) {
                ingestSlot(state, router, slot)?.let { return it }
            }
            trailHead++
        }
        return null
    }

    private fun ingestSlot(state: PropagationState, router: ParityRoutingIndex, slot: Int): IntArray? {
        val start = router.varOffsets[slot]
        val end = router.varOffsets[slot + 1]
        for (k in start until end) {
            val s = router.postingSystem[k]
            val parity = systems[s]
            if (!parity.isValid) continue
            activeSystem = s
            val conflict = parity.ingestAssigned(state, router.postingLocal[k])
            activeSystem = -1
            if (conflict != null) return conflict
            if (parity.needsDeduction) markDirty(s)
        }
        return null
    }

    private fun drainDirty(state: PropagationState): IntArray? {
        if (dirtyCount > 1) dirtySystems.sort(0, dirtyCount)
        var index = 0
        while (index < dirtyCount) {
            val s = dirtySystems[index]
            activeSystem = s
            val conflict = try {
                systems[s].propagateDirty(state)
            } catch (interrupted: FinitePropagationInterrupted) {
                compactDirtyFrom(index)
                throw interrupted
            }
            activeSystem = -1
            if (conflict != null) {
                compactDirtyFrom(index)
                return conflict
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

    companion object {
        fun build(systems: Array<AttachedParity>): ParityRoutingIndex {
            var totalPostings = 0
            var maxVar = -1
            for (s in systems.indices) {
                val seed = systems[s].seed
                val coords = seed.localCoordinates
                val vars = seed.variables
                for (local in vars.indices) {
                    if (coords[local] == Int.MIN_VALUE) continue
                    totalPostings++
                    val v = vars[local]
                    if (v > maxVar) maxVar = v
                }
            }
            if (totalPostings == 0) {
                return ParityRoutingIndex(0, null, emptyIntArray(), emptyIntArray(), emptyIntArray())
            }
            val dense = maxVar.toLong() <=
                totalPostings.toLong() * PARITY_ROUTING_DENSE_FACTOR + PARITY_ROUTING_DENSE_SLACK
            return if (dense) buildDense(systems, totalPostings, maxVar) else buildSparse(systems, totalPostings)
        }

        private fun buildDense(
            systems: Array<AttachedParity>,
            totalPostings: Int,
            maxVar: Int,
        ): ParityRoutingIndex {
            val offsets = IntArray(maxVar + 2)
            for (s in systems.indices) {
                val seed = systems[s].seed
                val coords = seed.localCoordinates
                val vars = seed.variables
                for (local in vars.indices) {
                    if (coords[local] != Int.MIN_VALUE) offsets[vars[local] + 1]++
                }
            }
            for (v in 1 until offsets.size) offsets[v] += offsets[v - 1]
            val postSys = IntArray(totalPostings)
            val postLoc = IntArray(totalPostings)
            for (s in systems.indices) {
                val seed = systems[s].seed
                val coords = seed.localCoordinates
                val vars = seed.variables
                for (local in vars.indices) {
                    if (coords[local] == Int.MIN_VALUE) continue
                    val pos = offsets[vars[local]]++
                    postSys[pos] = s
                    postLoc[pos] = local
                }
            }
            for (v in maxVar downTo 1) offsets[v] = offsets[v - 1]
            offsets[0] = 0
            return ParityRoutingIndex(maxVar + 1, null, offsets, postSys, postLoc)
        }

        private fun buildSparse(systems: Array<AttachedParity>, totalPostings: Int): ParityRoutingIndex {
            val map = MutableIntIntMap(totalPostings * 2)
            val counts = IntArrayList()
            for (s in systems.indices) {
                val seed = systems[s].seed
                val coords = seed.localCoordinates
                val vars = seed.variables
                for (local in vars.indices) {
                    if (coords[local] == Int.MIN_VALUE) continue
                    val v = vars[local]
                    val id = map.getOrDefault(v, -1)
                    if (id < 0) {
                        map.put(v, counts.size)
                        counts.add(1)
                    } else {
                        counts[id] = counts[id] + 1
                    }
                }
            }
            val distinct = counts.size
            val offsets = IntArray(distinct + 1)
            for (id in 0 until distinct) offsets[id + 1] = offsets[id] + counts[id]
            val postSys = IntArray(totalPostings)
            val postLoc = IntArray(totalPostings)
            for (s in systems.indices) {
                val seed = systems[s].seed
                val coords = seed.localCoordinates
                val vars = seed.variables
                for (local in vars.indices) {
                    if (coords[local] == Int.MIN_VALUE) continue
                    val id = map.getOrDefault(vars[local], -1)
                    val pos = offsets[id]++
                    postSys[pos] = s
                    postLoc[pos] = local
                }
            }
            for (id in distinct - 1 downTo 1) offsets[id] = offsets[id - 1]
            offsets[0] = 0
            return ParityRoutingIndex(0, map, offsets, postSys, postLoc)
        }
    }
}
