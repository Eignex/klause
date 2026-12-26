package com.eignex.klause.factor.symmetry

import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// At every search node enforces the lex-leader predicate `V ≤lex σ(V)` for each generator. The lex-minimum of
// every orbit satisfies it for every group element, so each predicate is a sound symmetry break and at least one
// representative per orbit survives.
//
// Generators are kind-preserving, so each lex position compares a variable against its image of the same kind.
// The filtering is the `α`/`β` lex rule (α = first undecided position, β = start of the forced `≥` suffix) of
// Frisch, Hnich, Kiziltan, Miguel and Walsh, "Propagation algorithms for lexicographic ordering constraints",
// Artificial Intelligence 170(10), 2006, https://doi.org/10.1016/j.artint.2006.03.002, generalised over typed
// positions: a Boolean reads as the domain `[0,1]`, so a bound tightening at a Boolean position is a pin.
@Suppress("TooManyFunctions")
internal class SymmetryPropagator(
    private val generators: List<Generator>,
    private val unified: List<IntArray>,
    private val nInt: Int,
    private val supportOrder: IntArray,
) : Propagator {

    // Position k compares leftVar(k) against its image rightVar(k), both Boolean when isBool(k).
    class Generator(val leftVar: IntArray, val rightVar: IntArray, val isBool: BooleanArray)

    private class PermKey(private val images: IntArray) {
        override fun hashCode(): Int = images.contentHashCode()

        override fun equals(other: Any?): Boolean =
            this === other || (other is PermKey && images.contentEquals(other.images))
    }

    private class OrbitCache(
        state: PropagationState,
        unified: List<IntArray>,
        supportOrder: IntArray,
    ) {
        val chain = SymmetryStabilizerChain(unified, supportOrder)

        // Resumable single-pass sweep state across `depth = 0 until m`.
        var depth = 0
        var stage = SWEEP_INIT
        var initIdx = 0
        var cursorIdx = 0
        var innerIdx = 0
        var filterReadIdx = 0
        var filterWriteIdx = 0
        var seedGenIdx = 0
        var seedOrbitIdx = 1

        // Permutations passing `0 until depth`: for each `i`, `activeMaxFixedImg(i)` is the largest image of a fixed
        // prefix position `< depth` (or `-1` if none). Entries with `activeMaxFixedImg(i) < depth` generate a
        // prefix-preserving subgroup `K_depth`; remaining entries lie in `A_depth \ K_depth`.
        val activePerms = ArrayList<IntArray>()
        val activeMaxFixedImg = IntArrayList()
        val seenActive = HashSet<PermKey>()

        // Dynamic subgroup Schreier tree for `Orb_{<K_depth ∪ H_depth>}(depth)`.
        val dynSubgroupGens = ArrayList<IntArray>()
        val aOnlyIndices = IntArrayList()
        val dynOrbit = IntArrayList()
        val dynParentSlot = IntArrayList()
        val dynEdgeGen = IntArrayList()
        val dynSlotOf = MutableIntIntMap()
        var dynBfsSlot = 0
        var dynBfsGen = 0

        var pendingExtend: SymmetryStabilizerChain.PendingExtend? = null
        private val ticket = RevInt(state, 0)
        private var lastTicket = 0
        private var paused = false
        var parkedLo: LongArray? = null
        var parkedHi: LongArray? = null

        val parked: Boolean get() = paused && ticket.value == lastTicket

        fun park(loSnapshot: LongArray, hiSnapshot: LongArray) {
            parkedLo = loSnapshot
            parkedHi = hiSnapshot
            if (parked) return
            // Undo invalidates a suspended fire without retaining its scratch in the undo log.
            ticket.set(++lastTicket)
            paused = true
        }

        fun resetTraversal() {
            depth = 0
            stage = SWEEP_INIT
            initIdx = 0
            cursorIdx = 0
            innerIdx = 0
            filterReadIdx = 0
            filterWriteIdx = 0
            seedGenIdx = 0
            seedOrbitIdx = 1
            activePerms.clear()
            activeMaxFixedImg.clear()
            seenActive.clear()
            dynSubgroupGens.clear()
            aOnlyIndices.clear()
            dynOrbit.clear()
            dynParentSlot.clear()
            dynEdgeGen.clear()
            dynSlotOf.clear()
            dynBfsSlot = 0
            dynBfsGen = 0
            pendingExtend = null
            paused = false
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        val cache = (state.refPayload[factorId] as? OrbitCache)
        val resuming = cache != null && cache.parked && parkedBoundsMatch(state, cache)
        if (!resuming) {
            for (g in generators) if (!propagateLexLeader(state, g)) return false
        }
        return orbitalFix(state, factorId, resuming)
    }

    // Dynamic orbital fixing along the active branch trail in a single polynomial sweep over `supportOrder`:
    // at every depth `d`, enforces `x_d ≤ x_j` over both the static pointwise-stabiliser orbit `Orb_{H_d}(d)` and
    // the dynamic prefix-preserving subgroup orbit `Orb_{<K_d ∪ H_d>}(d)` extended by active trail elements
    // `A_d \ K_d`. Permutations are materialised only when a bound actually tightens or conflicts, or when a
    // Schreier path steps outside a fixed value and returns to it. Work is charged to `state.checkFiniteWork()`
    // and resumes across interruptions whenever no support bound changed while parked. After Margot, "Exploiting
    // orbits in symmetric ILP", Math. Program. 98, 2003, https://doi.org/10.1007/s10107-003-0394-6.
    @Suppress("ReturnCount")
    private fun orbitalFix(state: PropagationState, factorId: Int, resuming: Boolean): Boolean {
        if (unified.isEmpty() || supportOrder.isEmpty()) return true
        val cache = (state.refPayload[factorId] as? OrbitCache)
            ?: OrbitCache(state, unified, supportOrder).also { state.refPayload[factorId] = it }
        if (!resuming) {
            cache.resetTraversal()
            if (isMonotoneFixed(state)) return true
        }
        return try {
            val feasible = runOrbitalSweep(state, cache)
            cache.resetTraversal()
            feasible
        } catch (interrupted: FinitePropagationInterrupted) {
            snapshotAndPark(state, cache)
            throw interrupted
        }
    }

    private fun snapshotAndPark(state: PropagationState, cache: OrbitCache) {
        val m = supportOrder.size
        val loSnap = cache.parkedLo ?: LongArray(m)
        val hiSnap = cache.parkedHi ?: LongArray(m)
        for (i in 0 until m) {
            val u = supportOrder[i]
            val isBool = u >= nInt
            val v = if (isBool) u - nInt else u
            loSnap[i] = lo(state, v, isBool)
            hiSnap[i] = hi(state, v, isBool)
        }
        cache.park(loSnap, hiSnap)
    }

    private fun parkedBoundsMatch(state: PropagationState, cache: OrbitCache): Boolean {
        val loSnap = cache.parkedLo ?: return false
        val hiSnap = cache.parkedHi ?: return false
        for (i in supportOrder.indices) {
            val u = supportOrder[i]
            val isBool = u >= nInt
            val v = if (isBool) u - nInt else u
            if (lo(state, v, isBool) != loSnap[i] || hi(state, v, isBool) != hiSnap[i]) return false
        }
        return true
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun runOrbitalSweep(state: PropagationState, cache: OrbitCache): Boolean {
        while (cache.stage != SWEEP_DONE) {
            val ok = when (cache.stage) {
                SWEEP_INIT -> stepSweepInit(state, cache)
                SWEEP_LEVEL -> stepSweepLevel(state, cache)
                SWEEP_STATIC_TIGHTEN -> stepStaticTighten(state, cache)
                SWEEP_DYN_SETUP -> stepDynSetup(state, cache)
                SWEEP_DYN_BFS -> stepDynBfs(state, cache)
                SWEEP_DYN_TIGHTEN_K -> stepDynTightenK(state, cache)
                SWEEP_DYN_TIGHTEN_A -> stepDynTightenA(state, cache)
                SWEEP_FILTER_ACTIVE -> stepFilterActive(state, cache)
                SWEEP_SEED_GENS -> stepSeedGens(state, cache)
                SWEEP_SEED_ORBIT -> stepSeedOrbit(state, cache)
                else -> true
            }
            if (!ok) return false
        }
        return true
    }

    private fun stepSweepInit(state: PropagationState, cache: OrbitCache): Boolean {
        val seeds = cache.chain.seedGenerators(state)
        while (cache.initIdx < seeds.size) {
            state.checkFiniteWork()
            addActivePerm(cache, seeds[cache.initIdx], -1)
            cache.initIdx++
        }
        cache.depth = 0
        cache.stage = SWEEP_LEVEL
        return true
    }

    private fun stepSweepLevel(state: PropagationState, cache: OrbitCache): Boolean {
        val depth = cache.depth
        if (depth >= supportOrder.size || (depth >= cache.chain.emptyFrom && cache.activePerms.isEmpty())) {
            cache.stage = SWEEP_DONE
            return true
        }
        if (depth < cache.chain.emptyFrom) cache.chain.level(state, depth)
        cache.cursorIdx = 0
        cache.stage = SWEEP_STATIC_TIGHTEN
        return true
    }

    private fun stepStaticTighten(state: PropagationState, cache: OrbitCache): Boolean {
        val depth = cache.depth
        if (depth < cache.chain.emptyFrom) {
            val level = cache.chain.level(state, depth)
            val orbit = level.orbit
            val kUnified = supportOrder[depth]
            val kBool = kUnified >= nInt
            val kVar = if (kBool) kUnified - nInt else kUnified
            while (cache.cursorIdx < orbit.size) {
                state.checkFiniteWork()
                val jCompact = orbit[cache.cursorIdx]
                if (jCompact != depth && !tightenPair(state, kVar, kBool, jCompact, null)) return false
                cache.cursorIdx++
            }
        }
        if (depth == 0 || cache.activePerms.isEmpty()) {
            beginAdvanceDepth(cache)
        } else {
            cache.cursorIdx = 0
            cache.innerIdx = 0
            cache.dynSubgroupGens.clear()
            cache.aOnlyIndices.clear()
            cache.stage = SWEEP_DYN_SETUP
        }
        return true
    }

    private fun stepDynSetup(state: PropagationState, cache: OrbitCache): Boolean {
        val depth = cache.depth
        while (cache.cursorIdx < cache.activePerms.size) {
            state.checkFiniteWork()
            val idx = cache.cursorIdx
            if (cache.activeMaxFixedImg[idx] < depth) {
                cache.dynSubgroupGens.add(cache.activePerms[idx])
            } else {
                cache.aOnlyIndices.add(idx)
            }
            cache.cursorIdx++
        }
        if (depth < cache.chain.emptyFrom) {
            val levelGens = cache.chain.level(state, depth).gens
            while (cache.innerIdx < levelGens.size) {
                state.checkFiniteWork()
                cache.dynSubgroupGens.add(levelGens[cache.innerIdx++])
            }
        }
        cache.dynOrbit.clear()
        cache.dynParentSlot.clear()
        cache.dynEdgeGen.clear()
        cache.dynSlotOf.clear()
        cache.dynOrbit.add(depth)
        cache.dynParentSlot.add(-1)
        cache.dynEdgeGen.add(-1)
        cache.dynSlotOf.put(depth, 0)
        cache.dynBfsSlot = 0
        cache.dynBfsGen = 0
        cache.stage = SWEEP_DYN_BFS
        return true
    }

    private fun stepDynBfs(state: PropagationState, cache: OrbitCache): Boolean {
        val gens = cache.dynSubgroupGens
        while (cache.dynBfsSlot < cache.dynOrbit.size) {
            val gamma = cache.dynOrbit[cache.dynBfsSlot]
            while (cache.dynBfsGen < gens.size) {
                state.checkFiniteWork()
                val gIdx = cache.dynBfsGen
                val image = gens[gIdx][gamma]
                if (!cache.dynSlotOf.containsKey(image)) {
                    val slot = cache.dynOrbit.size
                    cache.dynOrbit.add(image)
                    cache.dynParentSlot.add(cache.dynBfsSlot)
                    cache.dynEdgeGen.add(gIdx)
                    cache.dynSlotOf.put(image, slot)
                }
                cache.dynBfsGen++
            }
            cache.dynBfsGen = 0
            cache.dynBfsSlot++
        }
        cache.cursorIdx = 1
        cache.stage = SWEEP_DYN_TIGHTEN_K
        return true
    }

    private fun stepDynTightenK(state: PropagationState, cache: OrbitCache): Boolean {
        val depth = cache.depth
        val kUnified = supportOrder[depth]
        val kBool = kUnified >= nInt
        val kVar = if (kBool) kUnified - nInt else kUnified
        while (cache.cursorIdx < cache.dynOrbit.size) {
            val slot = cache.cursorIdx
            val jCompact = cache.dynOrbit[slot]
            if (cache.pendingExtend == null) {
                state.checkFiniteWork()
                if (!canTightenPair(state, kVar, kBool, jCompact)) {
                    cache.cursorIdx++
                    continue
                }
            }
            val witness = materializeDynWitness(state, cache, slot, null)
            val prefix = prefixLits(state, witness, depth)
            if (!tightenPair(state, kVar, kBool, jCompact, prefix)) return false
            cache.cursorIdx++
        }
        if (cache.aOnlyIndices.isEmpty()) {
            beginAdvanceDepth(cache)
        } else {
            cache.cursorIdx = 0
            cache.innerIdx = 0
            cache.stage = SWEEP_DYN_TIGHTEN_A
        }
        return true
    }

    private fun stepDynTightenA(state: PropagationState, cache: OrbitCache): Boolean {
        val depth = cache.depth
        val kUnified = supportOrder[depth]
        val kBool = kUnified >= nInt
        val kVar = if (kBool) kUnified - nInt else kUnified
        while (cache.cursorIdx < cache.aOnlyIndices.size) {
            val g = cache.activePerms[cache.aOnlyIndices[cache.cursorIdx]]
            while (cache.innerIdx < cache.dynOrbit.size) {
                val slot = cache.innerIdx
                val jCompact = g[cache.dynOrbit[slot]]
                if (cache.pendingExtend == null) {
                    state.checkFiniteWork()
                    if (jCompact == depth || !canTightenPair(state, kVar, kBool, jCompact)) {
                        cache.innerIdx++
                        continue
                    }
                }
                val witness = if (slot == 0) g else materializeDynWitness(state, cache, slot, g)
                val prefix = prefixLits(state, witness, depth)
                if (!tightenPair(state, kVar, kBool, jCompact, prefix)) return false
                cache.innerIdx++
            }
            cache.innerIdx = 0
            cache.cursorIdx++
        }
        beginAdvanceDepth(cache)
        return true
    }

    private fun materializeDynWitness(
        state: PropagationState,
        cache: OrbitCache,
        slot: Int,
        postPerm: IntArray?,
    ): IntArray {
        val ext = cache.pendingExtend
            ?: SymmetryStabilizerChain.PendingExtend(slot, cache.chain.m).also { cache.pendingExtend = it }
        val built = cache.chain.advanceTreeProduct(
            state,
            cache.dynParentSlot,
            cache.dynEdgeGen,
            cache.dynSubgroupGens,
            postPerm,
            ext,
        )
        cache.pendingExtend = null
        return built
    }

    private fun beginAdvanceDepth(cache: OrbitCache) {
        if (cache.depth + 1 >= supportOrder.size) {
            cache.stage = SWEEP_DONE
            return
        }
        cache.filterReadIdx = 0
        cache.filterWriteIdx = 0
        cache.stage = SWEEP_FILTER_ACTIVE
    }

    private fun stepFilterActive(state: PropagationState, cache: OrbitCache): Boolean {
        val depth = cache.depth
        val kUnified = supportOrder[depth]
        val kBool = kUnified >= nInt
        val kVar = if (kBool) kUnified - nInt else kUnified
        val kLo = lo(state, kVar, kBool)
        val kFixed = kLo == hi(state, kVar, kBool)
        while (cache.filterReadIdx < cache.activePerms.size) {
            state.checkFiniteWork()
            val g = cache.activePerms[cache.filterReadIdx]
            val oldMax = cache.activeMaxFixedImg[cache.filterReadIdx]
            cache.filterReadIdx++
            val img = g[depth]
            val keep = if (!kFixed) img == depth else isFixedTo(state, img, kLo)
            if (keep) {
                val newMax = if (kFixed) maxOf(oldMax, img) else oldMax
                val w = cache.filterWriteIdx++
                cache.activePerms[w] = g
                cache.activeMaxFixedImg[w] = newMax
            } else {
                cache.seenActive.remove(PermKey(g))
            }
        }
        while (cache.activePerms.size > cache.filterWriteIdx) {
            cache.activePerms.removeAt(cache.activePerms.size - 1)
        }
        cache.activeMaxFixedImg.truncateTo(cache.filterWriteIdx)
        if (kFixed && depth < cache.chain.emptyFrom) {
            cache.seedGenIdx = 0
            cache.stage = SWEEP_SEED_GENS
        } else {
            cache.depth = depth + 1
            cache.stage = SWEEP_LEVEL
        }
        return true
    }

    private fun stepSeedGens(state: PropagationState, cache: OrbitCache): Boolean {
        val depth = cache.depth
        val kUnified = supportOrder[depth]
        val kBool = kUnified >= nInt
        val kVar = if (kBool) kUnified - nInt else kUnified
        val kLo = lo(state, kVar, kBool)
        val level = cache.chain.level(state, depth)
        val gens = level.gens
        while (cache.seedGenIdx < gens.size) {
            state.checkFiniteWork()
            val g = gens[cache.seedGenIdx++]
            val img = g[depth]
            if (img != depth && isFixedTo(state, img, kLo)) {
                addActivePerm(cache, g, img)
            }
        }
        cache.seedOrbitIdx = 1
        cache.stage = SWEEP_SEED_ORBIT
        return true
    }

    // Materialises a Schreier transversal element only when its tree path leaves the fixed value `kLo` and lands
    // back on `kLo` (e.g. a composed row-column swap whose individual factors violate `kLo`). Equal-value chains
    // are already generated by the prefix subgroup `K_depth`.
    private fun stepSeedOrbit(state: PropagationState, cache: OrbitCache): Boolean {
        val depth = cache.depth
        val kUnified = supportOrder[depth]
        val kBool = kUnified >= nInt
        val kVar = if (kBool) kUnified - nInt else kUnified
        val kLo = lo(state, kVar, kBool)
        val level = cache.chain.level(state, depth)
        while (cache.seedOrbitIdx < level.orbit.size) {
            val slot = cache.seedOrbitIdx
            val gamma = level.orbit[slot]
            if (cache.pendingExtend == null) {
                state.checkFiniteWork()
                val parent = level.parentSlot[slot]
                if (parent <= 0 || !isFixedTo(state, gamma, kLo) || isFixedTo(state, level.orbit[parent], kLo)) {
                    cache.seedOrbitIdx++
                    continue
                }
            }
            val ext = cache.pendingExtend
                ?: SymmetryStabilizerChain.PendingExtend(slot, cache.chain.m).also { cache.pendingExtend = it }
            val u = cache.chain.advanceTreeProduct(state, level.parentSlot, level.edgeGen, level.gens, null, ext)
            cache.pendingExtend = null
            addActivePerm(cache, u, gamma)
            cache.seedOrbitIdx++
        }
        cache.depth = depth + 1
        cache.stage = SWEEP_LEVEL
        return true
    }

    private fun addActivePerm(cache: OrbitCache, perm: IntArray, maxFixedImg: Int) {
        if (!cache.seenActive.add(PermKey(perm))) return
        cache.activePerms.add(perm)
        cache.activeMaxFixedImg.add(maxFixedImg)
    }

    private fun isFixedTo(state: PropagationState, compactIdx: Int, value: Long): Boolean {
        val unifiedIdx = supportOrder[compactIdx]
        val isBool = unifiedIdx >= nInt
        val v = if (isBool) unifiedIdx - nInt else unifiedIdx
        return lo(state, v, isBool) == value && hi(state, v, isBool) == value
    }

    private fun canTightenPair(state: PropagationState, kVar: Int, kBool: Boolean, jCompact: Int): Boolean {
        val jUnified = supportOrder[jCompact]
        val jBool = jUnified >= nInt
        val jVar = if (jBool) jUnified - nInt else jUnified
        return hi(state, jVar, jBool) < hi(state, kVar, kBool) || lo(state, kVar, kBool) > lo(state, jVar, jBool)
    }

    @Suppress("ReturnCount")
    private fun tightenPair(
        state: PropagationState,
        kVar: Int,
        kBool: Boolean,
        jCompact: Int,
        prefix: IntArray?,
    ): Boolean {
        val jUnified = supportOrder[jCompact]
        val jBool = jUnified >= nInt
        val jVar = if (jBool) jUnified - nInt else jUnified
        val jHi = hi(state, jVar, jBool)
        if (jHi < hi(state, kVar, kBool)) {
            if (!tightenHi(
                    state,
                    kVar,
                    kBool,
                    jHi,
                    orbitalBoundReason(state, prefix, jVar, jBool, upper = true),
                )
            ) {
                state.propagatorFailures[this] = orbitalConflictReason(state, prefix, kVar, kBool, jVar, jBool)
                return false
            }
        }
        val kLo = lo(state, kVar, kBool)
        if (kLo > lo(state, jVar, jBool)) {
            if (!tightenLo(
                    state,
                    jVar,
                    jBool,
                    kLo,
                    orbitalBoundReason(state, prefix, kVar, kBool, upper = false),
                )
            ) {
                state.propagatorFailures[this] = orbitalConflictReason(state, prefix, kVar, kBool, jVar, jBool)
                return false
            }
        }
        return true
    }

    // When every variable in `supportOrder` is fixed in non-decreasing order per kind, the assignment is already
    // the global lex-minimum of every kind-preserving permutation, so no tightening or conflict is possible.
    private fun isMonotoneFixed(state: PropagationState): Boolean {
        var hasInt = false
        var prevInt = 0L
        var hasBool = false
        var prevBool = 0L
        for (k in supportOrder) {
            val isBool = k >= nInt
            val v = if (isBool) k - nInt else k
            val vLo = lo(state, v, isBool)
            if (vLo != hi(state, v, isBool)) return false
            if (isBool) {
                if (hasBool && vLo < prevBool) return false
                prevBool = vLo
                hasBool = true
            } else {
                if (hasInt && vLo < prevInt) return false
                prevInt = vLo
                hasInt = true
            }
        }
        return true
    }

    // For each moved prefix position `p = supportOrder(r)` with `r < index`, `x_p >= val` and `x_{perm(p)} <= val`
    // together with `V ≤lex perm(V)` force `x_p == x_{perm(p)}` by induction over `r`.
    private fun prefixLits(state: PropagationState, perm: IntArray, index: Int): IntArray {
        val out = IntArrayList()
        for (r in 0 until index) {
            val imgCompact = perm[r]
            if (imgCompact == r) continue
            val p = supportOrder[r]
            val img = supportOrder[imgCompact]
            val pBool = p >= nInt
            val pVar = if (pBool) p - nInt else p
            val imgBool = img >= nInt
            val imgVar = if (imgBool) img - nInt else img
            addUnique(out, boundLit(state, pVar, pBool, upper = false))
            addUnique(out, boundLit(state, imgVar, imgBool, upper = true))
        }
        return if (out.isEmpty()) emptyIntArray() else out.toIntArray()
    }

    private fun addUnique(out: IntArrayList, lit: Int) {
        if (lit == Lit.NONE) return
        for (i in 0 until out.size) if (out[i] == lit) return
        out.add(lit)
    }

    private fun boundLit(state: PropagationState, v: Int, isBool: Boolean, upper: Boolean): Int = if (isBool) {
        val value = state.boolValues[v]
        when {
            upper && value == false -> Lit.make(v, true)
            !upper && value == true -> Lit.make(v, false)
            else -> Lit.NONE
        }
    } else {
        val d = state.intDomains[v]
        val root = state.rootDomains[v]
        when {
            upper && d.max < root.max -> Lit.make(state.atomVarLe(v, d.max), false)
            !upper && d.min > root.min -> Lit.make(state.atomVarGe(v, d.min), false)
            else -> Lit.NONE
        }
    }

    private fun orbitalBoundReason(
        state: PropagationState,
        prefix: IntArray?,
        v: Int,
        isBool: Boolean,
        upper: Boolean,
    ): IntArray? {
        val lit = boundLit(state, v, isBool, upper)
        if (prefix == null || prefix.isEmpty()) {
            return if (lit == Lit.NONE) null else intArrayOf(lit)
        }
        if (lit == Lit.NONE || prefix.contains(lit)) return prefix
        val combined = IntArray(prefix.size + 1)
        prefix.copyInto(combined)
        combined[prefix.size] = lit
        return combined
    }

    @Suppress("LongParameterList")
    private fun orbitalConflictReason(
        state: PropagationState,
        prefix: IntArray?,
        kVar: Int,
        kBool: Boolean,
        jVar: Int,
        jBool: Boolean,
    ): IntArray {
        val loLit = boundLit(state, kVar, kBool, upper = false)
        val hiLit = boundLit(state, jVar, jBool, upper = true)
        if (prefix == null || prefix.isEmpty()) {
            return when {
                loLit != Lit.NONE && hiLit != Lit.NONE -> intArrayOf(loLit, hiLit)
                loLit != Lit.NONE -> intArrayOf(loLit)
                hiLit != Lit.NONE -> intArrayOf(hiLit)
                else -> emptyIntArray()
            }
        }
        val out = IntArrayList(prefix.size + 2)
        for (lit in prefix) out.add(lit)
        addUnique(out, loLit)
        addUnique(out, hiLit)
        return out.toIntArray()
    }

    // Returns a recorded orbital-fixing contradiction when present, otherwise finds the generator whose
    // fixed-equal prefix forces `V >lex σ(V)` with no equal-tail rescue and cites the prefix and scanned suffix;
    // every surviving solution has `V ≤lex σ(V)`, so the clause is entailed.
    @Suppress("ReturnCount", "NestedBlockDepth")
    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        state.propagatorFailures[this]?.let { return it }
        for (g in generators) {
            val len = g.leftVar.size
            val a = skipFixedEqual(state, g, 0)
            if (a == len) continue
            if (hi(state, g.leftVar[a], g.isBool[a]) < lo(state, g.rightVar[a], g.isBool[a])) continue
            val i = firstExceeding(state, g, a)
            if (i < len && equalRunStart(state, g, a, i) == a) return reason(state, g, a, i, strictHere = true)
        }
        return null
    }

    // The first position from [from] whose sides are not pinned to a common value.
    private fun skipFixedEqual(state: PropagationState, g: Generator, from: Int): Int {
        var a = from
        while (a < g.leftVar.size) {
            val low = lo(state, g.leftVar[a], g.isBool[a])
            if (low != hi(state, g.leftVar[a], g.isBool[a]) || low != lo(state, g.rightVar[a], g.isBool[a]) ||
                low != hi(state, g.rightVar[a], g.isBool[a])
            ) {
                break
            }
            a++
        }
        return a
    }

    // The first position from [from] whose left side must exceed its right side, or the length when there is none.
    private fun firstExceeding(state: PropagationState, g: Generator, from: Int): Int {
        var i = from
        while (i < g.leftVar.size && lo(state, g.leftVar[i], g.isBool[i]) <= hi(state, g.rightVar[i], g.isBool[i])) i++
        return i
    }

    // The most significant position of the run before [end] in which no left side can be below its right side.
    private fun equalRunStart(state: PropagationState, g: Generator, from: Int, end: Int): Int {
        for (b in end - 1 downTo from) {
            if (lo(state, g.leftVar[b], g.isBool[b]) != hi(state, g.rightVar[b], g.isBool[b])) return b + 1
        }
        return from
    }

    private fun propagateLexLeader(state: PropagationState, g: Generator): Boolean {
        val len = g.leftVar.size
        var a = 0
        while (true) {
            a = skipFixedEqual(state, g, a)
            if (a == len) return true // whole sequence forced equal: V = σ(V) satisfies ≤lex
            if (hi(state, g.leftVar[a], g.isBool[a]) < lo(state, g.rightVar[a], g.isBool[a])) return true

            // β is the most significant index from which the suffix is forced x ≥ y.
            val i = firstExceeding(state, g, a)
            // Equal length, non-strict: without an exceeding position the tail may stay equal.
            val b = if (i == len) Int.MAX_VALUE else equalRunStart(state, g, a, i)
            if (b <= a) return false

            val strictHere = b == a + 1
            val laLo = lo(state, g.leftVar[a], g.isBool[a])
            val raHi = hi(state, g.rightVar[a], g.isBool[a])
            val newLeftHi = if (strictHere) raHi - 1 else raHi
            val newRightLo = if (strictHere) laLo + 1 else laLo
            val ant = reason(state, g, a, i, strictHere)
            if (!tightenHi(state, g.leftVar[a], g.isBool[a], newLeftHi, ant)) return false
            if (!tightenLo(state, g.rightVar[a], g.isBool[a], newRightLo, ant)) return false

            // Re-examine α after the tightening.
            if (hi(state, g.leftVar[a], g.isBool[a]) < lo(state, g.rightVar[a], g.isBool[a])) return true
            if (skipFixedEqual(state, g, a) == a) return true
            a++
        }
    }

    private fun lo(state: PropagationState, v: Int, isBool: Boolean): Long =
        if (isBool) (if (state.boolValues[v] == true) 1L else 0L) else state.intDomains[v].min

    private fun hi(state: PropagationState, v: Int, isBool: Boolean): Long =
        if (isBool) (if (state.boolValues[v] == false) 0L else 1L) else state.intDomains[v].max

    private fun tightenHi(state: PropagationState, v: Int, isBool: Boolean, newHi: Long, ant: IntArray?): Boolean =
        if (isBool) (newHi >= 1 || state.pinBool(v, false, ant)) else state.tightenIntMax(v, newHi, ant)

    private fun tightenLo(state: PropagationState, v: Int, isBool: Boolean, newLo: Long, ant: IntArray?): Boolean =
        if (isBool) (newLo <= 0 || state.pinBool(v, true, ant)) else state.tightenIntMin(v, newLo, ant)

    // The fixed-equal prefix, the α pair and, when strict, the scanned suffix. A superset is sound.
    private fun reason(state: PropagationState, g: Generator, a: Int, scanStop: Int, strictHere: Boolean): IntArray? {
        val intVars = IntArrayList()
        val boolVars = IntArrayList()
        fun add(pos: Int) {
            if (g.isBool[pos]) {
                boolVars.add(g.leftVar[pos])
                boolVars.add(g.rightVar[pos])
            } else {
                intVars.add(g.leftVar[pos])
                intVars.add(g.rightVar[pos])
            }
        }
        for (j in 0 until a) add(j)
        add(a)
        if (strictHere) {
            val last = minOf(scanStop, g.leftVar.size - 1)
            for (j in a + 1..last) add(j)
        }
        val intPart = state.composeIntVarAtomAntecedents(intVars)
        val out = IntArrayList()
        if (intPart != null) out.addAll(intPart)
        for (k in 0 until boolVars.size) {
            val v = boolVars[k]
            val value = state.boolValues[v] ?: continue
            out.add(Lit.make(v, !value))
        }
        return if (out.size == 0) null else out.toIntArray()
    }

    private companion object {
        const val SWEEP_INIT = 0
        const val SWEEP_LEVEL = 1
        const val SWEEP_STATIC_TIGHTEN = 2
        const val SWEEP_DYN_SETUP = 3
        const val SWEEP_DYN_BFS = 4
        const val SWEEP_DYN_TIGHTEN_K = 5
        const val SWEEP_DYN_TIGHTEN_A = 6
        const val SWEEP_FILTER_ACTIVE = 7
        const val SWEEP_SEED_GENS = 8
        const val SWEEP_SEED_ORBIT = 9
        const val SWEEP_DONE = 10
    }
}
