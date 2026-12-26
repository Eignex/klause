package com.eignex.klause.factor.symmetry

import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

// Incremental, work-funded pointwise-stabiliser chain over the compressed support `[0, m)`.
//
// Each level stores only a Schreier tree (`orbit`, `parentSlot`, `edgeGen`, `slotOf`) in `O(|orbit|)` words rather
// than a dense `|orbit| × n` transversal table. Transversal elements are materialised lazily on demand along tree
// paths, and each level's stabiliser generators are built only when traversal actually descends to the next depth,
// reduced via Jerrum's forest filter (Seress, *Permutation Group Algorithms*, Cambridge 2003, Theorem 4.1.1) so each
// stabiliser stays below `m` generators without dropping elements of the subgroup. Every inner loop charges
// `state.checkFiniteWork()` and saves its cursor so interruption resumes without losing progress.
internal class SymmetryStabilizerChain(
    private val unified: List<IntArray>,
    private val supportOrder: IntArray,
) {
    val m: Int = supportOrder.size

    private var posOf: MutableIntIntMap? = null
    private val compactGens = ArrayList<IntArray>()
    private val seedGens = ArrayList<IntArray>()
    private var compactPosIdx = 0
    private var compactGenIdx = 0
    private var compactElemIdx = 0
    private var compactWorkPerm: IntArray? = null
    private var invGenIdx = 0
    private var invElemIdx = 0
    private var invIsInvolution = true
    private var invWorkPerm: IntArray? = null
    private var compactReady = false

    private val levels = arrayOfNulls<SchreierLevel>(m)
    private var builtThrough = 0
    var emptyFrom: Int = Int.MAX_VALUE
        private set

    internal class SchreierLevel(
        val depth: Int,
        val gens: List<IntArray>,
    ) {
        val orbit = IntArrayList()
        val parentSlot = IntArrayList()
        val edgeGen = IntArrayList()
        val slotOf = MutableIntIntMap()
        var bfsSlot = 0
        var bfsGen = 0
        var treeComplete = gens.isEmpty()

        var nextBuilder: StabilizerBuilder? = null
        var nextGens: List<IntArray>? = null

        init {
            orbit.add(depth)
            parentSlot.add(-1)
            edgeGen.add(-1)
            slotOf.put(depth, 0)
        }
    }

    // Resumable cursor materialising `postPerm ∘ u(slot)` into a single `IntArray(m)` along a Schreier tree path.
    internal class PendingExtend(
        val slot: Int,
        m: Int,
    ) {
        var pathSlot: Int = slot
        val path = IntArrayList()
        val perm = IntArray(m)
        var stage: Int = EXT_PATH
        var step: Int = 0
        var elem: Int = 0
    }

    fun seedGenerators(state: PropagationState): List<IntArray> {
        ensureCompactGenerators(state)
        return seedGens
    }

    fun level(state: PropagationState, depth: Int): SchreierLevel {
        val cached = levels[depth]
        if (cached != null && cached.treeComplete) return cached
        ensureCompactGenerators(state)
        while (builtThrough <= depth) {
            val pos = builtThrough
            val current = levels[pos] ?: createLevel(state, pos).also { levels[pos] = it }
            if (current.gens.isEmpty() && pos < emptyFrom) emptyFrom = pos
            completeSchreierTree(state, current)
            builtThrough = pos + 1
        }
        return checkNotNull(levels[depth])
    }

    @Suppress("LongParameterList")
    fun advanceTreeProduct(
        state: PropagationState,
        parentSlot: IntArrayList,
        edgeGen: IntArrayList,
        gens: List<IntArray>,
        postPerm: IntArray?,
        ext: PendingExtend,
    ): IntArray {
        if (ext.stage == EXT_PATH) {
            while (ext.pathSlot > 0) {
                state.checkFiniteWork()
                ext.path.add(edgeGen[ext.pathSlot])
                ext.pathSlot = parentSlot[ext.pathSlot]
            }
            ext.elem = 0
            ext.stage = EXT_INIT
        }
        if (ext.stage == EXT_INIT) {
            while (ext.elem < m) {
                state.checkFiniteWork()
                ext.perm[ext.elem] = ext.elem
                ext.elem++
            }
            ext.step = ext.path.size - 1
            ext.elem = 0
            ext.stage = EXT_APPLY_PATH
        }
        if (ext.stage == EXT_APPLY_PATH) {
            while (ext.step >= 0) {
                val g = gens[ext.path[ext.step]]
                while (ext.elem < m) {
                    state.checkFiniteWork()
                    ext.perm[ext.elem] = g[ext.perm[ext.elem]]
                    ext.elem++
                }
                ext.elem = 0
                ext.step--
            }
            ext.stage = if (postPerm != null) EXT_APPLY_COSET else EXT_DONE
        }
        if (ext.stage == EXT_APPLY_COSET) {
            val post = checkNotNull(postPerm)
            while (ext.elem < m) {
                state.checkFiniteWork()
                ext.perm[ext.elem] = post[ext.perm[ext.elem]]
                ext.elem++
            }
            ext.stage = EXT_DONE
        }
        return ext.perm
    }

    private fun ensureCompactGenerators(state: PropagationState) {
        if (compactReady) return
        val map = posOf ?: MutableIntIntMap(m * 2).also { posOf = it }
        while (compactPosIdx < m) {
            state.checkFiniteWork()
            map.put(supportOrder[compactPosIdx], compactPosIdx)
            compactPosIdx++
        }
        while (compactGenIdx < unified.size) {
            val g = unified[compactGenIdx]
            val cur = compactWorkPerm ?: IntArray(m).also { compactWorkPerm = it }
            while (compactElemIdx < m) {
                state.checkFiniteWork()
                val idx = compactElemIdx
                cur[idx] = map.getOrDefault(g[supportOrder[idx]], -1)
                compactElemIdx++
            }
            compactGens.add(cur)
            seedGens.add(cur)
            compactWorkPerm = null
            compactElemIdx = 0
            compactGenIdx++
        }
        while (invGenIdx < compactGens.size) {
            val g = compactGens[invGenIdx]
            val inv = invWorkPerm ?: IntArray(m).also {
                invWorkPerm = it
                invIsInvolution = true
            }
            while (invElemIdx < m) {
                state.checkFiniteWork()
                val idx = invElemIdx
                val img = g[idx]
                inv[img] = idx
                if (g[img] != idx) invIsInvolution = false
                invElemIdx++
            }
            if (!invIsInvolution) seedGens.add(inv)
            invWorkPerm = null
            invElemIdx = 0
            invGenIdx++
        }
        compactReady = true
    }

    private fun createLevel(state: PropagationState, pos: Int): SchreierLevel {
        if (pos == 0) return SchreierLevel(0, compactGens)
        val prev = checkNotNull(levels[pos - 1])
        val gens = prev.nextGens ?: buildNextStabilizer(state, prev)
        return SchreierLevel(pos, gens)
    }

    private fun completeSchreierTree(state: PropagationState, level: SchreierLevel) {
        if (level.treeComplete) return
        val gens = level.gens
        while (level.bfsSlot < level.orbit.size) {
            val gamma = level.orbit[level.bfsSlot]
            while (level.bfsGen < gens.size) {
                state.checkFiniteWork()
                val gIdx = level.bfsGen
                val image = gens[gIdx][gamma]
                if (!level.slotOf.containsKey(image)) {
                    val newSlot = level.orbit.size
                    level.orbit.add(image)
                    level.parentSlot.add(level.bfsSlot)
                    level.edgeGen.add(gIdx)
                    level.slotOf.put(image, newSlot)
                }
                level.bfsGen++
            }
            level.bfsGen = 0
            level.bfsSlot++
        }
        level.treeComplete = true
    }

    private fun buildNextStabilizer(state: PropagationState, prev: SchreierLevel): List<IntArray> {
        if (prev.orbit.size <= 1) {
            prev.nextGens = prev.gens
            return prev.gens
        }
        val builder = prev.nextBuilder ?: StabilizerBuilder(prev, m).also { prev.nextBuilder = it }
        val gens = builder.advance(state)
        prev.nextGens = gens
        prev.nextBuilder = null
        return gens
    }

    private class ForestEdge(val u: Int, val v: Int, val perm: IntArray)

    // Incrementally enumerates Schreier generators `u(s·γ)⁻¹ ∘ s ∘ u(γ)` for `Stab(level.depth)` using `O(m)` scratch
    // memory and reduces them online with Jerrum's forest filter so the resulting generating set has size `< m`.
    @Suppress("TooManyFunctions")
    internal class StabilizerBuilder(
        private val level: SchreierLevel,
        private val m: Int,
    ) {
        private var phase = PHASE_NEXT_PAIR
        private var orbitIdx = 0
        private var genIdx = 0

        private var currentUSlot = -1
        private val currentU = IntArray(m)
        private val scratchU = IntArray(m)
        private val scratchInv = IntArray(m)
        private val bufA = IntArray(m)
        private val bufB = IntArray(m)

        private var pathSlot = 0
        private val path = IntArrayList()
        private var pathStage = EXT_PATH
        private var workStep = 0
        private var workElem = 0

        private var curGen: IntArray = bufA
        private var curDstSlot = 0
        private var curOrbitIsRoot = true

        // Jerrum forest over `[level.depth + 1, m)`: every edge `(u, v)` with `u < v` carries a permutation fixing
        // `0 until u` and mapping `u -> v`.
        private val forestEdges = ArrayList<ForestEdge>()
        private val adj = Array(m) { IntArrayList() }
        private val visitStamp = IntArray(m)
        private var bfsStamp = 0
        private val bfsQueue = IntArrayList()
        private var bfsHead = 0
        private var bfsEdgeCursor = 0
        private val bfsParentVert = IntArray(m)
        private val bfsParentEdge = IntArray(m)

        private var candRef: IntArray = bufA
        private var siftScanPos = 0
        private var siftA = 0
        private var siftB = 0

        private var reconstructNode = 0
        private val cycleVerts = IntArrayList()
        private val cycleEdges = IntArrayList()
        private var cycleMinIdx = 0
        private var cycleUStar = 0
        private var cycleProd: IntArray = bufB
        private var cycleStep = 0
        private var cycleSub = CYCLE_INIT
        private var cycleEdgePerm: IntArray = bufA

        fun advance(state: PropagationState): List<IntArray> {
            while (phase != PHASE_DONE) {
                when (phase) {
                    PHASE_NEXT_PAIR -> stepNextPair(state)
                    PHASE_PREPARE_U_GAMMA -> stepPrepareUGamma(state)
                    PHASE_BUILD_SU -> stepBuildSU(state)
                    PHASE_BUILD_U_DST -> stepBuildUDst(state)
                    PHASE_INVERT_U_DST -> stepInvertUDst(state)
                    PHASE_APPLY_INV_DST -> stepApplyInvDst(state)
                    PHASE_SIFT_SCAN -> stepSiftScan(state)
                    PHASE_SIFT_BFS -> stepSiftBfs(state)
                    PHASE_SIFT_CYCLE_BUILD -> stepSiftCycleBuild(state)
                    PHASE_SIFT_CYCLE_PROD -> stepSiftCycleProd(state)
                }
            }
            return List(forestEdges.size) { forestEdges[it].perm }
        }

        private fun advancePair() {
            genIdx++
            if (genIdx >= level.gens.size) {
                genIdx = 0
                orbitIdx++
            }
        }

        private fun stepNextPair(state: PropagationState) {
            if (orbitIdx >= level.orbit.size) {
                phase = PHASE_DONE
                return
            }
            if (orbitIdx > 0 && currentUSlot != orbitIdx) {
                startPathWalk(orbitIdx)
                phase = PHASE_PREPARE_U_GAMMA
                return
            }
            state.checkFiniteWork()
            val slot = orbitIdx
            val gIdx = genIdx
            val gamma = level.orbit[slot]
            val s = level.gens[gIdx]
            val dstSlot = level.slotOf.getOrDefault(s[gamma], -1)
            advancePair()
            if (dstSlot != 0 && level.parentSlot[dstSlot] == slot && level.edgeGen[dstSlot] == gIdx) {
                return
            }
            if (slot == 0 && dstSlot == 0) {
                candRef = s
                siftScanPos = level.depth + 1
                phase = PHASE_SIFT_SCAN
                return
            }
            curGen = s
            curDstSlot = dstSlot
            curOrbitIsRoot = slot == 0
            workElem = 0
            phase = PHASE_BUILD_SU
        }

        private fun startPathWalk(slot: Int) {
            pathSlot = slot
            path.clear()
            pathStage = EXT_PATH
            workStep = 0
            workElem = 0
        }

        private fun stepPathInto(state: PropagationState, target: IntArray) {
            if (pathStage == EXT_PATH) {
                while (pathSlot > 0) {
                    state.checkFiniteWork()
                    path.add(level.edgeGen[pathSlot])
                    pathSlot = level.parentSlot[pathSlot]
                }
                workElem = 0
                pathStage = EXT_INIT
            }
            if (pathStage == EXT_INIT) {
                while (workElem < m) {
                    state.checkFiniteWork()
                    target[workElem] = workElem
                    workElem++
                }
                workStep = path.size - 1
                workElem = 0
                pathStage = EXT_APPLY_PATH
            }
            if (pathStage == EXT_APPLY_PATH) {
                while (workStep >= 0) {
                    val g = level.gens[path[workStep]]
                    while (workElem < m) {
                        state.checkFiniteWork()
                        target[workElem] = g[target[workElem]]
                        workElem++
                    }
                    workElem = 0
                    workStep--
                }
                pathStage = EXT_DONE
            }
        }

        private fun stepPrepareUGamma(state: PropagationState) {
            stepPathInto(state, currentU)
            currentUSlot = orbitIdx
            phase = PHASE_NEXT_PAIR
        }

        private fun stepBuildSU(state: PropagationState) {
            while (workElem < m) {
                state.checkFiniteWork()
                bufA[workElem] = if (curOrbitIsRoot) curGen[workElem] else curGen[currentU[workElem]]
                workElem++
            }
            if (curDstSlot == 0) {
                candRef = bufA
                siftScanPos = level.depth + 1
                phase = PHASE_SIFT_SCAN
            } else {
                startPathWalk(curDstSlot)
                phase = PHASE_BUILD_U_DST
            }
        }

        private fun stepBuildUDst(state: PropagationState) {
            stepPathInto(state, scratchU)
            workElem = 0
            phase = PHASE_INVERT_U_DST
        }

        private fun stepInvertUDst(state: PropagationState) {
            while (workElem < m) {
                state.checkFiniteWork()
                scratchInv[scratchU[workElem]] = workElem
                workElem++
            }
            workElem = 0
            phase = PHASE_APPLY_INV_DST
        }

        private fun stepApplyInvDst(state: PropagationState) {
            while (workElem < m) {
                state.checkFiniteWork()
                bufA[workElem] = scratchInv[bufA[workElem]]
                workElem++
            }
            candRef = bufA
            siftScanPos = level.depth + 1
            phase = PHASE_SIFT_SCAN
        }

        private fun stepSiftScan(state: PropagationState) {
            while (siftScanPos < m) {
                state.checkFiniteWork()
                if (candRef[siftScanPos] != siftScanPos) break
                siftScanPos++
            }
            if (siftScanPos >= m) {
                phase = PHASE_NEXT_PAIR
                return
            }
            siftA = siftScanPos
            siftB = candRef[siftA]
            if (bfsStamp == Int.MAX_VALUE) {
                visitStamp.fill(0)
                bfsStamp = 1
            } else {
                bfsStamp++
            }
            bfsQueue.clear()
            bfsQueue.add(siftA)
            visitStamp[siftA] = bfsStamp
            bfsHead = 0
            bfsEdgeCursor = 0
            phase = PHASE_SIFT_BFS
        }

        private fun stepSiftBfs(state: PropagationState) {
            while (bfsHead < bfsQueue.size) {
                val u = bfsQueue[bfsHead]
                val edges = adj[u]
                while (bfsEdgeCursor < edges.size) {
                    state.checkFiniteWork()
                    val eIdx = edges[bfsEdgeCursor++]
                    if (visitForestEdge(u, eIdx)) return
                }
                bfsEdgeCursor = 0
                bfsHead++
            }
            addForestEdge(siftA, siftB, permToStore(candRef))
            phase = PHASE_NEXT_PAIR
        }

        private fun visitForestEdge(u: Int, eIdx: Int): Boolean {
            val e = forestEdges[eIdx]
            val w = if (e.u == u) e.v else e.u
            if (visitStamp[w] == bfsStamp) return false
            visitStamp[w] = bfsStamp
            bfsParentVert[w] = u
            bfsParentEdge[w] = eIdx
            if (w == siftB) {
                reconstructNode = siftB
                cycleVerts.clear()
                cycleEdges.clear()
                phase = PHASE_SIFT_CYCLE_BUILD
                return true
            }
            bfsQueue.add(w)
            return false
        }

        private fun stepSiftCycleBuild(state: PropagationState) {
            while (reconstructNode != siftA) {
                state.checkFiniteWork()
                cycleVerts.add(reconstructNode)
                cycleEdges.add(bfsParentEdge[reconstructNode])
                reconstructNode = bfsParentVert[reconstructNode]
            }
            cycleVerts.add(siftA)
            reverseIntList(cycleVerts)
            reverseIntList(cycleEdges)
            cycleEdges.add(-1)
            var minIdx = 0
            var minVert = cycleVerts[0]
            for (i in 1 until cycleVerts.size) {
                val v = cycleVerts[i]
                if (v < minVert) {
                    minVert = v
                    minIdx = i
                }
            }
            cycleMinIdx = minIdx
            cycleUStar = minVert
            cycleProd = if (candRef === bufA) bufB else bufA
            workElem = 0
            cycleStep = 0
            cycleSub = CYCLE_INIT
            phase = PHASE_SIFT_CYCLE_PROD
        }

        private fun stepSiftCycleProd(state: PropagationState) {
            if (cycleSub == CYCLE_INIT) {
                while (workElem < m) {
                    state.checkFiniteWork()
                    cycleProd[workElem] = workElem
                    workElem++
                }
                cycleStep = 0
                cycleSub = CYCLE_PREP_EDGE
            }
            while (true) {
                when (cycleSub) {
                    CYCLE_PREP_EDGE -> if (!prepareCycleEdge()) return

                    CYCLE_INVERT_EDGE -> {
                        while (workElem < m) {
                            state.checkFiniteWork()
                            scratchInv[cycleEdgePerm[workElem]] = workElem
                            workElem++
                        }
                        workElem = 0
                        cycleSub = CYCLE_APPLY_INV
                    }

                    CYCLE_APPLY_FWD -> {
                        while (workElem < m) {
                            state.checkFiniteWork()
                            cycleProd[workElem] = cycleEdgePerm[cycleProd[workElem]]
                            workElem++
                        }
                        cycleStep++
                        cycleSub = CYCLE_PREP_EDGE
                    }

                    CYCLE_APPLY_INV -> {
                        while (workElem < m) {
                            state.checkFiniteWork()
                            cycleProd[workElem] = scratchInv[cycleProd[workElem]]
                            workElem++
                        }
                        cycleStep++
                        cycleSub = CYCLE_PREP_EDGE
                    }
                }
            }
        }

        private fun prepareCycleEdge(): Boolean {
            val cycleLen = cycleVerts.size
            if (cycleStep >= cycleLen) {
                finishCycleReduction()
                return false
            }
            val pos = (cycleMinIdx + cycleStep) % cycleLen
            val from = cycleVerts[pos]
            val to = cycleVerts[(pos + 1) % cycleLen]
            val eRef = cycleEdges[pos]
            cycleEdgePerm = if (eRef == -1) candRef else forestEdges[eRef].perm
            workElem = 0
            cycleSub = if (from < to) CYCLE_APPLY_FWD else CYCLE_INVERT_EDGE
            return true
        }

        private fun finishCycleReduction() {
            if (cycleUStar < siftA) {
                val dropIdx = cycleEdges[cycleMinIdx]
                replaceForestEdge(dropIdx, siftA, siftB, permToStore(candRef))
            }
            candRef = cycleProd
            siftScanPos = cycleUStar + 1
            phase = PHASE_SIFT_SCAN
        }

        private fun permToStore(perm: IntArray): IntArray =
            if (perm === bufA || perm === bufB) perm.copyOf() else perm

        private fun addForestEdge(u: Int, v: Int, perm: IntArray) {
            val idx = forestEdges.size
            forestEdges.add(ForestEdge(u, v, perm))
            adj[u].add(idx)
            adj[v].add(idx)
        }

        private fun replaceForestEdge(idx: Int, u: Int, v: Int, perm: IntArray) {
            val old = forestEdges[idx]
            adj[old.u].removeValueSwap(idx)
            adj[old.v].removeValueSwap(idx)
            forestEdges[idx] = ForestEdge(u, v, perm)
            adj[u].add(idx)
            adj[v].add(idx)
        }

        private fun reverseIntList(list: IntArrayList) {
            var lo = 0
            var hi = list.size - 1
            while (lo < hi) {
                val tmp = list[lo]
                list[lo] = list[hi]
                list[hi] = tmp
                lo++
                hi--
            }
        }
    }

    private companion object {
        const val EXT_PATH = 0
        const val EXT_INIT = 1
        const val EXT_APPLY_PATH = 2
        const val EXT_APPLY_COSET = 3
        const val EXT_DONE = 4

        const val PHASE_NEXT_PAIR = 0
        const val PHASE_PREPARE_U_GAMMA = 1
        const val PHASE_BUILD_SU = 2
        const val PHASE_BUILD_U_DST = 3
        const val PHASE_INVERT_U_DST = 4
        const val PHASE_APPLY_INV_DST = 5
        const val PHASE_SIFT_SCAN = 6
        const val PHASE_SIFT_BFS = 7
        const val PHASE_SIFT_CYCLE_BUILD = 8
        const val PHASE_SIFT_CYCLE_PROD = 9
        const val PHASE_DONE = 10

        const val CYCLE_INIT = 0
        const val CYCLE_PREP_EDGE = 1
        const val CYCLE_INVERT_EDGE = 2
        const val CYCLE_APPLY_FWD = 3
        const val CYCLE_APPLY_INV = 4
    }
}
