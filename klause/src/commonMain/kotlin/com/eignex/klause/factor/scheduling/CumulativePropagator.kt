package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.scheduling.internals.CumulativeThetaTree
import com.eignex.klause.factor.scheduling.internals.EdgeFindingOmegas
import com.eignex.klause.factor.scheduling.internals.MandatoryProfile
import com.eignex.klause.factor.scheduling.internals.OmegaScratch
import com.eignex.klause.factor.scheduling.internals.SchedulingSortScratch
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.deductionReason
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.funded
import com.eignex.klause.propagation.longAt
import com.eignex.klause.propagation.packed
import com.eignex.klause.util.siftHeapDown
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.subExact

// CP propagator for `Cumulative`: energetic reasoning, profile-based height pruning, Θ-tree edge-finding
// in both directions, and time-tabling.
//
// Each deduction cites only the tasks it rests on, recorded lazily and built when conflict analysis reads it
// from the bounds as they stood (`explain`): a time-table shave the compulsory parts that block the skipped
// starts, an edge-finding bound the set that must precede the task and the subset that sets the bound, an
// energetic bound the tasks inside its window, a height bound the compulsory parts stacked on its peak.
// Bounds are cited only as far as the deduction needs them, and each failure records its own reason.
internal class CumulativePropagator(
    intVars: IntArray,
    starts: IntArray,
    durations: LongArray,
    resources: LongArray,
    private val capacity: Long,
    presents: IntArray,
    durationVars: IntArray,
    resourceVars: IntArray,
    private val capacityVar: Int,
    n: Int,
    private val unarySubset: HighDemandUnarySubset? = null,
) : TaskPropagator(intVars, starts, durations, presents, durationVars, n, resources, resourceVars),
    InterruptiblePropagator {

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray? = if (payload[0] == HighDemandUnarySubset.REASON_TAG) {
        requireNotNull(unarySubset).explain(state, factorId, payload, atTrail, atLevel)
    } else {
        super<TaskPropagator>.explain(state, factorId, payload, atTrail, atLevel)
    }

    override fun view(state: PropagationState, atTrail: Int, atLevel: Int): TaskView = View(state, atTrail, atLevel)

    private fun fail(state: PropagationState, build: View.() -> Unit): Boolean =
        fail(View(state, state.undo.size, state.currentLevel).apply(build))

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        state.finiteWork.checkNow()
        if (n == 0) return true
        val progress = state.refPayload[factorId] as? Progress
            ?: Progress().also { state.refPayload[factorId] = it }
        return progress.advance(state, factorId)
    }

    // Only this factor can borrow these buffers. The queue may run another scheduling factor between
    // any two visits, including in the middle of a profile shave or an active theta window.
    private inner class Progress : Trailed {
        val ids = IntArrayList()
        val est = LongArray(n)
        val lct = LongArray(n)
        val heap = CompletionHeap(lct)
        val profile = MandatoryProfile()
        val dur = if (durationVars.isEmpty()) durations else LongArray(n)
        val res = if (resourceVars.isEmpty()) resources else LongArray(n)
        var edges: EdgeBuffers? = null
        var heightNext = 0
        var heightChecked = -1

        private val startDomains = arrayOfNulls<IntDomain>(n)
        private val durationDomains = arrayOfNulls<IntDomain>(durationVars.size)
        private val resourceDomains = arrayOfNulls<IntDomain>(resourceVars.size)
        private var capacityDomain: IntDomain? = null
        private var subsets = false
        private var settled = false
        private var initialPropagations = 0L
        private var initialTrail = 0
        private var initialDirty = 0
        var requiredWidth = -1L
        private var commonStart = Long.MIN_VALUE
        private var commonEnd = Long.MAX_VALUE
        private var paused = false
        private var steps: Iterator<Boolean?>? = null
        private var trail = 0
        private var propagations = 0L
        private var level = 0
        private var logging = false
        private var dirtyInts = 0
        private var dirtyBools = 0

        // A pass that moved a bound cannot certify either the new inputs or the old ones
        // restored by undo. Only a quiet pass can spare work on the next wake.
        fun begin(state: PropagationState): Boolean {
            ids.clear()
            heap.reset()
            val cap = if (capacityVar < 0) null else state.intDomains[capacityVar]
            val changed = !settled || capacityDomain !== cap || subsets != state.cumulativeUnarySubsets
            if (changed) requiredWidth = -1L
            commonStart = Long.MIN_VALUE
            commonEnd = Long.MAX_VALUE
            initialPropagations = state.propagations
            initialTrail = state.undo.size
            initialDirty = state.dirtyInts.size
            settled = false
            capacityDomain = cap
            subsets = state.cumulativeUnarySubsets
            return changed
        }

        // Domains are immutable. An absent task's start cannot contribute to any pass, but its
        // variable parameters still participate in the all-fixed test for edge-finding.
        fun select(state: PropagationState, i: Int): Boolean {
            val present = OptionalPresence.isDefinitelyPresent(presents, i, state)
            val start = if (present) state.intDomains[starts[i]] else null
            var changed = startDomains[i] !== start
            if (changed && (startDomains[i] == null || start == null)) requiredWidth = -1L
            startDomains[i] = start
            if (durationVars.isNotEmpty()) {
                val d = state.intDomains[durationVars[i]]
                if (durationDomains[i] !== d) {
                    requiredWidth = -1L
                    changed = true
                }
                durationDomains[i] = d
            }
            if (resourceVars.isNotEmpty()) {
                val r = state.intDomains[resourceVars[i]]
                if (resourceDomains[i] !== r) {
                    requiredWidth = -1L
                    changed = true
                }
                resourceDomains[i] = r
            }
            if (start != null && minDuration(state, i) > 0 && minHeight(state, i) >= 0) {
                ids.add(i)
                if (requiredWidth >= 0L && res[i] > 0L) {
                    commonStart = maxOf(commonStart, start.min)
                    commonEnd = minOf(commonEnd, saturatedAdd(start.max, dur[i]))
                }
            }
            return changed
        }

        // Every prefix and every candidate theta set in either direction spans the common
        // window. If even the total energy fits there, none of those tests can tighten a bound.
        fun fitsCommonWindow(): Boolean = requiredWidth >= 0L && commonEnd >= Long.MIN_VALUE + requiredWidth &&
            commonStart <= commonEnd - requiredWidth

        private fun stale(state: PropagationState): Boolean =
            state.undo.size != trail || state.propagations != propagations || state.currentLevel != level ||
                state.undoLogging != logging ||
                subsets != state.cumulativeUnarySubsets ||
                (!state.undoLogging && (state.dirtyInts.size != dirtyInts || state.dirtyBools.size != dirtyBools))

        fun advance(state: PropagationState, factorId: Int): Boolean {
            if (paused && stale(state)) restore()
            // At a result yield the iterator is ready for a fresh wake. Only an invalidated pause
            // discards the continuation, leaving the allocated scratch available for the next scan.
            val loop = steps ?: iterator<Boolean?> {
                while (true) yield(runPasses(state, factorId, this@Progress))
            }.also { steps = it }
            val result = loop.next()
            if (result != null) {
                paused = false
                settled = result && state.propagations == initialPropagations && state.undo.size == initialTrail &&
                    state.dirtyInts.size == initialDirty
                return result
            }
            if (!paused && state.undoLogging) state.logReversible(this)
            paused = true
            trail = state.undo.size
            propagations = state.propagations
            level = state.currentLevel
            logging = state.undoLogging
            dirtyInts = state.dirtyInts.size
            dirtyBools = state.dirtyBools.size
            throw FinitePropagationInterrupted()
        }

        override fun restore() {
            if (paused) steps = null
            paused = false
        }
    }

    private suspend inline fun SequenceScope<Boolean?>.runPasses(
        state: PropagationState,
        factorId: Int,
        progress: Progress,
    ): Boolean {
        var changed = progress.begin(state)
        for (i in 0 until n) {
            funded { state.checkFiniteWork() }
            if (progress.select(state, i)) changed = true
        }
        if (!changed) return true
        val slack = progress.fitsCommonWindow()
        if (!slack && !energeticNaivePass(state, progress)) return false
        if (!timeTableAndHeightPass(state, progress, capMax(state))) return false
        if (!slack) {
            if (!fixedParameters(state, progress)) return true
            val cap = capMax(state)
            if (!edgeFindingPass(state, progress, cap, reverse = false)) return false
            if (!edgeFindingPass(state, progress, cap, reverse = true)) return false
        }
        val subset = unarySubset?.takeIf { state.cumulativeUnarySubsets } ?: return true
        if (funded { subset.propagate(state, factorId) }) return true
        subset.conflictReason(state, factorId)?.let { state.failureReason = it }
        return false
    }

    private suspend inline fun SequenceScope<Boolean?>.fixedParameters(
        state: PropagationState,
        progress: Progress,
    ): Boolean {
        if (capacityVar >= 0 && !state.intDomains[capacityVar].isFixed) return false
        if (durationVars.isEmpty() && resourceVars.isEmpty()) return true
        for (i in 0 until n) {
            funded { state.checkFiniteWork() }
            if (durationVars.isNotEmpty()) {
                val d = state.intDomains[durationVars[i]]
                if (d.min != d.max) return false
                progress.dur[i] = d.min
            }
            if (resourceVars.isNotEmpty()) {
                val d = state.intDomains[resourceVars[i]]
                if (d.min != d.max) return false
                progress.res[i] = d.min
            }
        }
        return true
    }

    private fun maxDur(state: PropagationState, i: Int): Long =
        if (durationVars.isEmpty()) durations[i] else state.intDomains[durationVars[i]].max

    private fun minHeight(state: PropagationState, i: Int): Long =
        if (resourceVars.isEmpty()) resources[i] else state.intDomains[resourceVars[i]].min

    private fun capMax(state: PropagationState): Long =
        if (capacityVar < 0) capacity else state.intDomains[capacityVar].max

    // Naive energetic reasoning (after P. Baptiste, C. Le Pape and W. Nuijten, "Constraint-Based
    // Scheduling", Springer 2001, https://doi.org/10.1007/978-1-4615-1479-4). For
    // the running window `[xMin, xMax]` spanned by the tasks seen so far in non-decreasing latest
    // completion order, every such task's whole execution lies inside the window, so their minimum
    // energies sum to at most `capacity · |window|`. That bounds the current task's resource height
    // and duration and lower-bounds the capacity, and an exceeded budget is a contradiction. Sound
    // for any task order; unlike the time-tabling pass it reasons over variable demands/durations.
    private suspend inline fun SequenceScope<Boolean?>.energeticNaivePass(
        state: PropagationState,
        progress: Progress,
    ): Boolean = try {
        energeticPrefixPass(state, progress)
    } catch (_: CheckedLongOverflowException) {
        true
    }

    @Suppress("ReturnCount")
    private suspend fun SequenceScope<Boolean?>.energeticPrefixPass(
        state: PropagationState,
        progress: Progress,
    ): Boolean {
        val ids = progress.ids
        val m = ids.size
        val est = progress.est
        val lct = progress.lct
        val heap = progress.heap
        var ordered = true
        for (k in 0 until m) {
            funded { state.checkFiniteWork() }
            val i = ids[k]
            val domain = state.intDomains[starts[i]]
            est[k] = domain.min
            lct[k] = addExact(domain.max, maxDur(state, i))
            heap.entries[k] = k
            if (k > 0 && lct[k] < lct[k - 1]) ordered = false
        }
        if (!ordered) {
            for (root in m / 2 - 1 downTo 0) funded { heap.sift(state, root, m) }
        }
        val camax = capMax(state)
        var xMin = Long.MAX_VALUE
        var surface = 0L
        for (p in 0 until m) {
            funded { state.checkFiniteWork() }
            val k = if (ordered) p else heap.entries[0]
            if (!ordered && p + 1 < m) {
                heap.entries[0] = heap.entries[m - p - 1]
                funded { heap.sift(state, 0, m - p - 1) }
            }
            val i = ids[k]
            if (est[k] < xMin) xMin = est[k]
            // Both the ordered scan and the heap yield nondecreasing completion times.
            val xMax = lct[k]
            val len = subExact(xMax, xMin)
            val windowEnergy = mulExact(len, camax)
            if (len > 0L) {
                val availSurf = subExact(windowEnergy, surface)
                if (availSurf < 0L) return fail(energyView(state, -1, OVERLOAD, xMin, xMax))
                val md = minDuration(state, i)
                if (resourceVars.isNotEmpty() && md > 0) {
                    val upper = availSurf / md
                    if (!tightenEnergy(state, i, RESOURCE, upper, xMin, xMax)) return false
                }
                val mh = minHeight(state, i)
                if (durationVars.isNotEmpty() && mh > 0) {
                    val upper = availSurf / mh
                    if (!tightenEnergy(state, i, DURATION, upper, xMin, xMax)) return false
                }
                if (capacityVar >= 0) {
                    val required = surface / len + if (surface % len == 0L) 0L else 1L
                    if (!tightenEnergy(state, -1, CAPACITY, required, xMin, xMax)) return false
                }
            }
            surface = addExact(surface, mulExact(minDuration(state, i), minHeight(state, i)))
            if (surface > windowEnergy) {
                return fail(energyView(state, -1, OVERLOAD, xMin, xMax))
            }
        }
        return true
    }

    // A heap exposes the next completion without an uninterrupted merge tail. Position breaks ties
    // in the original task order, which determines the bounds each prefix can tighten.
    private class CompletionHeap(private val lct: LongArray) {
        val entries = IntArray(lct.size)
        private var resumeAt = -1

        fun reset() {
            resumeAt = -1
        }

        fun sift(state: PropagationState, root: Int, size: Int) {
            // Each visit can stop before examining the level. A completed swap fixes the next level
            // to visit, so retries need only the child position, not a suspension frame per sift.
            siftHeapDown(
                if (resumeAt >= 0) resumeAt else root, size,
                precedes = { a, b ->
                    val i = entries[a]
                    val j = entries[b]
                    lct[i] < lct[j] || (lct[i] == lct[j] && i < j)
                },
                swap = { a, b ->
                    val tmp = entries[a]
                    entries[a] = entries[b]
                    entries[b] = tmp
                    resumeAt = b
                },
                visit = { state.checkFiniteWork() },
            )
            resumeAt = -1
        }
    }

    private suspend fun SequenceScope<Boolean?>.energyView(
        state: PropagationState,
        i: Int,
        kind: Int,
        lo: Long,
        hi: Long,
    ): View {
        val view = View(state, state.undo.size, state.currentLevel)
        for (k in 0 until n) {
            funded { state.checkFiniteWork() }
            view.energyTask(k, i, lo, hi)
        }
        view.finishEnergyReason(i, kind, lo, hi)
        return view
    }

    private suspend fun SequenceScope<Boolean?>.tightenEnergy(
        state: PropagationState,
        i: Int,
        kind: Int,
        bound: Long,
        lo: Long,
        hi: Long,
    ): Boolean {
        val v = when (kind) {
            RESOURCE -> resourceVars[i]
            DURATION -> durationVars[i]
            else -> capacityVar
        }
        val domain = state.intDomains[v]
        if (if (kind == CAPACITY) bound <= domain.min else bound >= domain.max) return true
        return applyEnergyBound(state, v, i, kind, bound, lo, hi)
    }

    // Keep the suspension frame off the path where the domain already implies the bound.
    private suspend fun SequenceScope<Boolean?>.applyEnergyBound(
        state: PropagationState,
        v: Int,
        i: Int,
        kind: Int,
        bound: Long,
        lo: Long,
        hi: Long,
    ): Boolean {
        val reason = state.deductionReason(
            payload = { packed(ENERGY, i, kind, lo, hi) },
            eager = { energyView(state, i, kind, lo, hi).literals() },
        )
        val ok = funded {
            if (kind == CAPACITY) state.tightenIntMin(v, bound, reason) else state.tightenIntMax(v, bound, reason)
        }
        if (ok) return true
        return fail(energyView(state, i, kind, lo, hi).apply { domainOf(v) })
    }

    // Combined mandatory-profile pass: builds the compulsory profile once from minimum durations/demands and
    // maximum capacity, applies profile-based height pruning when demands are variables, then shaves starts by
    // jumping directly past overloaded profile segments.
    @Suppress("ReturnCount")
    private suspend fun SequenceScope<Boolean?>.timeTableAndHeightPass(
        state: PropagationState,
        progress: Progress,
        cap: Long,
    ): Boolean {
        val profile = progress.profile
        profile.clear()
        var maxDemand = 0L
        var hasUnfixedStart = false
        for (i in 0 until n) {
            funded { state.checkFiniteWork() }
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            val d = minDuration(state, i)
            val r = minHeight(state, i)
            if (d > 0L && r > cap) {
                return fail(state) {
                    runs(i)
                    durGe(i, 1)
                    resGe(i, cap + 1)
                    capLe(r - 1)
                }
            }
            if (d <= 0L || r <= 0L) continue
            val dom = state.intDomains[starts[i]]
            if (dom.min != dom.max) {
                hasUnfixedStart = true
                if (r > maxDemand) maxDemand = r
            }
            profile.addTask(lst = dom.max, est = dom.min, duration = d, resource = r)
        }
        if (!profile.build(cap)) return fail(state) { overloadAt(profile.overloadTime, -1) }
        if (profile.segCount == 0) return true
        if (resourceVars.isNotEmpty()) {
            progress.heightNext = 0
            progress.heightChecked = -1
            if (!funded { pruneProfileHeights(state, progress, profile, cap) }) return false
        }
        if (!hasUnfixedStart || profile.maxLevel <= cap - maxDemand) return true
        for (i in 0 until n) {
            funded { state.checkFiniteWork() }
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            val d = minDuration(state, i)
            val r = minHeight(state, i)
            if (d <= 0L || r <= 0L || profile.maxLevel <= cap - r) continue
            val ok = funded {
                shaveStart(state, profile, i, d, r, cap) { funded { state.checkFiniteWork() } }
            }
            if (!ok) return false
        }
        return true
    }

    private fun pruneProfileHeights(
        state: PropagationState,
        progress: Progress,
        profile: MandatoryProfile,
        cap: Long,
    ): Boolean {
        var i = progress.heightNext
        var checked = progress.heightChecked
        try {
            while (i < n) {
                if (checked != i) {
                    state.checkFiniteWork()
                    checked = i
                }
                if (!pruneTaskHeight(state, profile, cap, i)) return false
                i++
            }
        } catch (interrupted: FinitePropagationInterrupted) {
            progress.heightNext = i
            progress.heightChecked = checked
            throw interrupted
        }
        progress.heightNext = i
        progress.heightChecked = checked
        return true
    }

    @Suppress("ReturnCount")
    private fun pruneTaskHeight(
        state: PropagationState,
        profile: MandatoryProfile,
        cap: Long,
        i: Int,
    ): Boolean {
        if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) return true
        val start = state.intDomains[starts[i]]
        val lst = start.max
        val ect = saturatedAdd(start.min, minDuration(state, i))
        if (lst >= ect) return true
        val resDom = state.intDomains[resourceVars[i]]
        val minH = resDom.min
        if (minH >= 0L && cap - (profile.maxLevel - minH) >= resDom.max) return true
        val peak = profile.maxLevelOver(lst, ect) { state.checkFiniteWork() }
        val newUb = cap - (peak - minH)
        return tightenMax(state, resourceVars[i], newUb) { intArrayOf(HEIGHT, i) }
    }

    private class EdgeBuffers(m: Int, cap: Long) {
        val ests = LongArray(m)
        val lcts = LongArray(m)
        val energies = LongArray(m)
        val tree = CumulativeThetaTree(m, cap)
        val sorting = SchedulingSortScratch(m)
        val omega by lazy(LazyThreadSafetyMode.NONE) { OmegaScratch(m) }
        var windows: EdgeFindingOmegas? = null
        var next = 0
        var candidateChecked = -1
    }

    private suspend fun SequenceScope<Boolean?>.edgeFindingPass(
        state: PropagationState,
        progress: Progress,
        effCap: Long,
        reverse: Boolean,
    ): Boolean {
        if (n < 2 || effCap == 0L) return true
        val effDur = progress.dur
        val effRes = progress.res
        val taskIds = progress.ids
        taskIds.clear()
        for (i in 0 until n) {
            funded { state.checkFiniteWork() }
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            if (effDur[i] > 0 && effRes[i] > 0) taskIds.add(i)
        }
        val m = taskIds.size
        if (m < 2) return true

        val buffers = progress.edges?.takeIf { it.tree.matches(m, effCap) }
            ?: EdgeBuffers(m, effCap).also { progress.edges = it }
        val ests = buffers.ests
        val lcts = buffers.lcts
        val energies = buffers.energies
        try {
            for (i in 0 until m) {
                funded { state.checkFiniteWork() }
                val task = taskIds[i]
                val domain = state.intDomains[starts[task]]
                ests[i] = if (reverse) subExact(0, addExact(domain.max, effDur[task])) else domain.min
                lcts[i] = if (reverse) subExact(0, domain.min) else addExact(domain.max, effDur[task])
            }
            var totalEnergy = 0L
            for (i in 0 until m) {
                // Charged work paces learning and inprocessing, so the forward direction leaves this loop uncharged.
                if (reverse) funded { state.checkFiniteWork() }
                val task = taskIds[i]
                energies[i] = mulExact(effDur[task], effRes[task])
                totalEnergy = addExact(totalEnergy, energies[i])
            }
            if (!reverse) {
                progress.requiredWidth = totalEnergy / effCap + if (totalEnergy % effCap == 0L) 0L else 1L
            }
            if (!envelopesFit(effCap, ests, lcts, totalEnergy)) return true
        } catch (_: CheckedLongOverflowException) {
            return true
        }

        return scanEdgeWindows(state, progress, buffers, effCap, reverse)
    }

    // Whether the scan, its tree and its reasons stay in range, throwing when a product or sum below does not.
    // Every time they multiply by a capacity lies between the earliest start and the latest completion, and every
    // energy they add is at most `energy`. Both forward and reverse reasons read bounds this pass has already
    // tightened, which only the completions bound.
    private fun envelopesFit(cap: Long, ests: LongArray, lcts: LongArray, energy: Long): Boolean {
        val first = ests.min()
        val last = lcts.max()
        val lastEnvelope = mulExact(cap, last)
        addExact(lastEnvelope, energy)
        addExact(mulExact(cap, subExact(last, first)), energy)
        // An empty left subtree offers the sentinel plus the right subtree's energy, which must lose to the
        // right subtree's own envelope.
        return mulExact(cap, first) > CumulativeThetaTree.NO_ENV
    }

    private suspend fun SequenceScope<Boolean?>.scanEdgeWindows(
        state: PropagationState,
        progress: Progress,
        buffers: EdgeBuffers,
        effCap: Long,
        reverse: Boolean,
    ): Boolean {
        val taskIds = progress.ids
        val m = taskIds.size
        val ests = buffers.ests
        val lcts = buffers.lcts
        val energies = buffers.energies
        val tree = buffers.tree
        tree.clear()
        val sorting = buffers.sorting
        val lctOrder = sorting.prepareSweep(tree, ests, lcts)
        buffers.windows = null
        var thetaEnergy = 0L
        var k = 0
        while (k < m) {
            funded { state.checkFiniteWork() }
            val tau = lcts[lctOrder[k]]
            while (k < m && lcts[lctOrder[k]] == tau) {
                funded { state.checkFiniteWork() }
                val j = lctOrder[k]
                tree.activate(j, ests[j], energies[j])
                thetaEnergy += energies[j]
                k++
            }
            val envTheta = tree.envOfTheta()
            if (envTheta > effCap * tau) return fail(state) { thetaOverload(reverse, tau) }
            buffers.next = k
            buffers.candidateChecked = -1
            val ok = funded {
                scanCandidates(state, progress, buffers, lctOrder, reverse, k, tau, effCap, envTheta, thetaEnergy)
            }
            if (!ok) return false
        }
        return true
    }

    // Keep the quadratic candidate loop and suffix scans off the coroutine state machine. Cursors resume
    // across finite-work grants, and repeating a tightening interrupted during atom maintenance is safe.
    @Suppress("LongParameterList")
    private fun scanCandidates(
        state: PropagationState,
        progress: Progress,
        buffers: EdgeBuffers,
        order: IntArray,
        reverse: Boolean,
        k: Int,
        tau: Long,
        cap: Long,
        envTheta: Long,
        thetaEnergy: Long,
    ): Boolean {
        val ests = buffers.ests
        val energies = buffers.energies
        val limit = cap * tau
        var next = buffers.next
        var checked = buffers.candidateChecked
        try {
            while (next < ests.size) {
                if (checked != next) {
                    state.checkFiniteWork()
                    checked = next
                }
                val i = order[next]
                val est = ests[i]
                val energy = energies[i]
                // Each omega passed its own completion check, so its bound is at most tau.
                // A suffix including i either starts at i or adds its energy to a theta suffix.
                if (est < tau && (envTheta + energy > limit || cap * est + energy + thetaEnergy > limit) &&
                    buffers.tree.envIfActivated(i, est, energy) > limit
                ) {
                    val windows = buffers.windows ?: EdgeFindingOmegas(
                        order, buffers.sorting.descendingStartRanks(order, ests), ests, buffers.lcts, energies,
                        buffers.omega,
                    ).also { buffers.windows = it }
                    val task = progress.ids[i]
                    val demand = progress.res[task]
                    val bound = windows.earliestStartAfter(k, demand, cap) { state.checkFiniteWork() }
                    if (bound != null && bound > est &&
                        !tightenEdge(
                            state, task, reverse, tau, bound, progress.dur[task],
                            windows.windowStart, windows.windowEnd,
                        )
                    ) {
                        return false
                    }
                }
                next++
            }
        } catch (interrupted: FinitePropagationInterrupted) {
            buffers.next = next
            buffers.candidateChecked = checked
            throw interrupted
        }
        buffers.next = next
        buffers.candidateChecked = checked
        return true
    }

    @Suppress("LongParameterList")
    private fun tightenEdge(
        state: PropagationState,
        task: Int,
        reverse: Boolean,
        tau: Long,
        newEst: Long,
        duration: Long,
        windowStart: Long,
        windowEnd: Long,
    ): Boolean {
        if (!reverse) {
            return tightenMin(state, starts[task], newEst) {
                packed(EDGE, task, tau, windowStart, windowEnd)
            }
        }
        val newMax = try {
            subExact(subExact(0, newEst), duration)
        } catch (_: CheckedLongOverflowException) {
            return true
        }
        return tightenMax(state, starts[task], newMax) {
            packed(REVERSE_EDGE, task, tau, windowStart, windowEnd)
        }
    }

    private inner class View(state: PropagationState, atTrail: Int, atLevel: Int) : TaskView(state, atTrail, atLevel) {
        override fun explainPayload(payload: IntArray) {
            when (payload[0]) {
                TIME_TABLE -> shaveReason(payload[1], lower = payload[2] == 1, longAt(payload, 3))
                EDGE, REVERSE_EDGE -> edgeReason(
                    reversed = payload[0] == REVERSE_EDGE,
                    payload[1],
                    tau = longAt(payload, 2),
                    omegaStart = longAt(payload, 4),
                    omegaEnd = longAt(payload, 6),
                )
                ENERGY -> energyReason(payload[1], kind = payload[2], longAt(payload, 3), longAt(payload, 5))
                else -> heightReason(payload[1])
            }
        }

        fun capMax(): Long = if (capacityVar < 0) capacity else state.domainAt(capacityVar, atTrail).max

        fun capLe(need: Long) {
            if (capacityVar >= 0) bound(capacityVar, false, need)
        }

        override fun task(i: Int) {
            runs(i)
            durGe(i, durMin(i))
            resGe(i, resMin(i))
        }

        // The compulsory parts at `t`, apart from `except`'s, load the resource past `room`: cite the tallest of
        // them until they do, and the capacity they exceed.
        fun overloadAt(t: Long, except: Int, room: Long = capMax()) {
            val covering = IntArrayList()
            for (k in 0 until n) if (k != except && coversPoint(k, t)) covering.add(k)
            val order = argsortBy(covering.size) { a, b -> resMin(covering[b]).compareTo(resMin(covering[a])) }
            var load = 0L
            for (position in order) {
                val k = covering[position]
                if (load > room) break
                covers(k, t)
                load += resMin(k)
            }
            capLe(capMax())
        }

        // Task `i`'s start moved to `bound` (`lower`) because each start it skipped overloads the profile. When it
        // retains a start after moving by at most its duration, the surviving placement isolates the point
        // blocking the last skipped start; otherwise every compulsory part meeting a skipped placement is cited.
        fun shaveReason(i: Int, lower: Boolean, bound: Long) {
            task(i)
            val d = durMin(i)
            val old = if (lower) est(i) else lst(i)
            val shift = if (lower) bound - old else old - bound
            val withinBounds = if (lower) bound <= lst(i) else bound >= est(i)
            if (shift <= d && withinBounds) {
                val t = if (lower) bound - 1 else bound + d
                if (lower) startGe(i, startReaching(t, d)) else startLe(i, t)
                overloadAt(t, i, capMax() - resMin(i))
                return
            }
            skippedStarts(i, lower, bound)
            capLe(capMax())
        }

        override fun shaveConflictReason(i: Int) {
            task(i)
            domainOf(starts[i])
            compulsoryParts(i, est(i), lastTime(lst(i), durMin(i)))
            capLe(capMax())
        }

        // Task `k` lies in the edge-finding window from `from` to `tau` with at least its least energy.
        private fun inWindow(k: Int, from: Long, tau: Long, reversed: Boolean) {
            runs(k)
            durGe(k, durMin(k))
            durLe(k, durMin(k))
            resGe(k, resMin(k))
            startGe(k, if (reversed) -tau else from)
            startLe(k, (if (reversed) -from else tau) - durMin(k))
        }

        // The tasks completing by `tau` carry more energy than the capacity can place after their threshold.
        fun thetaOverload(reversed: Boolean, tau: Long) {
            val (e, subset) = envelopeSubset(theta(reversed, tau, -1), capMax(), reversed)
            for (k in subset) inWindow(k, e, tau, reversed)
            capLe(capMax())
        }

        // `i` ends after every task of a set completing by `tau`: with it, a suffix of the set by window start
        // overflows the capacity up to `tau`. Its new earliest start is forced by the subset of that set lying inside
        // `[omegaStart, omegaEnd]`, whose energy beyond what fits beside `i` must run before `i` starts.
        private fun edgeReason(reversed: Boolean, i: Int, tau: Long, omegaStart: Long, omegaEnd: Long) {
            val cap = capMax()
            val c = resMin(i)
            val d = durMin(i)
            runs(i)
            durGe(i, d)
            // Only the mirrored direction cites `i`'s duration from above.
            if (reversed) durLe(i, d)
            resGe(i, c)
            resLe(i, c)
            capLe(cap)
            val theta = theta(reversed, tau, i)
            val (e1, overflow) = envelopeSubset(theta + i, cap, reversed)
            for (k in overflow) if (k == i) windowStartsFrom(i, e1, reversed) else inWindow(k, e1, tau, reversed)
            // Recording the winning omega window preserves soundness across tied earliest starts and mid-pass
            // tightenings of earlier tasks, whose updated starts could otherwise reorder `theta`.
            for (k in theta) {
                if (windowStart(k, reversed) >= omegaStart && windowEnd(k, reversed) <= omegaEnd) {
                    inWindow(k, omegaStart, omegaEnd, reversed)
                }
            }
        }

        // The tasks inside `[xMin, xMax]` carry their least energy there: it bounds `i`'s height or duration by
        // what is left (`kind`), the capacity from below, or overloads the window.
        private fun energyReason(i: Int, kind: Int, xMin: Long, xMax: Long) {
            for (k in 0 until n) {
                state.checkFiniteWork()
                energyTask(k, i, xMin, xMax)
            }
            finishEnergyReason(i, kind, xMin, xMax)
        }

        fun energyTask(k: Int, i: Int, xMin: Long, xMax: Long) {
            if (k == i || !present(k) || durMin(k) <= 0 || resMin(k) < 0) return
            if (est(k) < xMin || lst(k) + durMax(k) > xMax) return
            runs(k)
            startGe(k, xMin)
            startLe(k, xMax - durMax(k))
            durLe(k, durMax(k))
            durGe(k, durMin(k))
            resGe(k, resMin(k))
        }

        fun finishEnergyReason(i: Int, kind: Int, xMin: Long, xMax: Long) {
            if (kind != CAPACITY) capLe(capMax())
            if (i < 0) return
            runs(i)
            startGe(i, xMin)
            startLe(i, xMax - durMax(i))
            durLe(i, durMax(i))
            if (kind == RESOURCE) durGe(i, durMin(i)) else resGe(i, resMin(i))
        }

        // `i`'s height is bounded by the tallest stack of compulsory parts over its own compulsory part.
        fun heightReason(i: Int) {
            val lo = lst(i)
            val hi = lastTime(est(i), durMin(i))
            var peak = lo
            var peakLoad = Long.MIN_VALUE
            val points = (0 until n).filter { it != i && present(it) }
                .flatMap { listOf(lst(it), lastTime(est(it), durMin(it))) }
            for (t in (points + lo).filter { it in lo..hi }) {
                val load = (0 until n).filter { it != i && coversPoint(it, t) }.sumOf { resMin(it) }
                if (load > peakLoad) {
                    peakLoad = load
                    peak = t
                }
            }
            runs(i)
            durGe(i, durMin(i))
            startLe(i, peak)
            startGe(i, startReaching(peak, durMin(i)))
            for (k in 0 until n) if (k != i && coversPoint(k, peak)) covers(k, peak)
            capLe(capMax())
        }
    }

    private companion object {
        const val EDGE = 1
        const val ENERGY = 2
        const val HEIGHT = 3
        const val REVERSE_EDGE = 4

        const val RESOURCE = 0
        const val DURATION = 1
        const val CAPACITY = 2
        const val OVERLOAD = 3
    }
}
