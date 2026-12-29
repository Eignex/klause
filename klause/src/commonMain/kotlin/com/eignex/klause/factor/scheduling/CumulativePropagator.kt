package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.scheduling.internals.CumulativeEff
import com.eignex.klause.factor.scheduling.internals.CumulativeThetaTree
import com.eignex.klause.factor.scheduling.internals.EdgeFindingOmegas
import com.eignex.klause.factor.scheduling.internals.MandatoryProfile
import com.eignex.klause.factor.scheduling.internals.schedulingBuffers
import com.eignex.klause.factor.scheduling.internals.schedulingSort
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.deductionReason
import com.eignex.klause.propagation.domainAt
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

    override fun interrupted(state: PropagationState, factorId: Int) {
        state.propagatorFailures.remove(this)
        unarySubset?.clearFailure(state)
    }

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

    private fun effectiveSnapshot(state: PropagationState): CumulativeEff? {
        val dur = if (durationVars.isEmpty()) durations else state.schedulingBuffers().durations(n)
        val res = if (resourceVars.isEmpty()) resources else state.schedulingBuffers().demands(n)
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (durationVars.isNotEmpty()) {
                val d = state.intDomains[durationVars[i]]
                if (d.min != d.max) return null
                dur[i] = d.min
            }
            if (resourceVars.isNotEmpty()) {
                val d = state.intDomains[resourceVars[i]]
                if (d.min != d.max) return null
                res[i] = d.min
            }
        }
        val cap = if (capacityVar < 0) {
            capacity
        } else {
            val d = state.intDomains[capacityVar]
            if (d.min != d.max) return null
            d.min
        }
        return CumulativeEff(dur, res, cap)
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        state.finiteWork.checkNow()
        state.propagatorFailures.remove(this)
        if (n == 0) return true
        val progress = state.refPayload[factorId] as? EnergyProgress
            ?: EnergyProgress().also { state.refPayload[factorId] = it }
        val steps = progress.resume(state) ?: iterator<Boolean?> {
            yield(energeticNaivePass(state) && funded { propagateProfileAndEdges(state, factorId) })
        }
        return progress.advance(state, steps)
    }

    private fun propagateProfileAndEdges(state: PropagationState, factorId: Int): Boolean {
        // Energetic reasoning, single-task demand checks, profile-height pruning, and time-tabling all operate
        // on minimum durations/demands and maximum capacity, so they filter before waiting for fixed snapshots
        // and catch easy profile conflicts before Θ-tree edge-finding.
        if (!timeTableAndHeightPass(state, capMax(state))) return false
        val eff = effectiveSnapshot(state) ?: return true
        val effDur = eff.dur
        val effRes = eff.res
        val effCap = eff.cap
        if (!edgeFindingPass(state, effDur, effRes, effCap)) return false
        if (!edgeFindingPass(state, effDur, effRes, effCap, reverse = true)) return false
        val subset = unarySubset?.takeIf { state.cumulativeUnarySubsets } ?: return true
        subset.clearFailure(state)
        if (subset.propagate(state, factorId)) return true
        subset.conflictReason(state, factorId)?.let { state.propagatorFailures[this] = it }
        subset.clearFailure(state)
        return false
    }

    private fun maxDur(state: PropagationState, i: Int): Long =
        if (durationVars.isEmpty()) durations[i] else state.intDomains[durationVars[i]].max

    private fun minHeight(state: PropagationState, i: Int): Long =
        if (resourceVars.isEmpty()) resources[i] else state.intDomains[resourceVars[i]].min

    private fun capMax(state: PropagationState): Long =
        if (capacityVar < 0) capacity else state.intDomains[capacityVar].max

    // A queued wake can narrow an already scanned task. Undo can widen it even at the same trail depth.
    // Trail the slot only on suspension so the trail never owns the task arrays.
    private class EnergyProgress : Trailed {
        private var pending: Iterator<Boolean?>? = null
        private var trail = 0
        private var propagations = 0L

        fun resume(state: PropagationState): Iterator<Boolean?>? {
            if (state.undo.size != trail || state.propagations != propagations) pending = null
            return pending
        }

        fun advance(state: PropagationState, steps: Iterator<Boolean?>): Boolean {
            val result = steps.next()
            if (result != null) {
                pending = null
                return result
            }
            if (pending == null && state.undoLogging) state.logReversible(this)
            pending = steps
            trail = state.undo.size
            propagations = state.propagations
            throw FinitePropagationInterrupted()
        }

        override fun restore() {
            pending = null
        }
    }

    // Only the operation that exhausted its grant retries. A committed bound is idempotent on retry.
    private suspend inline fun <T> SequenceScope<Boolean?>.funded(operation: () -> T): T {
        while (true) {
            try {
                return operation()
            } catch (_: FinitePropagationInterrupted) {
                yield(null)
            }
        }
    }

    // Naive energetic reasoning (after P. Baptiste, C. Le Pape and W. Nuijten, "Constraint-Based
    // Scheduling", Springer 2001, https://doi.org/10.1007/978-1-4615-1479-4). For
    // the running window `[xMin, xMax]` spanned by the tasks seen so far in non-decreasing latest
    // completion order, every such task's whole execution lies inside the window, so their minimum
    // energies sum to at most `capacity · |window|`. That bounds the current task's resource height
    // and duration and lower-bounds the capacity, and an exceeded budget is a contradiction. Sound
    // for any task order; unlike the time-tabling pass it reasons over variable demands/durations.
    private suspend fun SequenceScope<Boolean?>.energeticNaivePass(state: PropagationState): Boolean = try {
        energeticPrefixPass(state)
    } catch (_: CheckedLongOverflowException) {
        true
    }

    @Suppress("ReturnCount")
    private suspend fun SequenceScope<Boolean?>.energeticPrefixPass(state: PropagationState): Boolean {
        // Other factors can borrow the shared scheduling buffers while this pass is suspended.
        val ids = IntArrayList()
        for (i in 0 until n) {
            funded { state.checkFiniteWork() }
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            if (minDuration(state, i) > 0 && minHeight(state, i) >= 0) ids.add(i)
        }
        val m = ids.size
        if (m == 0) return true
        funded { state.checkFiniteWork() }
        val est = LongArray(m)
        val lct = LongArray(m)
        val heap = IntArray(m)
        var ordered = true
        for (k in 0 until m) {
            if (k != 0) funded { state.checkFiniteWork() }
            val i = ids[k]
            val domain = state.intDomains[starts[i]]
            est[k] = domain.min
            lct[k] = addExact(domain.max, maxDur(state, i))
            heap[k] = k
            if (k > 0 && lct[k] < lct[k - 1]) ordered = false
        }
        if (!ordered) {
            for (root in m / 2 - 1 downTo 0) siftCompletion(state, heap, lct, root, m)
        }
        val camax = capMax(state)
        var xMin = Long.MAX_VALUE
        var xMax = Long.MIN_VALUE
        var surface = 0L
        for (p in 0 until m) {
            funded { state.checkFiniteWork() }
            val k = if (ordered) p else heap[0]
            if (!ordered && p + 1 < m) {
                heap[0] = heap[m - p - 1]
                siftCompletion(state, heap, lct, 0, m - p - 1)
            }
            val i = ids[k]
            if (est[k] < xMin) xMin = est[k]
            if (lct[k] > xMax) xMax = lct[k]
            val len = subExact(xMax, xMin)
            if (len > 0L) {
                val availSurf = subExact(mulExact(len, camax), surface)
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
            if (surface > mulExact(subExact(xMax, xMin), camax)) {
                return fail(energyView(state, -1, OVERLOAD, xMin, xMax))
            }
        }
        return true
    }

    // A heap exposes the next completion without an uninterrupted merge tail. Position breaks ties
    // in the original task order, which determines the bounds each prefix can tighten.
    private suspend fun SequenceScope<Boolean?>.siftCompletion(
        state: PropagationState,
        heap: IntArray,
        lct: LongArray,
        root: Int,
        size: Int,
    ) = siftHeapDown(
        root, size,
        precedes = { a, b ->
            val i = heap[a]
            val j = heap[b]
            lct[i] < lct[j] || (lct[i] == lct[j] && i < j)
        },
        swap = { a, b ->
            val tmp = heap[a]
            heap[a] = heap[b]
            heap[b] = tmp
        },
        visit = { funded { state.checkFiniteWork() } },
    )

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
    private fun timeTableAndHeightPass(state: PropagationState, cap: Long): Boolean {
        val profile = state.schedulingBuffers().profile(n)
        var maxDemand = 0L
        var hasUnfixedStart = false
        for (i in 0 until n) {
            state.checkFiniteWork()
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
        if (resourceVars.isNotEmpty() && !pruneProfileHeights(state, profile, cap)) return false
        if (!hasUnfixedStart || profile.maxLevel <= cap - maxDemand) return true
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            val d = minDuration(state, i)
            val r = minHeight(state, i)
            if (d <= 0L || r <= 0L || profile.maxLevel <= cap - r) continue
            if (!shaveAgainstProfile(state, profile, i, d, r, cap)) return false
        }
        return true
    }

    private fun pruneProfileHeights(state: PropagationState, profile: MandatoryProfile, cap: Long): Boolean {
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            val start = state.intDomains[starts[i]]
            val lst = start.max
            val ect = saturatedAdd(start.min, minDuration(state, i))
            if (lst >= ect) continue
            val newUb = cap - (profile.maxLevelOver(lst, ect) - minHeight(state, i))
            if (!tightenMax(state, resourceVars[i], newUb) { intArrayOf(HEIGHT, i) }) return false
        }
        return true
    }

    // Apart from the pass, so that each compiles on its own.
    @Suppress("LongParameterList")
    private fun shaveAgainstProfile(
        state: PropagationState,
        profile: MandatoryProfile,
        i: Int,
        d: Long,
        r: Long,
        cap: Long,
    ): Boolean = shaveStart(state, profile, i, d, r, cap) { state.checkFiniteWork() }

    private fun edgeFindingPass(
        state: PropagationState,
        effDur: LongArray,
        effRes: LongArray,
        effCap: Long,
        reverse: Boolean = false,
    ): Boolean {
        if (n < 2 || effCap == 0L) return true
        val taskIds = state.activeIndices(n)
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            if (effDur[i] > 0 && effRes[i] > 0) taskIds.add(i)
        }
        val m = taskIds.size
        if (m < 2) return true

        val buffers = state.schedulingBuffers()
        val ests = buffers.starts(m)
        val lcts = buffers.completions(m)
        val energies = buffers.energies(m)
        try {
            for (i in 0 until m) {
                state.checkFiniteWork()
                val task = taskIds[i]
                val domain = state.intDomains[starts[task]]
                ests[i] = if (reverse) subExact(0, addExact(domain.max, effDur[task])) else domain.min
                lcts[i] = if (reverse) subExact(0, domain.min) else addExact(domain.max, effDur[task])
            }
            var totalEnergy = 0L
            for (i in 0 until m) {
                // Charged work paces learning and inprocessing, so the forward direction leaves this loop uncharged.
                if (reverse) state.checkFiniteWork()
                val task = taskIds[i]
                energies[i] = mulExact(effDur[task], effRes[task])
                totalEnergy = addExact(totalEnergy, energies[i])
            }
            if (!envelopesFit(effCap, ests, lcts, totalEnergy)) return true
        } catch (_: CheckedLongOverflowException) {
            return true
        }

        return scanEdgeWindows(state, effDur, effCap, reverse, taskIds, ests, lcts, energies, effRes)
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

    @Suppress("LongParameterList")
    private fun scanEdgeWindows(
        state: PropagationState,
        effDur: LongArray,
        effCap: Long,
        reverse: Boolean,
        taskIds: IntArrayList,
        ests: LongArray,
        lcts: LongArray,
        energies: LongArray,
        effRes: LongArray,
    ): Boolean {
        val m = taskIds.size
        val tree = state.schedulingBuffers().tree(m, effCap)
        val sorting = state.schedulingSort(m)
        val lctOrder = sorting.prepareSweep(tree, ests, lcts)
        var omegas: EdgeFindingOmegas? = null

        var k = 0
        while (k < m) {
            state.checkFiniteWork()
            val tau = lcts[lctOrder[k]]
            while (k < m && lcts[lctOrder[k]] == tau) {
                state.checkFiniteWork()
                val j = lctOrder[k]
                tree.activate(j, ests[j], energies[j])
                k++
            }
            val envTheta = tree.envOfTheta()
            if (envTheta > effCap * tau) return fail(state) { thetaOverload(reverse, tau) }
            for (ki in k until m) {
                state.checkFiniteWork()
                val i = lctOrder[ki]
                val envWith = tree.envIfActivated(i, ests[i], energies[i])
                if (envWith <= effCap * tau) continue
                val windows = omegas ?: EdgeFindingOmegas(
                    lctOrder, sorting.descendingStartRanks(lctOrder, ests), ests, lcts, energies,
                    state.schedulingBuffers().omegas(m),
                ).also { omegas = it }
                val task = taskIds[i]
                val newEst = windows.earliestStartAfter(k, effRes[task], effCap) ?: continue
                val omegaStart = windows.windowStart
                val omegaEnd = windows.windowEnd
                if (reverse) {
                    val newMax = try {
                        subExact(subExact(0, newEst), effDur[task])
                    } catch (_: CheckedLongOverflowException) {
                        continue
                    }
                    val tightened = tightenMax(state, starts[task], newMax) {
                        packed(REVERSE_EDGE, task, tau, omegaStart, omegaEnd)
                    }
                    if (!tightened) return false
                } else {
                    val tightened = tightenMin(state, starts[task], newEst) {
                        packed(EDGE, task, tau, omegaStart, omegaEnd)
                    }
                    if (!tightened) return false
                }
            }
        }
        return true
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
