package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.factor.scheduling.internals.CumulativeEff
import com.eignex.klause.factor.scheduling.internals.CumulativeThetaTree
import com.eignex.klause.factor.scheduling.internals.EdgeFindingOmegas
import com.eignex.klause.factor.scheduling.internals.MandatoryProfile
import com.eignex.klause.factor.scheduling.internals.schedulingBuffers
import com.eignex.klause.factor.scheduling.internals.schedulingSort
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.lazyReason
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
    val intVars: IntArray,
    private val starts: IntArray,
    private val durations: LongArray,
    private val resources: LongArray,
    private val capacity: Long,
    private val presents: IntArray,
    private val durationVars: IntArray,
    private val resourceVars: IntArray,
    private val capacityVar: Int,
    private val n: Int,
    private val unarySubset: HighDemandUnarySubset? = null,
) : InterruptiblePropagator {

    override fun interrupted(state: PropagationState, factorId: Int) {
        state.propagatorFailures.remove(this)
        unarySubset?.clearFailure(state)
    }

    override val expensiveBake: Boolean get() = true

    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this] ?: OptionalPresence.withPresencePremises(
            presents,
            state,
            collectLinearTightenAntecedents(state, intVars, excludeIdx = -1, extraLit = 0),
        )

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        if (payload[0] == HighDemandUnarySubset.REASON_TAG) {
            requireNotNull(unarySubset).explain(state, factorId, payload, atTrail, atLevel)
        } else View(state, atTrail, atLevel).apply { explainPayload(payload) }.literals()

    private fun View.explainPayload(p: IntArray) {
        when (p[0]) {
            TIME_TABLE -> shaveReason(p[1], lower = p[2] == 1, unpack(p, 3))
            EDGE -> edgeReason(p[1], tau = unpack(p, 2), omegaStart = unpack(p, 4), omegaEnd = unpack(p, 6))
            REVERSE_EDGE -> reverseEdgeReason(
                p[1],
                tau = unpack(p, 2),
                omegaStart = unpack(p, 4),
                omegaEnd = unpack(p, 6),
            )
            ENERGY -> energyReason(p[1], kind = p[2], xMin = unpack(p, 3), xMax = unpack(p, 5))
            else -> heightReason(p[1])
        }
    }

    private fun now(state: PropagationState) = View(state, state.undo.size, state.currentLevel)

    // A deduction's reason, recorded for `explain` to build from `payload` if analysis reads it.
    private fun reasonFor(state: PropagationState, payload: IntArray): IntArray? = when {
        state.currentLevel == 0 -> null

        state.undoLogging -> state.lazyReason(payload)

        else -> now(state).apply { explainPayload(payload) }.literals()
    }

    private fun fail(state: PropagationState, build: View.() -> Unit): Boolean {
        state.propagatorFailures[this] = now(state).apply(build).literals()
        return false
    }

    // Tightening variable `v` failed against its other bound or a hole: the deduction's reason plus `v`'s domain.
    private fun failTighten(state: PropagationState, v: Int, payload: IntArray): Boolean = fail(state) {
        explainPayload(payload)
        domainOf(v)
    }

    private inline fun tightenMin(state: PropagationState, v: Int, bound: Long, build: () -> IntArray): Boolean {
        if (bound <= state.intDomains[v].min) return true
        val payload = build()
        return state.tightenIntMin(v, bound, reasonFor(state, payload)) || failTighten(state, v, payload)
    }

    private inline fun tightenMax(state: PropagationState, v: Int, bound: Long, build: () -> IntArray): Boolean {
        if (bound >= state.intDomains[v].max) return true
        val payload = build()
        return state.tightenIntMax(v, bound, reasonFor(state, payload)) || failTighten(state, v, payload)
    }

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
        // Energetic reasoning, single-task demand checks, profile-height pruning, and time-tabling all operate
        // on minimum durations/demands and maximum capacity, so they filter before waiting for fixed snapshots
        // and catch easy profile conflicts before Θ-tree edge-finding.
        if (!energeticNaivePass(state)) return false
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

    private fun minDur(state: PropagationState, i: Int): Long =
        if (durationVars.isEmpty()) durations[i] else state.intDomains[durationVars[i]].min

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
    private fun energeticNaivePass(state: PropagationState): Boolean = try {
        energeticPrefixPass(state)
    } catch (_: CheckedLongOverflowException) {
        true
    }

    @Suppress("ReturnCount")
    private fun energeticPrefixPass(state: PropagationState): Boolean {
        val ids = state.activeIndices(n)
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            if (minDur(state, i) > 0 && minHeight(state, i) >= 0) ids.add(i)
        }
        val m = ids.size
        if (m == 0) return true
        val buffers = state.schedulingBuffers()
        val est = buffers.starts(m)
        val lct = buffers.completions(m)
        for (k in 0 until m) {
            val i = ids[k]
            val domain = state.intDomains[starts[i]]
            est[k] = domain.min
            lct[k] = addExact(domain.max, maxDur(state, i))
        }
        val order = state.schedulingSort(m).byTime(lct)
        val camax = capMax(state)
        var xMin = Long.MAX_VALUE
        var xMax = Long.MIN_VALUE
        var surface = 0L
        for (p in 0 until m) {
            state.checkFiniteWork()
            val k = order[p]
            val i = ids[k]
            if (est[k] < xMin) xMin = est[k]
            if (lct[k] > xMax) xMax = lct[k]
            val len = subExact(xMax, xMin)
            if (len > 0L) {
                val availSurf = subExact(mulExact(len, camax), surface)
                if (availSurf < 0L) return fail(state) { energyReason(-1, OVERLOAD, xMin, xMax) }
                val md = minDur(state, i)
                if (resourceVars.isNotEmpty() && md > 0) {
                    val upper = availSurf / md
                    if (!tightenMax(state, resourceVars[i], upper) { packed(ENERGY, i, RESOURCE, xMin, xMax) }) {
                        return false
                    }
                }
                val mh = minHeight(state, i)
                if (durationVars.isNotEmpty() && mh > 0) {
                    val upper = availSurf / mh
                    if (!tightenMax(state, durationVars[i], upper) { packed(ENERGY, i, DURATION, xMin, xMax) }) {
                        return false
                    }
                }
                if (capacityVar >= 0) {
                    val required = surface / len + if (surface % len == 0L) 0L else 1L
                    if (!tightenMin(state, capacityVar, required) { packed(ENERGY, -1, CAPACITY, xMin, xMax) }) {
                        return false
                    }
                }
            }
            surface = addExact(surface, mulExact(minDur(state, i), minHeight(state, i)))
            if (surface > mulExact(subExact(xMax, xMin), camax)) {
                return fail(state) { energyReason(-1, OVERLOAD, xMin, xMax) }
            }
        }
        return true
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
            val d = minDur(state, i)
            val r = minHeight(state, i)
            if (d > 0L && r > cap) {
                return fail(state) {
                    task(i)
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
            val d = minDur(state, i)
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
            val ect = saturatedAdd(start.min, minDur(state, i))
            if (lst >= ect) continue
            val newUb = cap - (profile.maxLevelOver(lst, ect) - minHeight(state, i))
            if (!tightenMax(state, resourceVars[i], newUb) { intArrayOf(HEIGHT, i) }) return false
        }
        return true
    }

    @Suppress("LongParameterList", "ReturnCount")
    private fun shaveAgainstProfile(
        state: PropagationState,
        profile: MandatoryProfile,
        i: Int,
        d: Long,
        r: Long,
        cap: Long,
    ): Boolean {
        val v = starts[i]
        val dom = state.intDomains[v]
        if (dom.min == dom.max) return true
        val oldMin = dom.min
        val oldMax = dom.max
        val lstI = oldMax
        val ectI = saturatedAdd(oldMin, d)
        val ownsMandatory = lstI < ectI
        val foundMin = profile.earliestFeasibleStart(
            oldMin,
            oldMax,
            d,
            r,
            cap,
            ownsMandatory,
            lstI,
            ectI,
        ) { state.checkFiniteWork() }
        val newMin = profile.shavedBound
        if (!foundMin) return fail(state) { shaveConflictReason(i) }
        if (newMin != oldMin && !tightenMin(state, v, newMin) { packed(TIME_TABLE, i, 1, newMin) }) return false
        val curDom = state.intDomains[v]
        val curMin = curDom.min
        val curMax = curDom.max
        val foundMax = profile.latestFeasibleStart(
            curMax,
            curMin,
            d,
            r,
            cap,
            ownsMandatory,
            lstI,
            ectI,
        ) { state.checkFiniteWork() }
        val newMax = profile.shavedBound
        if (!foundMax) return fail(state) { shaveConflictReason(i) }
        if (newMax != curMax && !tightenMax(state, v, newMax) { packed(TIME_TABLE, i, 0, newMax) }) return false
        return true
    }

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
            if (envTheta > effCap * tau) return fail(state) {
                if (reverse) thetaOverloadRev(tau) else thetaOverload(tau)
            }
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

    // The tasks' bounds, demands and presence as of `atTrail`, with the literals a reason collects.
    private inner class View(val state: PropagationState, val atTrail: Int, val atLevel: Int) : ReasonLiterals() {
        fun est(i: Int): Long = state.domainAt(starts[i], atTrail).min
        fun lst(i: Int): Long = state.domainAt(starts[i], atTrail).max
        fun durMin(i: Int): Long =
            if (durationVars.isEmpty()) durations[i] else state.domainAt(durationVars[i], atTrail).min

        fun durMax(i: Int): Long =
            if (durationVars.isEmpty()) durations[i] else state.domainAt(durationVars[i], atTrail).max

        fun resMin(i: Int): Long =
            if (resourceVars.isEmpty()) resources[i] else state.domainAt(resourceVars[i], atTrail).min

        fun capMax(): Long = if (capacityVar < 0) capacity else state.domainAt(capacityVar, atTrail).max

        fun present(i: Int): Boolean = OptionalPresence.wasPresent(presents, i, state, atTrail)

        private fun bound(v: Int, lower: Boolean, need: Long) =
            add(state.boundLiteral(v, lower, need, atTrail, atLevel))

        fun startGe(i: Int, need: Long) = bound(starts[i], true, need)
        fun startLe(i: Int, need: Long) = bound(starts[i], false, need)
        fun durGe(i: Int, need: Long) {
            if (durationVars.isNotEmpty()) bound(durationVars[i], true, need)
        }

        fun durLe(i: Int, need: Long) {
            if (durationVars.isNotEmpty()) bound(durationVars[i], false, need)
        }

        fun resGe(i: Int, need: Long) {
            if (resourceVars.isNotEmpty()) bound(resourceVars[i], true, need)
        }

        fun resLe(i: Int, need: Long) {
            if (resourceVars.isNotEmpty()) bound(resourceVars[i], false, need)
        }

        fun capLe(need: Long) {
            if (capacityVar >= 0) bound(capacityVar, false, need)
        }

        fun task(i: Int) {
            if (presents.isNotEmpty()) add(Lit.negate(presents[i]))
        }

        fun domainOf(v: Int) {
            val d = state.domainAt(v, atTrail)
            bound(v, true, d.min)
            bound(v, false, d.max)
        }

        // Task `k` runs over time `t` with at least its least height.
        private fun covers(k: Int, t: Long) {
            task(k)
            durGe(k, durMin(k))
            resGe(k, resMin(k))
            startLe(k, t)
            startGe(k, startReaching(t, durMin(k)))
        }

        private fun coversPoint(k: Int, t: Long): Boolean =
            present(k) && durMin(k) > 0 && resMin(k) > 0 && lst(k) <= t && t <= lastTime(est(k), durMin(k))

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
            val r = resMin(i)
            durGe(i, d)
            resGe(i, r)
            val old = if (lower) est(i) else lst(i)
            val shift = if (lower) bound - old else old - bound
            val withinBounds = if (lower) bound <= lst(i) else bound >= est(i)
            if (shift <= d && withinBounds) {
                val t = if (lower) bound - 1 else bound + d
                if (lower) startGe(i, startReaching(t, d)) else startLe(i, t)
                overloadAt(t, i, capMax() - r)
                return
            }
            val lo: Long
            val hi: Long
            if (lower) {
                startGe(i, old)
                lo = old
                hi = lastTime(bound - 1, d)
            } else {
                startLe(i, old)
                lo = bound + 1
                hi = lastTime(old, d)
            }
            for (k in 0 until n) {
                if (k == i || !present(k) || durMin(k) <= 0L || resMin(k) <= 0L) continue
                val partLo = lst(k)
                val partHi = lastTime(est(k), durMin(k))
                if (partLo > partHi || partHi < lo || partLo > hi) continue
                task(k)
                durGe(k, durMin(k))
                resGe(k, resMin(k))
                startLe(k, partLo)
                startGe(k, startReaching(partHi, durMin(k)))
            }
            capLe(capMax())
        }

        // Every start in `i`'s current window is blocked by compulsory parts of other tasks.
        fun shaveConflictReason(i: Int) {
            task(i)
            val d = durMin(i)
            val r = resMin(i)
            durGe(i, d)
            resGe(i, r)
            val lo = est(i)
            val hi = lastTime(lst(i), d)
            startGe(i, lo)
            startLe(i, lst(i))
            for (k in 0 until n) {
                if (k == i || !present(k) || durMin(k) <= 0L || resMin(k) <= 0L) continue
                val partLo = lst(k)
                val partHi = lastTime(est(k), durMin(k))
                if (partLo > partHi || partHi < lo || partLo > hi) continue
                task(k)
                durGe(k, durMin(k))
                resGe(k, resMin(k))
                startLe(k, partLo)
                startGe(k, startReaching(partHi, durMin(k)))
            }
            capLe(capMax())
        }

        private fun lct(k: Int): Long = lst(k) + durMin(k)
        private fun estRev(k: Int): Long = -(lst(k) + durMin(k))
        private fun lctRev(k: Int): Long = -est(k)
        private fun energy(k: Int): Long = durMin(k) * resMin(k)

        private fun theta(tau: Long, except: Int): IntArray {
            val tasks = IntArrayList()
            for (k in 0 until n) {
                if (k != except && present(k) && durMin(k) > 0 && resMin(k) > 0 && lct(k) <= tau) tasks.add(k)
            }
            return tasks.toIntArray()
        }

        private fun thetaRev(tauRev: Long, except: Int): IntArray {
            val tasks = IntArrayList()
            for (k in 0 until n) {
                if (k != except && present(k) && durMin(k) > 0 && resMin(k) > 0 && lctRev(k) <= tauRev) tasks.add(k)
            }
            return tasks.toIntArray()
        }

        // Task `k` lies in the window from `from` to `tau` with at least its least energy.
        private fun inWindow(k: Int, from: Long, tau: Long) {
            task(k)
            durGe(k, durMin(k))
            durLe(k, durMin(k))
            resGe(k, resMin(k))
            startGe(k, from)
            startLe(k, tau - durMin(k))
        }

        // Task `k` lies in the reversed window `[fromRev, tauRev]`, i.e. `[-tauRev, -fromRev]` in forward time.
        private fun inWindowRev(k: Int, fromRev: Long, tauRev: Long) {
            task(k)
            durGe(k, durMin(k))
            durLe(k, durMin(k))
            resGe(k, resMin(k))
            startGe(k, -tauRev)
            startLe(k, -fromRev - durMin(k))
        }

        private fun envelopeSubset(set: IntArray, cap: Long): Pair<Long, IntArray> =
            maxEnvelopeSubset(set, cap, est = { est(it) }, energy = { energy(it) })

        private fun envelopeSubsetRev(set: IntArray, cap: Long): Pair<Long, IntArray> =
            maxEnvelopeSubset(set, cap, est = { estRev(it) }, energy = { energy(it) })

        // The tasks completing by `tau` carry more energy than the capacity can place after their threshold.
        fun thetaOverload(tau: Long) {
            val (e, subset) = envelopeSubset(theta(tau, -1), capMax())
            for (k in subset) inWindow(k, e, tau)
            capLe(capMax())
        }

        fun thetaOverloadRev(tauRev: Long) {
            val (eRev, subset) = envelopeSubsetRev(thetaRev(tauRev, -1), capMax())
            for (k in subset) inWindowRev(k, eRev, tauRev)
            capLe(capMax())
        }

        // `i` ends after every task of a set completing by `tau`: with it, an est-suffix of the set overflows the
        // capacity up to `tau`. Its new earliest start is forced by the subset of that set lying inside
        // `[omegaStart, omegaEnd]`, whose energy beyond what fits beside `i` must run before `i` starts.
        fun edgeReason(i: Int, tau: Long, omegaStart: Long, omegaEnd: Long) {
            val cap = capMax()
            val c = resMin(i)
            task(i)
            durGe(i, durMin(i))
            resGe(i, c)
            resLe(i, c)
            capLe(cap)
            val theta = theta(tau, i)
            val (e1, overflow) = envelopeSubset(theta + i, cap)
            for (k in overflow) if (k == i) startGe(i, e1) else inWindow(k, e1, tau)
            // Recording the winning omega window preserves soundness across tied earliest starts and mid-pass
            // tightenings of earlier tasks, whose updated starts could otherwise reorder `theta`.
            for (k in theta) {
                if (est(k) >= omegaStart && lct(k) <= omegaEnd) inWindow(k, omegaStart, omegaEnd)
            }
        }

        // Mirrored edge-finding bound: `i` starts before every task of the reversed set completing by `tau`, and
        // the subset in `[omegaStart, omegaEnd]` forces `i`'s latest completion.
        fun reverseEdgeReason(i: Int, tau: Long, omegaStart: Long, omegaEnd: Long) {
            val cap = capMax()
            val c = resMin(i)
            val d = durMin(i)
            task(i)
            durGe(i, d)
            durLe(i, d)
            resGe(i, c)
            resLe(i, c)
            capLe(cap)
            val theta = thetaRev(tau, i)
            val (e1, overflow) = envelopeSubsetRev(theta + i, cap)
            for (k in overflow) if (k == i) startLe(i, -e1 - d) else inWindowRev(k, e1, tau)
            for (k in theta) {
                if (estRev(k) >= omegaStart && lctRev(k) <= omegaEnd) inWindowRev(k, omegaStart, omegaEnd)
            }
        }

        // The tasks inside `[xMin, xMax]` carry their least energy there: it bounds `i`'s height or duration by
        // what is left (`kind`), the capacity from below, or overloads the window.
        fun energyReason(i: Int, kind: Int, xMin: Long, xMax: Long) {
            for (k in 0 until n) {
                if (k == i || !present(k) || durMin(k) <= 0 || resMin(k) < 0) continue
                if (est(k) < xMin || lst(k) + durMax(k) > xMax) continue
                task(k)
                startGe(k, xMin)
                startLe(k, xMax - durMax(k))
                durLe(k, durMax(k))
                durGe(k, durMin(k))
                resGe(k, resMin(k))
            }
            if (kind != CAPACITY) capLe(capMax())
            if (i < 0) return
            task(i)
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
            task(i)
            durGe(i, durMin(i))
            startLe(i, peak)
            startGe(i, startReaching(peak, durMin(i)))
            for (k in 0 until n) if (k != i && coversPoint(k, peak)) covers(k, peak)
            capLe(capMax())
        }
    }

    private companion object {
        const val TIME_TABLE = 0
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
