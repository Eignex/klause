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
import com.eignex.klause.propagation.boolPinnedAt
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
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
        } else View(state, atTrail, atLevel).run {
            explainPayload(payload)
            literals()
        }

    private fun View.explainPayload(p: IntArray) {
        when (p[0]) {
            TIME_TABLE -> shaveReason(p[1], lower = p[2] == 1, unpack(p, 3))
            EDGE -> edgeReason(p[1], tau = unpack(p, 2))
            REVERSE_EDGE -> {
                for (v in intVars) domainOf(v)
                for (i in 0 until n) if (present(i)) task(i)
            }
            ENERGY -> energyReason(p[1], kind = p[2], xMin = unpack(p, 3), xMax = unpack(p, 5))
            else -> heightReason(p[1])
        }
    }

    private fun now(state: PropagationState) = View(state, state.undo.size, state.currentLevel)

    // A deduction's reason, recorded for `explain` to build from `payload` if analysis reads it.
    private fun reasonFor(state: PropagationState, payload: IntArray): IntArray? = when {
        state.currentLevel == 0 -> null

        state.undoLogging -> state.lazyReason(payload)

        else -> now(state).run {
            explainPayload(payload)
            literals()
        }
    }

    private fun fail(state: PropagationState, build: View.() -> Unit): Boolean {
        state.propagatorFailures[this] = now(state).run {
            build()
            literals()
        }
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
        // The energetic and profile-height passes do not need a fixed duration/demand/capacity snapshot, so
        // they are the only filtering that fires while those are still ranges.
        if (!energeticNaivePass(state)) return false
        if (!profileHeightPass(state)) return false
        val eff = effectiveSnapshot(state) ?: return true
        val effDur = eff.dur
        val effRes = eff.res
        val effCap = eff.cap
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            if (effDur[i] > 0 && effRes[i] > effCap) {
                return fail(state) {
                    task(i)
                    durGe(i, 1)
                    resGe(i, effCap + 1)
                    capLe(effRes[i] - 1)
                }
            }
        }
        if (!edgeFindingPass(state, effDur, effRes, effCap)) return false
        if (!edgeFindingPass(state, effDur, effRes, effCap, reverse = true)) return false
        val profile = MandatoryProfile()
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            val d = effDur[i]
            val r = effRes[i]
            if (d == 0L || r == 0L) continue
            val dom = state.intDomains[starts[i]]
            profile.addTask(lst = dom.max, ect = dom.min + d, resource = r)
        }
        if (!profile.build(effCap)) return fail(state) { overloadAt(profile.overloadTime, -1) }
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            val d = effDur[i]
            val r = effRes[i]
            if (d == 0L || r == 0L) continue
            val v = starts[i]
            val dom = state.intDomains[v]
            if (dom.min == dom.max) continue
            val oldMin = dom.min
            val oldMax = dom.max
            val lstI = oldMax
            val ectI = oldMin + d
            val ownsMandatory = lstI < ectI
            var newMin = oldMin
            while (newMin <= state.intDomains[v].max) {
                state.checkFiniteWork()
                if (profile.overloadsAt(newMin, newMin + d, r, effCap, ownsMandatory, lstI, ectI)) {
                    newMin++
                } else {
                    break
                }
            }
            if (newMin != oldMin && !tightenMin(state, v, newMin) { packed(TIME_TABLE, i, 1, newMin) }) return false
            var newMax = state.intDomains[v].max
            while (newMax >= state.intDomains[v].min) {
                state.checkFiniteWork()
                if (profile.overloadsAt(newMax, newMax + d, r, effCap, ownsMandatory, lstI, ectI)) {
                    newMax--
                } else {
                    break
                }
            }
            if (newMax != oldMax && !tightenMax(state, v, newMax) { packed(TIME_TABLE, i, 0, newMax) }) return false
        }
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

    // Profile-based resource-height pruning. A mandatory profile built
    // from each present task's compulsory part `[start.max, start.min + minDur)` at its *minimum*
    // demand bounds how tall a task spanning a peak may be: `height ≤ capacity − (peak − ownMin)`.
    // Sharper than the energetic area bound at a tall, narrow compulsory peak inside a long window.
    // Bounds-only on min demands, so it is sound while heights are still ranges.
    @Suppress("ReturnCount")
    private fun profileHeightPass(state: PropagationState): Boolean {
        if (resourceVars.isEmpty()) return true
        val cap = capMax(state)
        val profile = MandatoryProfile()
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            val lst = state.intDomains[starts[i]].max
            val ect = state.intDomains[starts[i]].min + minDur(state, i)
            val h = minHeight(state, i)
            if (lst < ect && h > 0) profile.addTask(lst, ect, h)
        }
        if (!profile.build(cap)) return fail(state) { overloadAt(profile.overloadTime, -1) }
        for (i in 0 until n) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            val lst = state.intDomains[starts[i]].max
            val ect = state.intDomains[starts[i]].min + minDur(state, i)
            if (lst >= ect) continue
            val newUb = cap - (profile.maxLevelOver(lst, ect) - minHeight(state, i))
            if (!tightenMax(state, resourceVars[i], newUb) { intArrayOf(HEIGHT, i) }) return false
        }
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
        try {
            for (i in 0 until m) {
                state.checkFiniteWork()
                val task = taskIds[i]
                val domain = state.intDomains[starts[task]]
                ests[i] = if (reverse) subExact(0, addExact(domain.max, effDur[task])) else domain.min
                lcts[i] = if (reverse) subExact(0, domain.min) else addExact(domain.max, effDur[task])
            }
        } catch (_: CheckedLongOverflowException) {
            return true
        }
        val energies = buffers.energies(m)
        for (i in 0 until m) {
            val task = taskIds[i]
            energies[i] = effDur[task] * effRes[task]
        }
        if (reverse) {
            try {
                var totalEnergy = 0L
                for (i in 0 until m) {
                    state.checkFiniteWork()
                    totalEnergy = addExact(totalEnergy, mulExact(effDur[taskIds[i]], effRes[taskIds[i]]))
                    if (mulExact(effCap, ests[i]) <= CumulativeThetaTree.NO_ENV) return true
                    addExact(mulExact(effCap, lcts[i]), totalEnergy)
                }
                val width = subExact(lcts.max(), ests.min())
                addExact(mulExact(effCap, width), totalEnergy)
                addExact(mulExact(effCap, ests.max()), totalEnergy)
            } catch (_: CheckedLongOverflowException) {
                return true
            }
        }

        return scanEdgeWindows(state, effDur, effCap, reverse, taskIds, ests, lcts, energies, effRes)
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
                if (reverse) {
                    for (v in intVars) domainOf(v)
                    for (i in 0 until n) if (present(i)) task(i)
                } else {
                    thetaOverload(tau)
                }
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
                if (reverse) {
                    val newMax = try {
                        subExact(subExact(0, newEst), effDur[task])
                    } catch (_: CheckedLongOverflowException) {
                        continue
                    }
                    if (!tightenMax(state, starts[task], newMax) { intArrayOf(REVERSE_EDGE) }) return false
                } else {
                    if (!tightenMin(state, starts[task], newEst) { packed(EDGE, task, tau) }) return false
                }
            }
        }
        return true
    }

    // The tasks' bounds, demands and presence as of `atTrail`, with the literals a reason collects.
    private inner class View(val state: PropagationState, val atTrail: Int, val atLevel: Int) {
        private val seen = IntHashSet()
        private val out = IntArrayList()

        fun est(i: Int): Long = state.domainAt(starts[i], atTrail).min
        fun lst(i: Int): Long = state.domainAt(starts[i], atTrail).max
        fun durMin(i: Int): Long =
            if (durationVars.isEmpty()) durations[i] else state.domainAt(durationVars[i], atTrail).min

        fun durMax(i: Int): Long =
            if (durationVars.isEmpty()) durations[i] else state.domainAt(durationVars[i], atTrail).max

        fun resMin(i: Int): Long =
            if (resourceVars.isEmpty()) resources[i] else state.domainAt(resourceVars[i], atTrail).min

        fun resMax(i: Int): Long =
            if (resourceVars.isEmpty()) resources[i] else state.domainAt(resourceVars[i], atTrail).max

        fun capMax(): Long = if (capacityVar < 0) capacity else state.domainAt(capacityVar, atTrail).max

        fun present(i: Int): Boolean {
            if (presents.isEmpty()) return true
            val lit = presents[i]
            val v = Lit.variable(lit)
            return state.boolPinnedAt(v, atTrail) && state.boolValues[v] == Lit.isPositive(lit)
        }

        private fun add(lit: Int) {
            if (lit != Lit.NONE && seen.add(lit)) out.add(lit)
        }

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
            startGe(k, t - durMin(k) + 1)
        }

        private fun coversPoint(k: Int, t: Long): Boolean =
            present(k) && durMin(k) > 0 && resMin(k) > 0 && lst(k) <= t && t < est(k) + durMin(k)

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
                if (lower) startGe(i, bound - d) else startLe(i, bound + d)
                overloadAt(t, i, capMax() - r)
                return
            }
            val lo: Long
            val hi: Long
            if (lower) {
                startGe(i, old)
                lo = old
                hi = bound + d - 2
            } else {
                startLe(i, old)
                lo = bound + 1
                hi = old + d - 1
            }
            for (k in 0 until n) {
                if (k == i || !present(k) || durMin(k) == 0L || resMin(k) == 0L) continue
                val partLo = lst(k)
                val partHi = est(k) + durMin(k) - 1
                if (partLo > partHi || partHi < lo || partLo > hi) continue
                task(k)
                durGe(k, durMin(k))
                resGe(k, resMin(k))
                startLe(k, partLo)
                startGe(k, partHi - durMin(k) + 1)
            }
            capLe(capMax())
        }

        private fun lct(k: Int): Long = lst(k) + durMin(k)
        private fun energy(k: Int): Long = durMin(k) * resMin(k)

        private fun theta(tau: Long, except: Int): IntArray {
            val tasks = IntArrayList()
            for (k in 0 until n) {
                if (k != except && present(k) && durMin(k) > 0 && resMin(k) > 0 && lct(k) <= tau) tasks.add(k)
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

        // The est-suffix of `set` that maximizes `C·est + energy`, as its threshold and members.
        private fun envelopeSubset(set: IntArray, cap: Long): Pair<Long, IntArray> {
            val order = argsortBy(set.size) { a, b -> est(set[b]).compareTo(est(set[a])) }
            val sorted = IntArray(set.size) { set[order[it]] }
            var energy = 0L
            var best = Long.MIN_VALUE
            var bestEst = 0L
            for (x in sorted) {
                energy += energy(x)
                val env = cap * est(x) + energy
                if (env > best) {
                    best = env
                    bestEst = est(x)
                }
            }
            val subset = IntArrayList()
            for (x in sorted) if (est(x) >= bestEst) subset.add(x)
            return bestEst to subset.toIntArray()
        }

        // The tasks completing by `tau` carry more energy than the capacity can place after their threshold.
        fun thetaOverload(tau: Long) {
            val (e, subset) = envelopeSubset(theta(tau, -1), capMax())
            for (k in subset) inWindow(k, e, tau)
            capLe(capMax())
        }

        // `i` ends after every task of a set completing by `tau`: with it, an est-suffix of the set overflows the
        // capacity up to `tau`. Its new earliest start is the one an est-suffix of that set's energy beyond what
        // fits beside `i` forces.
        fun edgeReason(i: Int, tau: Long) {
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
            val order = argsortBy(theta.size) { a, b -> est(theta[b]).compareTo(est(theta[a])) }
            val byEstDesc = IntArray(theta.size) { theta[order[it]] }
            var energy = 0L
            var windowEnd = Long.MIN_VALUE
            var best = Long.MIN_VALUE
            var bestAt = -1
            var bestEnd = 0L
            for ((p, x) in byEstDesc.withIndex()) {
                energy += energy(x)
                windowEnd = maxOf(windowEnd, lct(x))
                val rest = energy - (cap - c) * (windowEnd - est(x))
                if (rest <= 0L) continue
                val b = est(x) + (rest + c - 1L) / c
                if (b > best) {
                    best = b
                    bestAt = p
                    bestEnd = windowEnd
                }
            }
            if (bestAt < 0) return
            // The bound rests on this set's own window, so its members are cited as ending by its own latest
            // completion, not merely by tau.
            val from = est(byEstDesc[bestAt])
            for (p in 0..bestAt) inWindow(byEstDesc[p], from, bestEnd)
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
            val hi = est(i) + durMin(i) - 1
            var peak = lo
            var peakLoad = Long.MIN_VALUE
            val points = (0 until n).filter { it != i && present(it) }
                .flatMap { listOf(lst(it), est(it) + durMin(it) - 1) }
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
            startGe(i, peak - durMin(i) + 1)
            for (k in 0 until n) if (k != i && coversPoint(k, peak)) covers(k, peak)
            capLe(capMax())
        }

        fun literals(): IntArray = out.toIntArray()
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

        fun packed(kind: Int, a: Int, b: Int, value: Long) =
            intArrayOf(kind, a, b, (value ushr 32).toInt(), value.toInt())

        fun packed(kind: Int, a: Int, value: Long) = intArrayOf(kind, a, (value ushr 32).toInt(), value.toInt())

        fun packed(kind: Int, a: Int, b: Int, x: Long, y: Long) =
            intArrayOf(kind, a, b, (x ushr 32).toInt(), x.toInt(), (y ushr 32).toInt(), y.toInt())

        fun unpack(payload: IntArray, at: Int): Long =
            (payload[at].toLong() shl 32) or (payload[at + 1].toLong() and 0xFFFFFFFFL)
    }
}
