package com.eignex.klause.localsearch.factor.scheduling

import com.eignex.klause.factor.scheduling.CUMULATIVE_MAX_DENSE_SLOTS
import com.eignex.klause.factor.scheduling.CUMULATIVE_MAX_DURATION_REPAIRS
import com.eignex.klause.factor.scheduling.CUMULATIVE_MAX_EVENT_SWAP_TRIALS
import com.eignex.klause.factor.scheduling.CUMULATIVE_MAX_START_REPAIR_TASKS
import com.eignex.klause.factor.scheduling.CUMULATIVE_MAX_SWAPS
import com.eignex.klause.factor.scheduling.CUMULATIVE_START_REPAIR_TARGETS
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.SCHEDULING_STRUCTURED_SWAP_CAP
import com.eignex.klause.factor.scheduling.SCHEDULING_SWAP_ATTEMPT_STRIDE
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.randomValue
import com.eignex.klause.localsearch.ChannelingSink
import com.eignex.klause.localsearch.ConditionalProductRepair
import com.eignex.klause.localsearch.FunctionalObjective
import com.eignex.klause.localsearch.LiteralIntDefinition
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.OptionalPresence
import com.eignex.klause.localsearch.RefinedViolationInvariant
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.localsearch.cumulativeOverageFraction
import com.eignex.klause.localsearch.factor.CountedInvariant
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.klause.localsearch.factor.scheduling.internals.CumulativeEventProfile
import com.eignex.klause.localsearch.factor.scheduling.internals.CumulativeLsState
import com.eignex.klause.localsearch.factor.scheduling.internals.CumulativeRepairCursors
import com.eignex.klause.localsearch.factor.scheduling.internals.applyCumulativeCapacityDelta
import com.eignex.klause.localsearch.factor.scheduling.internals.applyCumulativeDurDelta
import com.eignex.klause.localsearch.factor.scheduling.internals.applyCumulativeFootprintMove
import com.eignex.klause.localsearch.factor.scheduling.internals.applyCumulativeResDelta
import com.eignex.klause.localsearch.factor.scheduling.internals.applyCumulativeStartDelta
import com.eignex.klause.localsearch.factor.scheduling.internals.cumulativeCapacityDelta
import com.eignex.klause.localsearch.factor.scheduling.internals.cumulativeOverage
import com.eignex.klause.localsearch.factor.scheduling.internals.simulateCumulativeDurDelta
import com.eignex.klause.localsearch.factor.scheduling.internals.simulateCumulativeResDelta
import com.eignex.klause.localsearch.factor.scheduling.internals.simulateCumulativeStartDelta
import com.eignex.klause.localsearch.positiveScaledBinaryDefinition
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Move.IntSet
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import kotlin.math.max
import kotlin.math.min

internal fun Cumulative.duration(state: LocalSearchState, task: Int): Long =
    if (durationVars.isEmpty()) durations[task] else state.assignment.intValue(durationVars[task])

internal fun Cumulative.demand(state: LocalSearchState, task: Int): Long =
    if (resourceVars.isEmpty()) resources[task] else state.assignment.intValue(resourceVars[task])

internal fun Cumulative.present(state: LocalSearchState, task: Int): Boolean =
    OptionalPresence.isPresentInAssignment(presents, task, state)

internal class CumulativeInvariant(private val factor: Cumulative) : CountedInvariant(), RefinedViolationInvariant {
    private val starts = factor.starts
    private val durationVars = factor.durationVars
    private val resourceVars = factor.resourceVars
    private val capacityVar = factor.capacityVar
    private val presents = factor.presents
    private val n = factor.n
    private val aliases = factor.aliasedTasks
    private val repeatedPresence = factor.repeatedPresenceVars

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val horizon = denseHorizon(state)
        if (horizon == null) {
            // Event storage scales with tasks rather than horizon span and still grades the full footprint.
            val profile = CumulativeEventProfile()
            state.refPayload[factorId] = profile
            state.intPayload[factorId] = eventOverage(state, profile, commitPeak = true)
            return
        }
        val usage = LongArray(horizon.slots)
        for (i in 0 until n) {
            if (!factor.present(state, i)) continue
            val s = state.assignment.intValue(starts[i])
            val d = factor.duration(state, i)
            val r = factor.demand(state, i)
            if (d <= 0 || r <= 0) continue
            val from = (s - horizon.start).toInt()
            val to = from + d.toInt()
            for (t in from until to) usage[t] += r
        }
        val cap = if (capacityVar < 0) factor.capacity else state.assignment.intValue(capacityVar)
        val ov = cumulativeOverage(usage, cap)
        val ls = CumulativeLsState(horizon.start, usage, ov, cap)
        state.refPayload[factorId] = ls
        state.intPayload[factorId] = clampOverage(ov)
    }

    private inline fun eventOverage(
        state: LocalSearchState,
        profile: CumulativeEventProfile,
        commitPeak: Boolean = false,
        intValue: (Int) -> Long = { state.assignment.intValue(it) },
        flippedBool: Int = -1,
    ): Int {
        val checkWork = if (commitPeak) null else state::checkScoringWork
        profile.clear()
        for (i in 0 until n) {
            checkWork?.invoke()
            val present = factor.present(state, i)
            val flipsPresence = presents.isNotEmpty() && Lit.variable(presents[i]) == flippedBool
            if (present == flipsPresence) continue
            val duration = if (durationVars.isEmpty()) factor.durations[i] else intValue(durationVars[i])
            val demand = if (resourceVars.isEmpty()) factor.resources[i] else intValue(resourceVars[i])
            profile.addTask(intValue(starts[i]), duration, demand)
        }
        return profile.overage(if (capacityVar < 0) factor.capacity else intValue(capacityVar), commitPeak, checkWork)
    }

    private fun refreshEventOverage(state: LocalSearchState, factorId: Int, profile: CumulativeEventProfile) {
        state.intPayload[factorId] = eventOverage(state, profile, commitPeak = true)
    }

    // A wide profile can exceed 32 bits; overage is non-negative, so saturating keeps `> 0` / `== 0` exact.
    private fun clampOverage(ov: Long): Int = ov.coerceAtMost(Int.MAX_VALUE.toLong()).toInt()

    private fun overageDegree(state: LocalSearchState, overage: Long): Int =
        compressViolation(clampOverage(overage).toLong(), state.violationSoftCap)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val after = overageAfterIntSet(state, factorId, intVar, newValue)
        if (after < 0L) return 0
        return overageDegree(state, after) - violationDegree(state, factorId)
    }

    override fun refinedDeltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Double =
        refinedDelta(state, factorId, overageAfterIntSet(state, factorId, intVar, newValue))

    private fun refinedDelta(state: LocalSearchState, factorId: Int, after: Long): Double {
        if (after < 0L) return 0.0
        val beforeRaw = state.intPayload[factorId]
        val afterRaw = clampOverage(after)
        val degDelta = overageDegree(state, afterRaw.toLong()) - overageDegree(state, beforeRaw.toLong())
        val fracDelta = cumulativeOverageFraction(afterRaw, state.violationSoftCap) -
            cumulativeOverageFraction(beforeRaw, state.violationSoftCap)
        return degDelta.toDouble() + fracDelta
    }

    // Returns the exact post-move overage, or -1L when the variable value is unchanged.
    private fun overageAfterIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Long {
        val oldVal = state.assignment.intValue(intVar)
        if (oldVal == newValue) return -1L
        val profile = state.refPayload[factorId]
        if (profile is CumulativeEventProfile) {
            return eventOverage(state, profile, intValue = { variable ->
                if (variable == intVar) newValue else state.assignment.intValue(variable)
            }).toLong()
        }
        val ls = profile as CumulativeLsState
        val alias = aliases[intVar]
        var delta = 0L
        when {
            alias != null -> return ls.overageAfter { reverse ->
                if (reverse) applyAliasedIntSet(state, ls, intVar, newValue, oldVal, alias)
                else applyAliasedIntSet(state, ls, intVar, oldVal, newValue, alias)
            }

            intVar == capacityVar -> delta = cumulativeCapacityDelta(ls, newValue)

            else -> onLoadedRole(
                state,
                intVar,
                onStart = { d, r -> delta = simulateCumulativeStartDelta(ls, oldVal, newValue, d, r) },
                onDuration = { s, r -> delta = simulateCumulativeDurDelta(ls, s, oldVal, newValue, r) },
                onResource = { s, d -> delta = simulateCumulativeResDelta(ls, s, d, oldVal, newValue) },
            )
        }
        return ls.overage + delta
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        val newValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return
        val profile = state.refPayload[factorId]
        if (profile is CumulativeEventProfile) return refreshEventOverage(state, factorId, profile)
        val ls = profile as CumulativeLsState
        val alias = aliases[intVar]
        when {
            alias != null -> applyAliasedIntSet(state, ls, intVar, oldValue, newValue, alias)
            intVar == capacityVar -> applyCumulativeCapacityDelta(ls, newValue)

            else -> onLoadedRole(
                state,
                intVar,
                onStart = { d, r -> applyCumulativeStartDelta(ls, oldValue, newValue, d, r) },
                onDuration = { s, r -> applyCumulativeDurDelta(ls, s, oldValue, newValue, r) },
                onResource = { s, d -> applyCumulativeResDelta(ls, s, d, oldValue, newValue) },
            )
        }
        state.intPayload[factorId] = clampOverage(ls.overage)
    }

    // Hands [intVar]'s only role to its callback, with the task's other two values, unless the task adds no load.
    private inline fun onLoadedRole(
        state: LocalSearchState,
        intVar: Int,
        onStart: (duration: Long, resource: Long) -> Unit,
        onDuration: (start: Long, resource: Long) -> Unit,
        onResource: (start: Long, duration: Long) -> Unit,
    ) {
        val sp = factor.startPosOf(intVar)
        if (sp >= 0) {
            if (!factor.present(state, sp)) return
            val d = factor.duration(state, sp)
            val r = factor.demand(state, sp)
            if (d > 0 && r > 0) onStart(d, r)
            return
        }
        val dp = factor.durPosOf(intVar)
        if (dp >= 0) {
            if (!factor.present(state, dp)) return
            val r = factor.demand(state, dp)
            if (r > 0) onDuration(state.assignment.intValue(starts[dp]), r)
            return
        }
        val rp = factor.resPosOf(intVar)
        if (rp < 0 || !factor.present(state, rp)) return
        val d = factor.duration(state, rp)
        if (d > 0) onResource(state.assignment.intValue(starts[rp]), d)
    }

    private fun applyAliasedIntSet(
        state: LocalSearchState,
        ls: CumulativeLsState,
        intVar: Int,
        oldValue: Long,
        newValue: Long,
        tasks: IntArray,
    ) {
        // Substitute every role from the same before/after assignment; role precedence would strand aliases.
        for (task in tasks) {
            moveFootprint(
                state, ls, task,
                before = { if (it == intVar) oldValue else state.assignment.intValue(it) },
                after = { if (it == intVar) newValue else state.assignment.intValue(it) },
            )
        }
        if (intVar == capacityVar) applyCumulativeCapacityDelta(ls, newValue)
    }

    // Moves the load of [task] from the variable values [before] reads to those [after] reads.
    private inline fun moveFootprint(
        state: LocalSearchState,
        ls: CumulativeLsState,
        task: Int,
        before: (Int) -> Long,
        after: (Int) -> Long,
    ) {
        if (!factor.present(state, task)) return
        applyCumulativeFootprintMove(
            ls, before(starts[task]), after(starts[task]),
            oldDuration = if (durationVars.isEmpty()) factor.durations[task] else before(durationVars[task]),
            newDuration = if (durationVars.isEmpty()) factor.durations[task] else after(durationVars[task]),
            oldResource = if (resourceVars.isEmpty()) factor.resources[task] else before(resourceVars[task]),
            newResource = if (resourceVars.isEmpty()) factor.resources[task] else after(resourceVars[task]),
        )
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val after = overageAfterBoolFlip(state, factorId, boolVar)
        if (after < 0L) return 0
        return overageDegree(state, after) - violationDegree(state, factorId)
    }

    override fun refinedDeltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Double =
        refinedDelta(state, factorId, overageAfterBoolFlip(state, factorId, boolVar))

    private fun overageAfterBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Long {
        if (presents.isEmpty()) return -1L
        val profile = state.refPayload[factorId]
        if (profile is CumulativeEventProfile) {
            return eventOverage(state, profile, flippedBool = boolVar).toLong()
        }
        val ls = profile as CumulativeLsState
        if (boolVar in repeatedPresence) {
            return ls.overageAfter { reverse -> togglePresenceFootprints(state, ls, boolVar, reverse) }
        }
        var delta = 0L
        forEachPresenceChange(state, boolVar, reverse = false) { start, duration, old, new ->
            delta += simulateCumulativeResDelta(ls, start, duration, old, new)
        }
        return ls.overage + delta
    }

    private inline fun forEachPresenceChange(
        state: LocalSearchState,
        boolVar: Int,
        reverse: Boolean,
        change: (start: Long, duration: Long, old: Long, new: Long) -> Unit,
    ) {
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val d = factor.duration(state, i)
            val r = factor.demand(state, i)
            if (d <= 0 || r <= 0) continue
            val old = if (factor.present(state, i) != reverse) r else 0L
            change(state.assignment.intValue(starts[i]), d, old, r - old)
        }
    }

    private fun togglePresenceFootprints(
        state: LocalSearchState, ls: CumulativeLsState, boolVar: Int, reverse: Boolean,
    ) {
        forEachPresenceChange(state, boolVar, reverse) { start, duration, old, new ->
            applyCumulativeResDelta(ls, start, duration, old, new)
        }
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        if (presents.isEmpty()) return
        val profile = state.refPayload[factorId]
        if (profile is CumulativeEventProfile) return refreshEventOverage(state, factorId, profile)
        val ls = profile as CumulativeLsState
        togglePresenceFootprints(state, ls, boolVar, reverse = true)
        state.intPayload[factorId] = clampOverage(ls.overage)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (state.intPayload[factorId] == 0) return
        val profile = state.refPayload[factorId]
        if (profile is CumulativeEventProfile) {
            emitPreparedRepairs(
                state,
                profile.repairs,
                profile.peak,
                sink,
                CUMULATIVE_MAX_EVENT_SWAP_TRIALS,
                isOverloaded = { s, d -> profile.overlapsOverload(s, d) },
            ) { i, j ->
                val first = starts[i]
                val second = starts[j]
                val a = state.assignment.intValue(first)
                val b = state.assignment.intValue(second)
                val after = eventOverage(state, profile, intValue = { variable ->
                    when (variable) {
                        first -> b
                        second -> a
                        else -> state.assignment.intValue(variable)
                    }
                })
                after < state.intPayload[factorId]
            }
        } else {
            val ls = profile as CumulativeLsState
            emitPreparedRepairs(
                state,
                ls.repairs,
                densePeak(ls),
                sink,
                Int.MAX_VALUE,
                isOverloaded = { s, d -> denseOverlapsOverload(ls, s, d) },
            ) { i, j ->
                ls.overageAfter { reverse -> applyStartSwap(state, ls, i, j, reverse) } < ls.overage
            }
        }
    }

    private fun denseOverlapsOverload(ls: CumulativeLsState, start: Long, duration: Long): Boolean {
        val from = max(0L, start - ls.tLow).toInt()
        val to = min(ls.usage.size.toLong(), start + duration - ls.tLow).toInt()
        val cap = ls.cap
        for (t in from until to) if (ls.usage[t] > cap) return true
        return false
    }

    private fun densePeak(ls: CumulativeLsState): Long? {
        var peakTime: Long? = null
        var peakUsage = ls.cap
        for (t in ls.usage.indices) {
            if (ls.usage[t] > peakUsage) {
                peakUsage = ls.usage[t]
                peakTime = ls.tLow + t
            }
        }
        return peakTime
    }

    @Suppress("LongParameterList")
    private fun emitPreparedRepairs(
        state: LocalSearchState,
        repairs: CumulativeRepairCursors,
        peak: Long?,
        sink: MoveSink,
        maxSwapTrials: Int,
        isOverloaded: (start: Long, duration: Long) -> Boolean,
        improvesSwap: (Int, Int) -> Boolean,
    ) {
        val peakTasks = if (peak == null) emptyIntArray() else collectPeakTasks(state, peak)
        emitConditionalDurationRepairs(state, repairs, peakTasks, sink)
        emitFocusedStartRepairs(state, repairs, peak, peakTasks, sink, isOverloaded)
        if (peakTasks.isNotEmpty()) {
            emitFeasibleSwaps(state, peakTasks, sink, maxSwapTrials, improvesSwap)
            emitConditionalChoiceSwaps(state, repairs, peakTasks, sink)
        }
    }

    private fun emitFocusedStartRepairs(
        state: LocalSearchState,
        repairs: CumulativeRepairCursors,
        peak: Long?,
        peakTasks: IntArray,
        sink: MoveSink,
        isOverloaded: (start: Long, duration: Long) -> Boolean,
    ) {
        var emittedTasks = 0
        for (i in peakTasks) {
            if (emittedTasks >= CUMULATIVE_MAX_START_REPAIR_TASKS) break
            val v = starts[i]
            val cur = state.assignment.intValue(v)
            val d = factor.duration(state, i)
            emitStartRepairTargets(state, v, cur, d, state.rootDomains[v], peak, sink)
            emittedTasks++
        }
        if (emittedTasks < CUMULATIVE_MAX_START_REPAIR_TASKS && n > 0) {
            var cursor = repairs.start % n
            var scanned = 0
            while (scanned < n && emittedTasks < CUMULATIVE_MAX_START_REPAIR_TASKS) {
                val i = cursor
                cursor = if (cursor + 1 == n) 0 else cursor + 1
                scanned++
                if (!factor.present(state, i)) continue
                val d = factor.duration(state, i)
                val r = factor.demand(state, i)
                if (d <= 0 || r <= 0) continue
                val v = starts[i]
                val cur = state.assignment.intValue(v)
                if (peak != null && runsAt(cur, d, peak)) continue
                if (peak != null && !isOverloaded(cur, d)) continue
                emitStartRepairTargets(state, v, cur, d, state.rootDomains[v], peak, sink)
                emittedTasks++
            }
            repairs.start = cursor
        }
    }

    @Suppress("LongParameterList")
    private fun emitStartRepairTargets(
        state: LocalSearchState,
        v: Int,
        cur: Long,
        d: Long,
        dom: IntDomain,
        peak: Long?,
        sink: MoveSink,
    ) {
        if (peak != null && runsAt(cur, d, peak)) {
            if (peak < Long.MAX_VALUE) {
                val afterPeak = peak + 1
                if (afterPeak in dom) sink.addChannelingIntSet(state, v, afterPeak)
            }
            if (peak >= Long.MIN_VALUE + d) {
                val beforePeak = peak - d
                if (beforePeak in dom) sink.addChannelingIntSet(state, v, beforePeak)
            }
        }
        sink.addNeighbourSteps(state, v)
        val maxTargets = CUMULATIVE_START_REPAIR_TARGETS
        val few = dom.spanOrNull(maxTargets.toLong())
        if (few != null) {
            few.forEach { target -> if (target != cur) sink.addChannelingIntSet(state, v, target) }
        } else {
            repeat(maxTargets) {
                val pick = dom.randomValue(state.rng)
                if (pick != cur) sink.addChannelingIntSet(state, v, pick)
            }
        }
    }

    private fun emitConditionalDurationRepairs(
        state: LocalSearchState,
        repairs: CumulativeRepairCursors,
        peakTasks: IntArray,
        sink: MoveSink,
    ) {
        if (durationVars.isEmpty() || peakTasks.isEmpty()) return
        var first = 0
        while (first < peakTasks.size && peakTasks[first] < repairs.duration) first++
        if (first == peakTasks.size) first = 0
        var added = 0
        for (offset in peakTasks.indices) {
            if (added >= CUMULATIVE_MAX_DURATION_REPAIRS) break
            val i = peakTasks[(first + offset) % peakTasks.size]
            repairs.duration = if (i + 1 == n) 0 else i + 1
            added += ConditionalProductRepair(
                state, sink, durationVars[i], CUMULATIVE_MAX_DURATION_REPAIRS - added,
            ).propose()
        }
    }

    private fun collectPeakTasks(state: LocalSearchState, absT: Long): IntArray {
        val out = IntArrayList()
        for (i in 0 until n) {
            val r = factor.demand(state, i)
            val d = factor.duration(state, i)
            if (r <= 0 || d <= 0) continue
            if (!factor.present(state, i)) continue
            val cur = state.assignment.intValue(starts[i])
            if (runsAt(cur, d, absT)) out.add(i)
        }
        return out.toIntArray()
    }

    private fun emitFeasibleSwaps(
        state: LocalSearchState,
        peakTasks: IntArray,
        sink: MoveSink,
        maxTrials: Int,
        improvesSwap: (Int, Int) -> Boolean,
    ) {
        var swapsAdded = 0
        var trials = 0
        for (i in peakTasks) {
            if (swapsAdded >= CUMULATIVE_MAX_SWAPS) break
            val iV = starts[i]
            if (!sink.allowsInt(iV)) continue
            val iCur = state.assignment.intValue(iV)
            val iDom = state.rootDomains[iV]
            for (j in 0 until n) {
                if (maxTrials != Int.MAX_VALUE) state.checkScoringWork()
                if (swapsAdded >= CUMULATIVE_MAX_SWAPS) break
                if (j == i) continue
                val dj0 = factor.duration(state, j)
                val rj0 = factor.demand(state, j)
                if (dj0 <= 0 || rj0 <= 0) continue
                if (!factor.present(state, j)) continue
                val jV = starts[j]
                if (!sink.allowsInt(jV)) continue
                val jCur = state.assignment.intValue(jV)
                if (jCur !in iDom || iCur !in state.rootDomains[jV]) continue
                if (jCur == iCur) continue
                if (trials == maxTrials) return
                trials++
                if (!improvesSwap(i, j)) continue
                sink.addChannelingCompound(
                    state,
                    listOf(
                        IntSet(iV, jCur),
                        IntSet(jV, iCur),
                    ),
                )
                swapsAdded++
            }
        }
    }

    private inline fun CumulativeLsState.overageAfter(change: (reverse: Boolean) -> Unit): Long {
        change(false)
        return try {
            overage
        } finally {
            change(true)
        }
    }

    private fun applyStartSwap(state: LocalSearchState, ls: CumulativeLsState, i: Int, j: Int, reverse: Boolean) {
        val iV = starts[i]
        val jV = starts[j]
        fun valueOf(variable: Int, swapped: Boolean): Long = state.assignment.intValue(
            when {
                !swapped -> variable
                variable == iV -> jV
                variable == jV -> iV
                else -> variable
            },
        )
        fun applyTask(task: Int) =
            moveFootprint(state, ls, task, before = { valueOf(it, reverse) }, after = { valueOf(it, !reverse) })
        // Grade every affected footprint against the combined load without copying the timeline.
        val iAlias = aliases[iV]
        if (iAlias == null) applyTask(i) else for (task in iAlias) applyTask(task)
        fun applyPartner(task: Int) {
            if (starts[task] == iV || durationVars.getOrNull(task) == iV || resourceVars.getOrNull(task) == iV) return
            applyTask(task)
        }
        val jAlias = aliases[jV]
        if (jAlias == null) applyPartner(j) else for (task in jAlias) applyPartner(task)
        if (capacityVar == iV || capacityVar == jV) applyCumulativeCapacityDelta(ls, valueOf(capacityVar, !reverse))
    }

    private fun emitConditionalChoiceSwaps(
        state: LocalSearchState,
        repairs: CumulativeRepairCursors,
        peakTasks: IntArray,
        sink: MoveSink,
    ) {
        if (durationVars.isEmpty()) return
        val net = state.invariants ?: return
        var added = 0
        repeat(CUMULATIVE_MAX_SWAPS * SCHEDULING_SWAP_ATTEMPT_STRIDE) {
            if (added >= CUMULATIVE_MAX_SWAPS) return
            val i = peakTasks.firstOrNull { it >= repairs.choice } ?: peakTasks[0]
            val j = repairs.choicePartner
            repairs.choicePartner = if (j + 1 == n) 0 else j + 1
            if (repairs.choicePartner == 0) repairs.choice = if (i + 1 == n) 0 else i + 1
            if (i == j || factor.duration(state, j) != 0L || factor.demand(state, j) <= 0L ||
                !factor.present(state, j)
            ) return@repeat
            val iChannel = conditionalDurationChannel(state, i, sink) ?: return@repeat
            val jChannel = conditionalDurationChannel(state, j, sink) ?: return@repeat
            if (Lit.isPositive(iChannel.literal) != Lit.isPositive(jChannel.literal)) return@repeat
            val iChoice = net.equalityPredicate(Lit.variable(iChannel.literal)) ?: return@repeat
            val jChoice = net.equalityPredicate(Lit.variable(jChannel.literal)) ?: return@repeat
            if (iChoice.value != jChoice.value || iChoice.input == jChoice.input ||
                !sink.allowsInt(iChoice.input) || !sink.allowsInt(jChoice.input)
            ) return@repeat
            val iValue = state.assignment.intValue(iChoice.input)
            val jValue = state.assignment.intValue(jChoice.input)
            if (iValue == jValue || jValue !in state.rootDomains[iChoice.input] ||
                iValue !in state.rootDomains[jChoice.input]
            ) return@repeat
            val coordinated = ChannelingSink(iChoice.input, jValue)
            coordinated.pin(jChoice.input)
            coordinated.add(IntSet(jChoice.input, iValue))
            for ((variable, value) in listOf(iChoice.input to jValue, jChoice.input to iValue)) {
                val channeling = state.synthesizeChannelingMove(variable, value)
                if (channeling is Move.Compound) {
                    for (part in channeling.parts) {
                        if (part is Move.BoolFlip) coordinated.addIndicatorFlip(part.varId)
                    }
                }
            }
            coordinated.carryBinaryChannels(state, sink)
            val move = coordinated.toMove() as Move.Compound
            val before = sink.size
            sink.addChannelingCompound(state, move.parts)
            if (sink.size > before) added++
        }
    }

    private fun conditionalDurationChannel(state: LocalSearchState, task: Int, sink: MoveSink): LiteralIntDefinition? {
        val output = durationVars[task]
        if (!sink.allowsDefinedInt(output) || 0L !in state.rootDomains[output]) return null
        val net = state.invariants ?: return null
        val candidates = when (val definition = net.intDefinition(output)) {
            is FunctionalObjective.Times -> {
                val a = definition.a.varId
                val b = definition.b.varId
                if (a < 0 || b < 0 || a == b) return null
                listOf(a to state.assignment.intValue(b), b to state.assignment.intValue(a))
            }
            is FunctionalObjective.Lin -> listOf(positiveScaledBinaryDefinition(state, output) ?: return null)
            else -> return null
        }
        for ((flag, duration) in candidates) {
            if (duration <= 0L || duration !in state.rootDomains[output]) continue
            val domain = state.rootDomains[flag]
            if (domain.min < 0L || domain.max > 1L || 0L !in domain || 1L !in domain ||
                !sink.allowsDefinedInt(flag)
            ) continue
            val channel = net.literalChannel(flag) ?: continue
            if (state.assumptions.isFrozenBool(Lit.variable(channel.literal))) continue
            return channel
        }
        return null
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (n < 2) return
        val source = state.problem.factors[factorId]
        if (state.intPayload[factorId] == 0 && source is Cumulative &&
            state.refPayload[factorId] is CumulativeLsState
        ) {
            ScheduleRelocations(source, factorId, state, sink).propose()
        }
        attemptMoves(SCHEDULING_STRUCTURED_SWAP_CAP, SCHEDULING_SWAP_ATTEMPT_STRIDE) {
            val i = state.rng.nextInt(n)
            val j = state.rng.nextInt(n)
            if (i == j || starts[i] == starts[j]) return@attemptMoves false
            if (!factor.present(state, i) || !factor.present(state, j)) return@attemptMoves false
            if (factor.duration(state, i) != factor.duration(state, j)) return@attemptMoves false
            if (factor.demand(state, i) != factor.demand(state, j)) return@attemptMoves false
            val si = state.assignment.intValue(starts[i])
            val sj = state.assignment.intValue(starts[j])
            if (si == sj) return@attemptMoves false
            if (sj !in state.rootDomains[starts[i]] || si !in state.rootDomains[starts[j]]) return@attemptMoves false
            sink.addChannelingCompound(state, listOf(IntSet(starts[i], sj), IntSet(starts[j], si)))
            true
        }
    }

    private class DenseHorizon(val start: Long, val slots: Int)

    private fun denseHorizon(state: LocalSearchState): DenseHorizon? {
        if (n == 0) return DenseHorizon(0L, 0)
        var lo = Long.MAX_VALUE
        var hi = Long.MIN_VALUE
        var totalEnergy = 0L
        for (i in 0 until n) {
            val domain = state.rootDomains[starts[i]]
            val current = state.assignment.intValue(starts[i])
            lo = min(lo, min(domain.min, current))
            val latest = max(domain.max, current)
            val duration = if (durationVars.isEmpty()) {
                factor.durations[i]
            } else {
                maxOf(factor.durations[i], state.rootDomains[durationVars[i]].max, factor.duration(state, i))
            }
            val resource = if (resourceVars.isEmpty()) {
                factor.resources[i]
            } else {
                maxOf(factor.resources[i], state.rootDomains[resourceVars[i]].max, factor.demand(state, i))
            }
            if (duration > 0L && resource > 0L) {
                if (resource > Long.MAX_VALUE / duration) return null
                val energy = duration * resource
                if (energy > Long.MAX_VALUE - totalEnergy) return null
                totalEnergy += energy
            }
            if (latest > Long.MAX_VALUE - duration) return null
            hi = max(hi, latest + duration)
            if ((hi - lo).toULong() > CUMULATIVE_MAX_DENSE_SLOTS.toULong()) return null
        }
        return DenseHorizon(lo, (hi - lo).toInt())
    }
}

private fun runsAt(start: Long, duration: Long, time: Long): Boolean =
    start <= time && (time - start).toULong() < duration.toULong()
