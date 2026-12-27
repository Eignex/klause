package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.CountedInvariant
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.scheduling.internals.CumulativeEventProfile
import com.eignex.klause.factor.scheduling.internals.CumulativeLsState
import com.eignex.klause.factor.scheduling.internals.CumulativeRepairCursors
import com.eignex.klause.factor.scheduling.internals.applyCumulativeCapacityDelta
import com.eignex.klause.factor.scheduling.internals.applyCumulativeDurDelta
import com.eignex.klause.factor.scheduling.internals.applyCumulativeFootprintMove
import com.eignex.klause.factor.scheduling.internals.applyCumulativeResDelta
import com.eignex.klause.factor.scheduling.internals.applyCumulativeStartDelta
import com.eignex.klause.factor.scheduling.internals.cumulativeCapacityDelta
import com.eignex.klause.factor.scheduling.internals.simulateCumulativeDurDelta
import com.eignex.klause.factor.scheduling.internals.simulateCumulativeResDelta
import com.eignex.klause.factor.scheduling.internals.simulateCumulativeStartDelta
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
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
import com.eignex.klause.localsearch.positiveScaledBinaryDefinition
import com.eignex.klause.solution.Move
import com.eignex.klause.solution.Move.IntSet
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.LongArrayList
import kotlin.math.max
import kotlin.math.min

internal class CumulativeInvariant(
    private val starts: IntArray,
    private val durations: LongArray,
    private val resources: LongArray,
    private val capacity: Long,
    private val presents: IntArray,
    private val durationVars: IntArray,
    private val resourceVars: IntArray,
    private val capacityVar: Int,
    private val n: Int,
    private val startPosOf: (Int) -> Int,
    private val durPosOf: (Int) -> Int,
    private val resPosOf: (Int) -> Int,
) : CountedInvariant(), RefinedViolationInvariant {

    private val aliasPositionsByVariable = run {
        val positions = mutableMapOf<Int, MutableList<Int>>()
        for (role in arrayOf(starts, durationVars, resourceVars)) {
            for ((task, variable) in role.withIndex()) positions.getOrPut(variable) { ArrayList() }.add(task)
        }
        if (capacityVar >= 0) positions.getOrPut(capacityVar) { ArrayList() }.add(-1)
        positions.filterValues { it.size > 1 }.mapValues { (_, tasks) ->
            tasks.filter { it >= 0 }.distinct().toIntArray()
        }
    }
    private val aliasVariables = aliasPositionsByVariable.keys.toIntArray()
    private val aliasIndex = IntIntMap.build(aliasVariables, IntArray(aliasVariables.size) { it }, absent = -1)
    private val aliasPositions = Array(aliasVariables.size) { aliasPositionsByVariable.getValue(aliasVariables[it]) }
    private val repeatedPresence = presents.map { Lit.variable(it) }.groupingBy { it }.eachCount()
        .filterValues { it > 1 }.keys.toIntArray().let { variables ->
            IntIntMap.build(variables, IntArray(variables.size) { 1 })
        }

    private fun curDur(state: LocalSearchState, i: Int): Long =
        if (durationVars.isEmpty()) durations[i] else state.assignment.intValue(durationVars[i])

    private fun curRes(state: LocalSearchState, i: Int): Long =
        if (resourceVars.isEmpty()) resources[i] else state.assignment.intValue(resourceVars[i])

    private fun curCap(state: LocalSearchState): Long = if (capacityVar < 0) {
        capacity
    } else {
        state.assignment.intValue(
            capacityVar,
        )
    }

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
            if (!OptionalPresence.isPresentInAssignment(presents, i, state)) continue
            val s = state.assignment.intValue(starts[i])
            val d = curDur(state, i)
            val r = curRes(state, i)
            if (d <= 0 || r <= 0) continue
            val from = (s - horizon.start).toInt()
            val to = from + d.toInt()
            for (t in from until to) usage[t] += r
        }
        val cap = curCap(state)
        var ov = 0L
        for (t in usage.indices) {
            val u = usage[t]
            if (u > cap) ov += u - cap
        }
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
            val present = OptionalPresence.isPresentInAssignment(presents, i, state)
            val flipsPresence = presents.isNotEmpty() && Lit.variable(presents[i]) == flippedBool
            if (present == flipsPresence) continue
            val duration = if (durationVars.isEmpty()) durations[i] else intValue(durationVars[i])
            val demand = if (resourceVars.isEmpty()) resources[i] else intValue(resourceVars[i])
            profile.addTask(intValue(starts[i]), duration, demand)
        }
        return profile.overage(if (capacityVar < 0) capacity else intValue(capacityVar), commitPeak, checkWork)
    }

    private fun refreshEventOverage(state: LocalSearchState, factorId: Int, profile: CumulativeEventProfile): Int {
        val before = violationDegree(state, factorId)
        state.intPayload[factorId] = eventOverage(state, profile, commitPeak = true)
        return violationDegree(state, factorId) - before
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

    override fun refinedDeltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Double {
        val after = overageAfterIntSet(state, factorId, intVar, newValue)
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
        val alias = aliasIndex[intVar]
        var delta = 0L
        when {
            alias >= 0 -> {
                val before = ls.overage
                applyAliasedIntSet(state, ls, intVar, oldVal, newValue, aliasPositions[alias])
                delta = try {
                    ls.overage - before
                } finally {
                    applyAliasedIntSet(state, ls, intVar, newValue, oldVal, aliasPositions[alias])
                }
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

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val newValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return 0
        val profile = state.refPayload[factorId]
        if (profile is CumulativeEventProfile) return refreshEventOverage(state, factorId, profile)
        val ls = profile as CumulativeLsState
        val before = ls.overage
        val alias = aliasIndex[intVar]
        when {
            alias >= 0 -> applyAliasedIntSet(state, ls, intVar, oldValue, newValue, aliasPositions[alias])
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
        return overageDegree(state, ls.overage) - overageDegree(state, before)
    }

    // Hands [intVar]'s only role to its callback, with the task's other two values, unless the task adds no load.
    private inline fun onLoadedRole(
        state: LocalSearchState,
        intVar: Int,
        onStart: (duration: Long, resource: Long) -> Unit,
        onDuration: (start: Long, resource: Long) -> Unit,
        onResource: (start: Long, duration: Long) -> Unit,
    ) {
        val sp = startPosOf(intVar)
        if (sp >= 0) {
            if (!OptionalPresence.isPresentInAssignment(presents, sp, state)) return
            val d = curDur(state, sp)
            val r = curRes(state, sp)
            if (d > 0 && r > 0) onStart(d, r)
            return
        }
        val dp = durPosOf(intVar)
        if (dp >= 0) {
            if (!OptionalPresence.isPresentInAssignment(presents, dp, state)) return
            val r = curRes(state, dp)
            if (r > 0) onDuration(state.assignment.intValue(starts[dp]), r)
            return
        }
        val rp = resPosOf(intVar)
        if (rp < 0 || !OptionalPresence.isPresentInAssignment(presents, rp, state)) return
        val d = curDur(state, rp)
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
            if (!OptionalPresence.isPresentInAssignment(presents, task, state)) continue
            val start = state.assignment.intValue(starts[task])
            val duration = curDur(state, task)
            val resource = curRes(state, task)
            val oldStart = if (starts[task] == intVar) oldValue else start
            val newStart = if (starts[task] == intVar) newValue else start
            val changesDuration = durationVars.isNotEmpty() && durationVars[task] == intVar
            val oldDuration = if (changesDuration) oldValue else duration
            val newDuration = if (changesDuration) newValue else duration
            val changesResource = resourceVars.isNotEmpty() && resourceVars[task] == intVar
            val oldResource = if (changesResource) oldValue else resource
            val newResource = if (changesResource) newValue else resource
            applyCumulativeFootprintMove(ls, oldStart, newStart, oldDuration, newDuration, oldResource, newResource)
        }
        if (intVar == capacityVar) applyCumulativeCapacityDelta(ls, newValue)
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val after = overageAfterBoolFlip(state, factorId, boolVar)
        if (after < 0L) return 0
        return overageDegree(state, after) - violationDegree(state, factorId)
    }

    override fun refinedDeltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Double {
        val after = overageAfterBoolFlip(state, factorId, boolVar)
        if (after < 0L) return 0.0
        val beforeRaw = state.intPayload[factorId]
        val afterRaw = clampOverage(after)
        val degDelta = overageDegree(state, afterRaw.toLong()) - overageDegree(state, beforeRaw.toLong())
        val fracDelta = cumulativeOverageFraction(afterRaw, state.violationSoftCap) -
            cumulativeOverageFraction(beforeRaw, state.violationSoftCap)
        return degDelta.toDouble() + fracDelta
    }

    private fun overageAfterBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Long {
        if (presents.isEmpty()) return -1L
        val profile = state.refPayload[factorId]
        if (profile is CumulativeEventProfile) {
            return eventOverage(state, profile, flippedBool = boolVar).toLong()
        }
        val ls = profile as CumulativeLsState
        if (repeatedPresence[boolVar] != 0) {
            val before = ls.overage
            togglePresenceFootprints(state, ls, boolVar, reverse = false)
            return try {
                ls.overage
            } finally {
                togglePresenceFootprints(state, ls, boolVar, reverse = true)
            }
        }
        val cap = ls.cap
        val usage = ls.usage
        var deltaOv = 0L
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val d = curDur(state, i)
            val r = curRes(state, i)
            if (d <= 0 || r <= 0) continue
            val wasP = OptionalPresence.isPresentInAssignment(presents, i, state)
            val sign = if (wasP) -1 else +1
            val s = state.assignment.intValue(starts[i])
            val from = max(0L, s - ls.tLow).toInt()
            val to = min(ls.usage.size.toLong(), s + d - ls.tLow).toInt()
            for (t in from until to) {
                val u = usage[t]
                val nu = u + sign * r
                deltaOv += max(0L, nu - cap) - max(0L, u - cap)
            }
        }
        return ls.overage + deltaOv
    }

    private fun togglePresenceFootprints(
        state: LocalSearchState,
        ls: CumulativeLsState,
        boolVar: Int,
        reverse: Boolean,
    ) {
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val d = curDur(state, i)
            val r = curRes(state, i)
            if (d <= 0 || r <= 0) continue
            val s = state.assignment.intValue(starts[i])
            val removing = OptionalPresence.isPresentInAssignment(presents, i, state) != reverse
            if (removing) {
                applyCumulativeResDelta(ls, s, d, r, 0L)
            } else {
                applyCumulativeResDelta(ls, s, d, 0L, r)
            }
        }
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (presents.isEmpty()) return 0
        val profile = state.refPayload[factorId]
        if (profile is CumulativeEventProfile) return refreshEventOverage(state, factorId, profile)
        val ls = profile as CumulativeLsState
        val before = ls.overage
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val d = curDur(state, i)
            val r = curRes(state, i)
            if (d <= 0 || r <= 0) continue
            val s = state.assignment.intValue(starts[i])
            if (OptionalPresence.isPresentInAssignment(presents, i, state)) {
                applyCumulativeResDelta(ls, s, d, 0L, r)
            } else {
                applyCumulativeResDelta(ls, s, d, r, 0L)
            }
        }
        state.intPayload[factorId] = clampOverage(ls.overage)
        return overageDegree(state, ls.overage) - overageDegree(state, before)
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
                simulateStartSwap(state, ls, i, j) < 0L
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
            val d = curDur(state, i)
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
                if (!OptionalPresence.isPresentInAssignment(presents, i, state)) continue
                val d = curDur(state, i)
                val r = curRes(state, i)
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
        if (cur < dom.max) sink.addChannelingIntSet(state, v, dom.higher(cur))
        if (cur > dom.min) sink.addChannelingIntSet(state, v, dom.lower(cur))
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
            val r = curRes(state, i)
            val d = curDur(state, i)
            if (r <= 0 || d <= 0) continue
            if (!OptionalPresence.isPresentInAssignment(presents, i, state)) continue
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
                val dj0 = curDur(state, j)
                val rj0 = curRes(state, j)
                if (dj0 <= 0 || rj0 <= 0) continue
                if (!OptionalPresence.isPresentInAssignment(presents, j, state)) continue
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

    private fun simulateStartSwap(state: LocalSearchState, ls: CumulativeLsState, i: Int, j: Int): Long {
        val before = ls.overage
        applyStartSwap(state, ls, i, j, reverse = false)
        return try {
            ls.overage - before
        } finally {
            applyStartSwap(state, ls, i, j, reverse = true)
        }
    }

    private fun applyStartSwap(state: LocalSearchState, ls: CumulativeLsState, i: Int, j: Int, reverse: Boolean) {
        val iV = starts[i]
        val jV = starts[j]
        val iCur = state.assignment.intValue(iV)
        val jCur = state.assignment.intValue(jV)
        fun swapped(variable: Int, value: Long): Long = when (variable) {
            iV -> jCur
            jV -> iCur
            else -> value
        }
        fun applyTask(task: Int) {
            if (!OptionalPresence.isPresentInAssignment(presents, task, state)) return
            val start = state.assignment.intValue(starts[task])
            val duration = curDur(state, task)
            val resource = curRes(state, task)
            val swappedStart = swapped(starts[task], start)
            val swappedDuration = if (durationVars.isEmpty()) duration else swapped(durationVars[task], duration)
            val swappedResource = if (resourceVars.isEmpty()) resource else swapped(resourceVars[task], resource)
            val oldStart = if (reverse) swappedStart else start
            val newStart = if (reverse) start else swappedStart
            applyCumulativeFootprintMove(
                ls, oldStart, newStart,
                oldDuration = if (reverse) swappedDuration else duration,
                newDuration = if (reverse) duration else swappedDuration,
                oldResource = if (reverse) swappedResource else resource,
                newResource = if (reverse) resource else swappedResource,
            )
        }
        // Grade every affected footprint against the combined load without copying the timeline.
        val iAlias = aliasIndex[iV]
        if (iAlias < 0) applyTask(i) else for (task in aliasPositions[iAlias]) applyTask(task)
        fun applyPartner(task: Int) {
            if (starts[task] == iV || durationVars.getOrNull(task) == iV || resourceVars.getOrNull(task) == iV) return
            applyTask(task)
        }
        val jAlias = aliasIndex[jV]
        if (jAlias < 0) {
            applyPartner(j)
        } else {
            for (task in aliasPositions[jAlias]) applyPartner(task)
        }
        if (capacityVar == iV || capacityVar == jV) {
            val cap = curCap(state)
            applyCumulativeCapacityDelta(ls, if (reverse) cap else swapped(capacityVar, cap))
        }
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
            if (i == j || curDur(state, j) != 0L || curRes(state, j) <= 0L ||
                !OptionalPresence.isPresentInAssignment(presents, j, state)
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
            if (!OptionalPresence.isPresentInAssignment(
                    presents,
                    i,
                    state,
                ) || !OptionalPresence.isPresentInAssignment(presents, j, state)
            ) {
                return@attemptMoves false
            }
            if (curDur(state, i) != curDur(state, j) || curRes(state, i) != curRes(state, j)) return@attemptMoves false
            val si = state.assignment.intValue(starts[i])
            val sj = state.assignment.intValue(starts[j])
            if (si == sj) return@attemptMoves false
            if (sj !in state.rootDomains[starts[i]] || si !in state.rootDomains[starts[j]]) return@attemptMoves false
            sink.addChannelingCompound(state, listOf(IntSet(starts[i], sj), IntSet(starts[j], si)))
            true
        }
    }

    // Capacity-aware earliest-fit schedule generation (Serial SGS) in release order: packs tasks concurrently up to
    // capacity rather than serially, and works across arbitrary Long horizons without a dense usage array.
    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        if (starts.isEmpty()) return false
        val cap = curCap(state)
        if (cap < 0L) return false
        val placedStart = LongArrayList(n)
        val placedEnd = LongArrayList(n)
        val placedRes = LongArrayList(n)
        val candidates = LongArrayList(n + 1)
        val eventTimes = LongArrayList(n * 2)
        val eventLoads = LongArrayList(n * 2)
        // First validate and record all frozen present tasks so unfrozen tasks pack around them.
        for (i in 0 until n) {
            if (!OptionalPresence.isPresentInAssignment(presents, i, state)) continue
            val res = curRes(state, i)
            if (res > cap) return false
            val v = starts[i]
            if (!state.assumptions.isFrozenInt(v)) continue
            val dur = curDur(state, i)
            if (dur <= 0L || res <= 0L) continue
            val s = state.assignment.intValue(v)
            val e = saturatedEnd(s, dur)
            if (!intervalFits(s, e, res, cap, placedStart, placedEnd, placedRes, eventTimes, eventLoads)) return false
            placedStart.add(s)
            placedEnd.add(e)
            placedRes.add(res)
        }
        val order = argsortBy(starts.size) { a, b ->
            state.rootDomains[starts[a]].min.compareTo(state.rootDomains[starts[b]].min)
        }
        for (oi in order.indices) {
            val i = order[oi]
            if (!OptionalPresence.isPresentInAssignment(presents, i, state)) continue
            val v = starts[i]
            if (state.assumptions.isFrozenInt(v)) continue
            if (!placeTaskEarliestFit(
                    state, i, v, cap, placedStart, placedEnd, placedRes, candidates, eventTimes, eventLoads,
                )
            ) return false
        }
        return true
    }

    @Suppress("LongParameterList")
    private fun placeTaskEarliestFit(
        state: LocalSearchState,
        task: Int,
        startVar: Int,
        cap: Long,
        placedStart: LongArrayList,
        placedEnd: LongArrayList,
        placedRes: LongArrayList,
        candidates: LongArrayList,
        eventTimes: LongArrayList,
        eventLoads: LongArrayList,
    ): Boolean {
        val res = curRes(state, task)
        if (res > cap) return false
        val dur = curDur(state, task)
        val dom = state.rootDomains[startVar]
        if (dur <= 0L || res <= 0L) {
            state.assignment.setInt(startVar, dom.min)
            return true
        }
        candidates.clear()
        candidates.add(dom.min)
        for (p in 0 until placedEnd.size) {
            val end = placedEnd[p]
            if (end > dom.min && end <= dom.max) candidates.add(end)
        }
        val candOrder = argsortBy(candidates.size) { a, b -> candidates[a].compareTo(candidates[b]) }
        var lastTried = Long.MIN_VALUE
        var hasTried = false
        for (ci in candOrder.indices) {
            val s = dom.ceilingOrNull(candidates[candOrder[ci]]) ?: continue
            if (hasTried && s == lastTried) continue
            hasTried = true
            lastTried = s
            val e = saturatedEnd(s, dur)
            if (intervalFits(s, e, res, cap, placedStart, placedEnd, placedRes, eventTimes, eventLoads)) {
                state.assignment.setInt(startVar, s)
                placedStart.add(s)
                placedEnd.add(e)
                placedRes.add(res)
                return true
            }
        }
        return false
    }

    private fun saturatedEnd(start: Long, duration: Long): Long =
        if (duration > Long.MAX_VALUE - start) Long.MAX_VALUE else start + duration

    @Suppress("LongParameterList")
    private fun intervalFits(
        start: Long,
        end: Long,
        res: Long,
        cap: Long,
        placedStart: LongArrayList,
        placedEnd: LongArrayList,
        placedRes: LongArrayList,
        eventTimes: LongArrayList,
        eventLoads: LongArrayList,
    ): Boolean {
        val slack = cap - res
        if (slack < 0L) return false
        eventTimes.clear()
        eventLoads.clear()
        for (p in 0 until placedStart.size) {
            val ps = placedStart[p]
            val pe = placedEnd[p]
            if (pe <= start || ps >= end) continue
            val pr = placedRes[p]
            if (pr > slack) return false
            val lo = max(start, ps)
            val hi = min(end, pe)
            eventTimes.add(lo)
            eventLoads.add(pr)
            eventTimes.add(hi)
            eventLoads.add(-pr)
        }
        if (eventTimes.size == 0) return true
        val evOrder = argsortBy(eventTimes.size) { a, b ->
            val cmp = eventTimes[a].compareTo(eventTimes[b])
            if (cmp != 0) cmp else eventLoads[a].compareTo(eventLoads[b])
        }
        var load = 0L
        var i = 0
        while (i < evOrder.size) {
            val t = eventTimes[evOrder[i]]
            while (i < evOrder.size && eventTimes[evOrder[i]] == t) {
                load += eventLoads[evOrder[i]]
                i++
            }
            if (load > slack) return false
        }
        return true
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
                durations[i]
            } else {
                maxOf(durations[i], state.rootDomains[durationVars[i]].max, curDur(state, i))
            }
            val resource = if (resourceVars.isEmpty()) {
                resources[i]
            } else {
                maxOf(resources[i], state.rootDomains[resourceVars[i]].max, curRes(state, i))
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
