package com.eignex.klause.propagation.factor.scheduling

import com.eignex.klause.factor.scheduling.lastTime
import com.eignex.klause.factor.scheduling.maxEnvelopeSubset
import com.eignex.klause.factor.scheduling.startReaching
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.deductionReason
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.propagation.factor.scheduling.internals.MandatoryProfile
import com.eignex.klause.propagation.packed
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.saturatedAdd

// The tasks sharing one resource, with the tightening, the time-table shave and the reasons that hold for any demand.
// Empty `resources` stand for one unit per task.
internal abstract class TaskPropagator(
    val intVars: IntArray,
    protected val starts: IntArray,
    protected val durations: LongArray,
    protected val presents: IntArray,
    protected val durationVars: IntArray,
    protected val n: Int,
    protected val resources: LongArray = emptyLongArray(),
    protected val resourceVars: IntArray = emptyIntArray(),
) : Propagator {

    override val expensiveBake: Boolean get() = true

    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.failureReason ?: OptionalPresence.withPresencePremises(
            presents,
            state,
            collectLinearTightenAntecedents(state, intVars, excludeIdx = -1, extraLit = 0),
        )

    override fun explain(
        state: PropagationState,
        factorId: Int,
        payload: IntArray,
        atTrail: Int,
        atLevel: Int,
    ): IntArray? = view(state, atTrail, atLevel).apply { explainPayload(payload) }.literals()

    protected abstract fun view(state: PropagationState, atTrail: Int, atLevel: Int): TaskView

    // What a lazy reason keeps of `payload`: a factor that hosts this one tells their reasons apart by a prefix.
    protected open fun recorded(payload: IntArray): IntArray = payload

    // A deduction's reason, recorded for `explain` to build from `payload` if analysis reads it.
    protected fun reasonFor(state: PropagationState, payload: IntArray): IntArray? = state.deductionReason(
        payload = { recorded(payload) },
        eager = { view(state, state.undo.size, state.currentLevel).apply { explainPayload(payload) }.literals() },
    )

    protected fun fail(reason: TaskView): Boolean {
        reason.state.failureReason = reason.literals()
        return false
    }

    // Tightening variable `v` failed against its other bound or a hole: the deduction's reason plus `v`'s domain.
    protected fun failTighten(state: PropagationState, v: Int, payload: IntArray): Boolean {
        val reason = view(state, state.undo.size, state.currentLevel)
        reason.explainPayload(payload)
        reason.domainOf(v)
        return fail(reason)
    }

    protected inline fun tightenMin(state: PropagationState, v: Int, bound: Long, build: () -> IntArray): Boolean {
        if (bound <= state.intDomains[v].min) return true
        val payload = build()
        return state.tightenIntMin(v, bound, reasonFor(state, payload)) || failTighten(state, v, payload)
    }

    protected inline fun tightenMax(state: PropagationState, v: Int, bound: Long, build: () -> IntArray): Boolean {
        if (bound >= state.intDomains[v].max) return true
        val payload = build()
        return state.tightenIntMax(v, bound, reasonFor(state, payload)) || failTighten(state, v, payload)
    }

    protected fun minDuration(state: PropagationState, i: Int): Long =
        if (durationVars.isEmpty()) durations[i] else state.intDomains[durationVars[i]].min

    // Shaves task `i`'s start endpoints whose placement would load the profile past `cap`. Inline, since `charge`
    // runs once per profile segment crossed.
    @Suppress("LongParameterList", "ReturnCount")
    protected inline fun shaveStart(
        state: PropagationState,
        profile: MandatoryProfile,
        i: Int,
        d: Long,
        r: Long,
        cap: Long,
        charge: () -> Unit,
    ): Boolean {
        val v = starts[i]
        val dom = state.intDomains[v]
        if (dom.min == dom.max) return true
        val oldMin = dom.min
        val oldMax = dom.max
        val ectI = saturatedAdd(oldMin, d)
        val ownsMandatory = oldMax < ectI
        val foundMin =
            profile.earliestFeasibleStart(oldMin, oldMax, d, r, cap, ownsMandatory, oldMax, ectI, charge)
        val newMin = profile.shavedBound
        if (!foundMin) return failShave(state, i)
        if (!tightenMin(state, v, newMin) { packed(TIME_TABLE, i, 1, newMin) }) return false
        // Raising `v` raises `i`'s duration when they alias; defer the upper shave to the re-queued pass.
        if (minDuration(state, i) != d) return true
        val curDom = state.intDomains[v]
        val foundMax =
            profile.latestFeasibleStart(curDom.max, curDom.min, d, r, cap, ownsMandatory, oldMax, ectI, charge)
        val newMax = profile.shavedBound
        if (!foundMax) return failShave(state, i)
        return tightenMax(state, v, newMax) { packed(TIME_TABLE, i, 0, newMax) }
    }

    protected fun failShave(state: PropagationState, i: Int): Boolean {
        val reason = view(state, state.undo.size, state.currentLevel)
        reason.shaveConflictReason(i)
        return fail(reason)
    }

    // The tasks' bounds, demands and presence as of `atTrail`, with the literals a reason collects.
    protected abstract inner class TaskView(
        val state: PropagationState,
        val atTrail: Int,
        private val atLevel: Int,
    ) : ReasonLiterals() {

        abstract fun explainPayload(payload: IntArray)

        // Task `i` runs with at least its least duration and demand. Each resource cites these in its own order,
        // which conflict analysis can observe.
        abstract fun task(i: Int)

        // Every start in `i`'s window is blocked by the compulsory parts of other tasks.
        abstract fun shaveConflictReason(i: Int)

        fun est(i: Int): Long = state.domainAt(starts[i], atTrail).min
        fun lst(i: Int): Long = state.domainAt(starts[i], atTrail).max
        fun durMin(i: Int): Long =
            if (durationVars.isEmpty()) durations[i] else state.domainAt(durationVars[i], atTrail).min

        fun durMax(i: Int): Long =
            if (durationVars.isEmpty()) durations[i] else state.domainAt(durationVars[i], atTrail).max

        fun resMin(i: Int): Long = when {
            resourceVars.isNotEmpty() -> state.domainAt(resourceVars[i], atTrail).min
            resources.isEmpty() -> 1L
            else -> resources[i]
        }

        fun present(i: Int): Boolean = OptionalPresence.wasPresent(presents, i, state, atTrail)

        fun occupies(i: Int): Boolean = present(i) && durMin(i) > 0L && resMin(i) > 0L

        fun bound(v: Int, lower: Boolean, need: Long) = add(state.boundLiteral(v, lower, need, atTrail, atLevel))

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

        fun runs(i: Int) {
            if (presents.isNotEmpty()) add(Lit.negate(presents[i]))
        }

        fun domainOf(v: Int) {
            val d = state.domainAt(v, atTrail)
            bound(v, true, d.min)
            bound(v, false, d.max)
        }

        // Task `k`'s compulsory part covers `t`, as far as it must.
        fun covers(k: Int, t: Long) {
            task(k)
            startLe(k, t)
            startGe(k, startReaching(t, durMin(k)))
        }

        fun coversPoint(k: Int, t: Long): Boolean =
            occupies(k) && lst(k) <= t && t <= lastTime(est(k), durMin(k))

        // The whole compulsory parts of the tasks other than `i` that meet the times from `lo` to `hi`.
        fun compulsoryParts(i: Int, lo: Long, hi: Long) {
            for (k in 0 until n) {
                if (k == i || !occupies(k)) continue
                val partLo = lst(k)
                val partHi = lastTime(est(k), durMin(k))
                if (partLo > partHi || partHi < lo || partLo > hi) continue
                task(k)
                startLe(k, partLo)
                startGe(k, startReaching(partHi, durMin(k)))
            }
        }

        // Task `i`'s start moved to `bound` (`lower`) because compulsory parts block each start it skipped: `i`'s own
        // bound on that side and every part that meets a skipped placement.
        fun skippedStarts(i: Int, lower: Boolean, bound: Long) {
            if (lower) {
                val old = est(i)
                startGe(i, old)
                compulsoryParts(i, old, lastTime(bound - 1, durMin(i)))
            } else {
                val old = lst(i)
                startLe(i, old)
                compulsoryParts(i, bound + 1, lastTime(old, durMin(i)))
            }
        }

        // Task `i`'s start-to-end window in edge-finding coordinates: as is, or mirrored for the latest-start pass.
        fun windowStart(i: Int, reversed: Boolean): Long = if (!reversed) est(i) else -(lst(i) + durMin(i))
        fun windowEnd(i: Int, reversed: Boolean): Long = if (!reversed) lst(i) + durMin(i) else -est(i)

        // Task `i`'s window starts at or after `from` in edge-finding coordinates, given its duration.
        fun windowStartsFrom(i: Int, from: Long, reversed: Boolean) =
            if (!reversed) startGe(i, from) else startLe(i, -from - durMin(i))

        // The tasks other than `except` that complete by `tau` in edge-finding coordinates.
        fun theta(reversed: Boolean, tau: Long, except: Int): IntArray {
            val tasks = IntArrayList()
            for (k in 0 until n) if (k != except && occupies(k) && windowEnd(k, reversed) <= tau) tasks.add(k)
            return tasks.toIntArray()
        }

        // The tasks of `set` from the window-start threshold that maximizes `cap` times it plus their energy.
        fun envelopeSubset(set: IntArray, cap: Long, reversed: Boolean): Pair<Long, IntArray> =
            maxEnvelopeSubset(set, cap, est = { windowStart(it, reversed) }, energy = { durMin(it) * resMin(it) })
    }
}

// The first payload entry of a time-table shave. The resources' own kinds start at 1.
internal const val TIME_TABLE = 0
