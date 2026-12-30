package com.eignex.klause.factor.global.internals

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RETAINED_REASON_TERMS
import com.eignex.klause.propagation.SurvivorRestrictionHistory
import com.eignex.klause.propagation.absenceLiteral
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.isLazyReason
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.LongArrayList

internal inline fun PropagationState.withHallScratch(build: HallReasonScratch.() -> Unit): IntArray {
    val scratch = hallReasonScratch ?: HallReasonScratch()
    // Resolving a historical bound can request another explanation in this state.
    hallReasonScratch = null
    scratch.build()
    val reason = scratch.literals.toIntArray()
    if (scratch.values.size <= RETAINED_REASON_TERMS && reason.size <= RETAINED_REASON_TERMS) {
        scratch.clear()
        hallReasonScratch = scratch
    }
    return reason
}

// A fixed operand occupies one value under any translation. Neither bound can lift.
internal fun PropagationState.fixedHallReason(v: Int, value: Long, trail: Int, level: Int): IntArray {
    val lo = boundLiteral(v, true, value, trail, level)
    val hi = boundLiteral(v, false, value, trail, level)
    return when {
        lo == Lit.NONE && hi == Lit.NONE -> emptyIntArray()
        lo == Lit.NONE -> intArrayOf(hi)
        hi == Lit.NONE || hi == lo -> intArrayOf(lo)
        else -> intArrayOf(lo, hi)
    }
}

// A scoped set assumption has no literal for whole-set membership; skip matching when citing its exclusions
// would walk past the domain-walk cap.
internal fun hasUnexplainableHoleGap(state: PropagationState, variable: Int): Boolean {
    val domain = state.intDomains[variable]
    if (domain.holeCount <= DEFAULT_DOMAIN_WALK_CAP) return false
    val history = state.boundHistory.latestSurvivorRestriction(variable) ?: return false
    return state.rootDomains[variable].spanOrNull(DEFAULT_DOMAIN_WALK_CAP) == null &&
        history.eagerHallMembership() == null
}

// Reason that hall is confined to the union of its domains: per variable, its bound lifted to the nearest value
// outside the union and each hole the union lacks. Holes inside the union and variables outside hall play no part.
internal fun hallReason(state: PropagationState, hall: IntArray, premises: IntArray): IntArray? {
    val now = state.undo.size
    val reason = if (hall.size == 1 && premises.isEmpty() && state.intDomains[hall[0]].isFixed) {
        state.work += 1L
        state.finiteWork.check()
        state.fixedHallReason(hall[0], state.intDomains[hall[0]].min, now, state.currentLevel)
    } else {
        state.withHallScratch {
            for (x in hall) {
                state.work += 1L
                state.finiteWork.check()
                state.intDomains[x].values.forEachValue {
                    state.work += 1L
                    state.finiteWork.check()
                    values.add(it)
                }
            }
            for (x in hall) {
                state.work += 1L
                state.finiteWork.check()
                val d = state.intDomains[x]
                val root = state.rootDomains[x]
                if (d === root) continue
                var lo = d.min
                while (lo > root.min && root.lower(lo) in values) {
                    state.work += 1L
                    state.finiteWork.check()
                    lo = root.lower(lo)
                }
                if (lo > root.min) add(state.boundLiteral(x, true, lo, now, state.currentLevel))
                var hi = d.max
                while (hi < root.max && root.higher(hi) in values) {
                    state.work += 1L
                    state.finiteWork.check()
                    hi = root.higher(hi)
                }
                if (hi < root.max) add(state.boundLiteral(x, false, hi, now, state.currentLevel))
                if (d.holeCount == 0L) continue
                citeHallHoles(state, x, now)
            }
            premises.forEach { add(it) }
        }
    }
    return if (reason.isEmpty() && state.currentLevel == 0) null else reason
}

private fun HallReasonScratch.citeHallHoles(state: PropagationState, x: Int, now: Int) {
    val holes = HallHoles(state, x, now, this)
    val membership = state.boundHistory.latestSurvivorRestriction(x)?.eagerHallMembership()
    if (membership == null || !citeSurvivorRestrictionHoles(state, x, holes, membership)) {
        val d = state.intDomains[x]
        val root = state.rootDomains[x]
        // A sparse root over a wide span has span-many holes but few root values.
        val members = root.spanOrNull(d.holeCount)
        if (members != null) {
            members.forEachValue { k ->
                state.work += 1L
                state.finiteWork.check()
                if (k > d.min && k < d.max && k !in d && k !in values) holes.cite(k)
            }
        } else {
            d.forEachHole { k ->
                state.work += 1L
                state.finiteWork.check()
                if (k !in values && k in root) holes.cite(k)
            }
        }
    }
    holes.finish()
}

// One batch can carve many values under the same premises. Resolve those holes together only
// when their shared reason is shorter. Decisions and deferred explanations keep their point atoms.
private class HallHoles(
    private val state: PropagationState,
    private val x: Int,
    private val now: Int,
    private val out: HallReasonScratch,
) {
    private var batches: LinkedHashMap<IntArray, LongArrayList>? = null

    fun cite(k: Long) {
        val reason = state.holeReasonFor(x, k)
        when {
            reason == null || isLazyReason(reason) -> out.add(state.absenceLiteral(x, k, now))
            reason.isEmpty() -> Unit
            reason.size == 1 -> out.add(reason[0])
            else -> {
                val groups = batches ?: LinkedHashMap<IntArray, LongArrayList>().also { batches = it }
                groups.getOrPut(reason) { LongArrayList() }.add(k)
            }
        }
    }

    fun finish() {
        for ((reason, holes) in batches ?: return) {
            if (reason.size < holes.size) {
                for (lit in reason) out.add(lit)
            } else {
                for (i in 0 until holes.size) out.add(state.absenceLiteral(x, holes[i], now))
            }
        }
    }
}

private fun HallReasonScratch.citeSurvivorRestrictionHoles(
    state: PropagationState,
    x: Int,
    holes: HallHoles,
    membership: SurvivorRestrictionHistory,
): Boolean {
    val d = state.intDomains[x]
    if (membership.level == 0) {
        val afterMembers = membership.after.spanOrNull(d.holeCount) ?: return false
        afterMembers.forEachValue { k ->
            if (k > d.min && k < d.max && k !in d && k !in values) holes.cite(k)
        }
    } else {
        val root = state.rootDomains[x]
        for (lit in requireNotNull(membership.reason)) add(lit)
        for (k in requireNotNull(membership.allowed)) {
            if (k > d.min && k < d.max && k !in d && k !in values && k in root) {
                holes.cite(k)
            }
        }
    }
    return true
}

private fun SurvivorRestrictionHistory.eagerHallMembership(): SurvivorRestrictionHistory? {
    var entry: SurvivorRestrictionHistory? = this
    while (entry != null) {
        if (entry.level == 0 || (entry.reason != null && !isLazyReason(entry.reason) && entry.allowed != null)) {
            return entry
        }
        entry = entry.previous
    }
    return null
}

internal inline fun countPresentOccurrences(
    vars: IntArray,
    intVar: Int,
    state: LocalSearchState,
    crossinline isPresent: (state: LocalSearchState, idx: Int) -> Boolean,
): Int {
    var c = 0
    for (i in vars.indices) if (vars[i] == intVar && isPresent(state, i)) c++
    return c
}
