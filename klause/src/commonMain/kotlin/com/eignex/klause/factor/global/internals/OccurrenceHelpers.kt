package com.eignex.klause.factor.global.internals

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.values
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RETAINED_REASON_TERMS
import com.eignex.klause.propagation.SurvivorRestrictionHistory
import com.eignex.klause.propagation.absenceLiteral
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.carvedAt
import com.eignex.klause.propagation.holeReasonFor
import com.eignex.klause.propagation.isLazyReason
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap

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

// A fixed operand occupies one value under any translation. An interior root value cites its single equality
// atom so fixed-owner hole explanations collapse across every peer that cites the same owner.
internal fun PropagationState.fixedHallReason(v: Int, value: Long, trail: Int, level: Int): IntArray {
    if (level == 0 && bindingTop == 0) return emptyIntArray()
    val root = rootDomains[v]
    val loNeeded = value > root.min
    val hiNeeded = value < root.max
    return when {
        !loNeeded && !hiNeeded -> emptyIntArray()
        !loNeeded -> singleLitOrEmpty(boundLiteral(v, false, value, trail, level))
        !hiNeeded -> singleLitOrEmpty(boundLiteral(v, true, value, trail, level))
        else -> intArrayOf(Lit.make(atomVarEq(v, value), false))
    }
}

private fun singleLitOrEmpty(lit: Int): IntArray = if (lit == Lit.NONE) emptyIntArray() else intArrayOf(lit)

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
            val holes = HallHoles(state, now, this)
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
                if (lo > root.min) holes.citeBound(x, true, lo, d.min, state.currentLevel)
                var hi = d.max
                while (hi < root.max && root.higher(hi) in values) {
                    state.work += 1L
                    state.finiteWork.check()
                    hi = root.higher(hi)
                }
                if (hi < root.max) holes.citeBound(x, false, hi, d.max, state.currentLevel)
                if (d.holeCount == 0L) continue
                citeHallHoles(state, x, holes)
            }
            premises.forEach { add(it) }
            holes.finish()
        }
    }
    return if (reason.isEmpty() && state.currentLevel == 0) null else reason
}

private fun HallReasonScratch.citeHallHoles(state: PropagationState, x: Int, holes: HallHoles) {
    val d = state.intDomains[x]
    val membership = state.boundHistory.latestSurvivorRestriction(x)?.eagerHallMembership()
    if (membership == null || !citeSurvivorRestrictionHoles(state, x, d, holes, membership)) {
        val root = state.rootDomains[x]
        // A sparse root over a wide span has span-many holes but few root values.
        val members = root.spanOrNull(d.holeCount)
        if (members != null) {
            members.forEachValue { k ->
                state.work += 1L
                state.finiteWork.check()
                if (k > d.min && k < d.max && k !in d && k !in values) holes.cite(x, k, d)
            }
        } else {
            d.forEachHole { k ->
                state.work += 1L
                state.finiteWork.check()
                if (k !in values && k in root) holes.cite(x, k, d)
            }
        }
    }
}

// One shared cause can carve holes across several variables in a Hall set. Single-literal eager reasons collapse
// immediately; multi-literal shared reasons replace their holes across the whole Hall set whenever their net new
// literals do not exceed the holes they cover.
internal class HallHoles(
    private val state: PropagationState,
    private val atTrail: Int,
    private val out: HallReasonScratch,
) {
    private class HoleBatch {
        val vars = IntArrayList()
        val values = LongArrayList()
        val domains = ArrayList<IntDomain>()

        fun add(x: Int, k: Long, d: IntDomain) {
            vars.add(x)
            values.add(k)
            domains.add(d)
        }
    }

    private class BoundBatch {
        val vars = IntArrayList()
        val lowers = IntArrayList()
        val needs = LongArrayList()
        val levels = IntArrayList()

        fun add(x: Int, lower: Boolean, need: Long, level: Int) {
            vars.add(x)
            lowers.add(if (lower) 1 else 0)
            needs.add(need)
            levels.add(level)
        }
    }

    private var batches: LinkedHashMap<IntArray, HoleBatch>? = null
    private var boundBatches: MutableIntObjectMap<BoundBatch>? = null
    private val liveTrail = atTrail == state.undo.size

    fun citeBound(x: Int, lower: Boolean, need: Long, liveBound: Long, atLevel: Int) {
        if (need == liveBound && liveTrail) {
            val ant = if (lower) state.intMinAntecedents[x] else state.intMaxAntecedents[x]
            if (ant != null && !isLazyReason(ant)) {
                if (ant.isEmpty()) return
                if (ant.size == 1) {
                    val lit = ant[0]
                    val groups = boundBatches ?: MutableIntObjectMap<BoundBatch>().also { boundBatches = it }
                    groups.getOrPut(lit) { BoundBatch() }.add(x, lower, need, atLevel)
                    return
                }
            }
        }
        out.add(state.boundLiteral(x, lower, need, atTrail, atLevel))
    }

    fun cite(x: Int, k: Long, d: IntDomain) {
        if (!liveTrail) {
            val carved = state.carvedAt(x, k)
            if (carved !in 0..atTrail) {
                out.add(state.absenceLiteral(x, k, atTrail, d))
                return
            }
        }
        val reason = state.holeReasonFor(x, k)
        when {
            reason == null || isLazyReason(reason) -> out.add(state.absenceLiteral(x, k, atTrail, d))
            reason.isEmpty() -> Unit
            reason.size == 1 -> out.add(reason[0])
            else -> {
                val groups = batches ?: LinkedHashMap<IntArray, HoleBatch>().also { batches = it }
                groups.getOrPut(reason) { HoleBatch() }.add(x, k, d)
            }
        }
    }

    fun finish() {
        finishHoles()
        finishBounds()
    }

    private fun finishHoles() {
        for ((reason, batch) in batches ?: return) {
            var added = 0
            for (lit in reason) if (lit != Lit.NONE && lit !in out) added++
            if (added <= batch.vars.size) {
                for (lit in reason) out.add(lit)
            } else {
                for (i in 0 until batch.vars.size) {
                    out.add(state.absenceLiteral(batch.vars[i], batch.values[i], atTrail, batch.domains[i]))
                }
            }
        }
    }

    private fun finishBounds() {
        val groups = boundBatches ?: return
        groups.forEach { lit, batch ->
            val added = if (lit != Lit.NONE && lit !in out) 1 else 0
            if (added < batch.vars.size) {
                out.add(lit)
            } else {
                for (i in 0 until batch.vars.size) {
                    out.add(
                        state.boundLiteral(
                            batch.vars[i],
                            batch.lowers[i] != 0,
                            batch.needs[i],
                            atTrail,
                            batch.levels[i],
                        )
                    )
                }
            }
        }
    }
}

private fun HallReasonScratch.citeSurvivorRestrictionHoles(
    state: PropagationState,
    x: Int,
    d: IntDomain,
    holes: HallHoles,
    membership: SurvivorRestrictionHistory,
): Boolean {
    if (membership.level == 0) {
        val afterMembers = membership.after.spanOrNull(d.holeCount) ?: return false
        afterMembers.forEachValue { k ->
            if (k > d.min && k < d.max && k !in d && k !in values) holes.cite(x, k, d)
        }
    } else {
        val root = state.rootDomains[x]
        for (lit in requireNotNull(membership.reason)) add(lit)
        for (k in requireNotNull(membership.allowed)) {
            if (k > d.min && k < d.max && k !in d && k !in values && k in root) {
                holes.cite(x, k, d)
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
