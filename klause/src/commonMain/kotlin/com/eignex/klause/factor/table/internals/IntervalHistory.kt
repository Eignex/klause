package com.eignex.klause.factor.table.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.intdomain.AbstractIntDomain
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.SurvivorRestrictionHistory
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.reasonOf
import com.eignex.klause.util.partitionPoint
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntObjectMap

// Scoped to one explanation. Aliased columns and layers share the same history.
internal class IntervalHistories(private val state: PropagationState, private val atTrail: Int) {
    private val byVariable = MutableIntObjectMap<IntervalHistory>()

    operator fun get(variable: Int): IntervalHistory =
        byVariable.getOrPut(variable) { IntervalHistory(state, variable, atTrail) }
}

// domainAt restores whole-domain mutations, including survivor restrictions. Only individual
// interior carves can still hide a witness that was present at the explanation trail.
internal class IntervalHistory(
    private val state: PropagationState,
    private val variable: Int,
    atTrail: Int,
) {
    private val later = LongArrayList()
    private val laterOrder: IntArray
    private val starts = LongArrayList()
    private val ends = LongArrayList()
    private val reasons = ArrayList<IntArray?>()
    private val order: IntArray

    init {
        val history = state.boundHistory
        history.forEachHole(variable) { value ->
            state.checkFiniteWork()
            if (history.carvedAt(variable, value) > atTrail) {
                later.add(value)
            } else if (value in state.rootDomains[variable]) {
                record(value, value, null)
            }
        }
        var entry = history.latestSurvivorRestriction(variable)
        while (entry != null) {
            state.checkFiniteWork()
            if (entry.position <= atTrail && entry.level > 0) recordRestriction(entry)
            entry = entry.previous
        }
        laterOrder = sortedIndices(later)
        order = sortedIndices(starts)
    }

    private fun sortedIndices(values: LongArrayList): IntArray = argsortBy(values.size) { a, b ->
        state.checkFiniteWork()
        values[a].compareTo(values[b])
    }

    private fun record(lo: Long, hi: Long, reason: IntArray?) {
        starts.add(lo)
        ends.add(hi)
        reasons.add(reason)
    }

    // Index only before minus after. Earlier holes in the allowed set still need their own
    // premises, and every removed value belongs to just one change on this path.
    private fun recordRestriction(entry: SurvivorRestrictionHistory) {
        val before = entry.before
        when {
            before.holeCount == 0L -> splitRun(before.min, before.max, entry)
            before is AbstractIntDomain -> before.forEachRun { lo, hi -> splitRun(lo, hi, entry) }
            else -> before.values.forEach { value ->
                state.checkFiniteWork()
                if (value !in entry.after) record(value, value, entry.reason)
            }
        }
    }

    private fun splitRun(lo: Long, hi: Long, entry: SurvivorRestrictionHistory) {
        var start = lo
        while (true) {
            state.checkFiniteWork()
            val kept = entry.after.ceilingOrNull(start)
            if (kept == null || kept > hi) {
                record(start, hi, entry.reason)
                return
            }
            if (start < kept) record(start, kept - 1, entry.reason)
            if (kept == hi) return
            start = kept + 1
        }
    }

    fun hasLaterHole(lo: Long, hi: Long): Boolean {
        val first = partitionPoint(0, laterOrder.size) {
            state.checkFiniteWork()
            later[laterOrder[it]] < lo
        }
        return first < laterOrder.size && later[laterOrder[first]] <= hi
    }

    fun cite(lo: Long, hi: Long, add: (Int) -> Unit) {
        var i = partitionPoint(0, order.size) {
            state.checkFiniteWork()
            ends[order[it]] < lo
        }
        var previous: IntArray? = null
        while (i < order.size && starts[order[i]] <= hi) {
            state.checkFiniteWork()
            val index = order[i++]
            val reason = reasons[index]
            if (reason != null && reason === previous) continue
            val premises = state.reasonOf(reason)
            if (state.runCancelled) throw FinitePropagationInterrupted()
            if (premises == null) {
                citeValues(maxOf(lo, starts[index]), minOf(hi, ends[index]), add)
            } else {
                previous = reason
                for (literal in premises) {
                    state.checkFiniteWork()
                    add(literal)
                }
            }
        }
    }

    // Decisions have no whole-set literal. Each actual exclusion in the requested slice is a premise.
    private fun citeValues(lo: Long, hi: Long, add: (Int) -> Unit) {
        var value = lo
        while (true) {
            state.checkFiniteWork()
            add(Lit.make(state.atomVarEq(variable, value), true))
            if (value == hi) return
            value++
        }
    }
}
