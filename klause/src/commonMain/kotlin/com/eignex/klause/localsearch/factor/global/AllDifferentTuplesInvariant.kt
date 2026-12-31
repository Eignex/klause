package com.eignex.klause.localsearch.factor.global

import com.eignex.klause.factor.global.ALL_DIFFERENT_TUPLES_REPAIR_CAP
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.CountedInvariant
import com.eignex.klause.localsearch.factor.violationChange
import com.eignex.util.collections.IntArrayList

internal class AllDifferentTuplesInvariant(private val tuples: List<IntArray>) : CountedInvariant() {
    // Repeated coordinates within one tuple must update that row only once.
    private val rowsByVariable: Map<Int, IntArray> = run {
        val rows = HashMap<Int, IntArrayList>()
        for ((index, tuple) in tuples.withIndex()) {
            for (variable in tuple) {
                val occurrences = rows.getOrPut(variable) { IntArrayList() }
                if (occurrences.isEmpty() || occurrences[occurrences.size - 1] != index) occurrences.add(index)
            }
        }
        rows.mapValues { it.value.toIntArray() }
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val counts = HashMap<RowKey, Int>()
        val keys = Array(tuples.size) { key(state, it) }
        state.intPayload[factorId] = keys.sumOf { adjust(counts, it, 1) }
        state.refPayload[factorId] = TupleState(keys, counts)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val rows = rowsByVariable[intVar] ?: return 0
        if (state.assignment.intValue(intVar) == newValue) return 0
        val payload = state.refPayload[factorId] as TupleState
        // A probe may stop during any comparison. A zero in this overlay masks a committed count.
        val projected = HashMap<RowKey, Int>()
        var delta = 0
        fun change(key: RowKey, amount: Int) {
            state.checkScoringWork()
            val before = projected[key] ?: payload.counts[key] ?: 0
            val after = before + amount
            projected[key] = after
            delta += maxOf(0, after - 1) - maxOf(0, before - 1)
        }
        for (row in rows) {
            change(payload.keys[row].forProbe(state), -1)
            change(key(state, row, intVar, newValue), 1)
        }
        val excess = state.intPayload[factorId]
        return state.violationChange(before = excess.toLong(), after = (excess + delta).toLong())
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        val rows = rowsByVariable[intVar] ?: return
        val payload = state.refPayload[factorId] as TupleState
        var excess = state.intPayload[factorId]
        for (row in rows) {
            val previous = payload.keys[row]
            val delta = adjust(payload.counts, previous, -1)
            // Only removing the last copy leaves excess unchanged and detaches the key from the map.
            val storage = if (delta == 0) previous.values else null
            val replacement = key(state, row, storage = storage)
            payload.keys[row] = replacement
            excess += delta + adjust(payload.counts, replacement, 1)
        }
        state.intPayload[factorId] = excess
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val payload = state.refPayload[factorId] as TupleState
        val start = state.rng.nextInt(tuples.size)
        for (offset in tuples.indices) {
            state.checkScoringWork()
            val row = (start + offset) % tuples.size
            if (payload.counts.getValue(payload.keys[row].forProbe(state)) < 2) continue
            var emitted = 0
            for (variable in tuples[row]) {
                state.checkScoringWork()
                val current = state.assignment.intValue(variable)
                val domain = state.rootDomains[variable]
                if (current < domain.max) {
                    sink.addChannelingIntSet(state, variable, domain.higher(current))
                    emitted++
                }
                if (current > domain.min) {
                    sink.addChannelingIntSet(state, variable, domain.lower(current))
                    emitted++
                }
                if (emitted >= ALL_DIFFERENT_TUPLES_REPAIR_CAP) return
            }
            if (emitted > 0) return
        }
    }

    private fun key(
        state: LocalSearchState,
        row: Int,
        variable: Int = -1,
        value: Long = 0,
        storage: LongArray? = null,
    ): RowKey {
        val tuple = tuples[row]
        val scoring = if (variable >= 0) state else null
        var hash = 1
        val values = storage ?: LongArray(tuple.size)
        for (i in tuple.indices) {
            scoring?.checkScoringWork()
            val coordinate = tuple[i]
            val entry = if (coordinate == variable) value else state.assignment.intValue(coordinate)
            hash = 31 * hash + entry.hashCode()
            values[i] = entry
        }
        return RowKey(values, hash, scoring)
    }

    // Only temporary lookup keys carry a scoring control. Either operand may be the lookup key.
    private class RowKey(
        val values: LongArray,
        private val hash: Int,
        private val scoring: LocalSearchState?,
    ) {
        fun forProbe(state: LocalSearchState): RowKey = RowKey(values, hash, state)

        override fun hashCode(): Int = hash

        override fun equals(other: Any?): Boolean {
            if (other !is RowKey || hash != other.hash || values.size != other.values.size) return false
            if (values === other.values) return true
            val control = scoring ?: other.scoring ?: return values.contentEquals(other.values)
            for (i in values.indices) {
                control.checkScoringWork()
                if (values[i] != other.values[i]) return false
            }
            return true
        }
    }

    private fun adjust(counts: MutableMap<RowKey, Int>, key: RowKey, change: Int): Int {
        val before = counts[key] ?: 0
        val after = before + change
        // Retaining zero counts would make storage grow with the walk's history.
        if (after == 0) counts.remove(key) else counts[key] = after
        return maxOf(0, after - 1) - maxOf(0, before - 1)
    }

    private class TupleState(val keys: Array<RowKey>, val counts: MutableMap<RowKey, Int>)
}
