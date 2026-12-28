package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.violationChange
import com.eignex.klause.ir.randomValue
import com.eignex.klause.ir.values
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.movesource.PairSwap
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

internal class AffineDistinctInvariant(private val vars: IntArray, private val offsets: List<BigInt>) : Invariant {
    private val positions = MutableIntObjectMap<IntArrayList>()
    private val sources: IntArray
    private val wordOffsets = if (offsets.all { it.fitsLong() }) {
        LongArray(vars.size) { offsets[it].toLongExact() }
    } else null

    init {
        val ordered = IntArrayList()
        for (i in vars.indices) {
            positions.getOrPut(vars[i]) {
                ordered.add(vars[i])
                IntArrayList()
            }.add(i)
        }
        sources = ordered.toIntArray()
    }

    // Keep every offset on the exact path if any is wide. A wide offset and a negative source
    // can still produce the same key as a word-sized offset.
    private inner class Counts {
        private val words = MutableLongIntMap()
        private val exact = HashMap<BigInt, Int>()
        var excess = 0

        fun contains(position: Int, source: Long): Boolean {
            val key = word(position, source) ?: return value(position, source) in exact
            return words.containsKey(key)
        }

        fun duplicates(): List<BigInt> {
            val keys = exact.filterValues { it > 1 }.keys.toMutableList()
            words.forEach { key, count -> if (count > 1) keys.add(bigIntOf(key)) }
            keys.sortWith { a, b -> a.compareTo(b) }
            return keys
        }

        fun change(position: Int, source: Long, delta: Int): Int {
            val key = word(position, source)
            val after = if (key != null) {
                val count = words.addTo(key, delta)
                if (count == 0) words.remove(key)
                count
            } else {
                val wide = value(position, source)
                val count = (exact[wide] ?: 0) + delta
                if (count == 0) exact.remove(wide) else exact[wide] = count
                count
            }
            val before = after - delta
            return maxOf(0, after - 1) - maxOf(0, before - 1)
        }
    }

    private fun word(position: Int, source: Long): Long? = wordOffsets?.let { addExactOrNull(source, it[position]) }

    private fun value(position: Int, source: Long): BigInt = bigIntOf(source) + offsets[position]

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val counts = Counts()
        for (i in vars.indices) counts.excess += counts.change(i, state.assignment.intValue(vars[i]), 1)
        state.refPayload[factorId] = counts
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        (state.refPayload[factorId] as Counts).excess > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        compressViolation((state.refPayload[factorId] as Counts).excess.toLong(), state.violationSoftCap)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val oldValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return 0
        val affected = positions[intVar] ?: return 0
        val counts = state.refPayload[factorId] as Counts
        var delta = 0
        for (k in 0 until affected.size) delta += counts.change(affected[k], oldValue, -1)
        for (k in 0 until affected.size) delta += counts.change(affected[k], newValue, 1)
        for (k in affected.size - 1 downTo 0) counts.change(affected[k], newValue, -1)
        for (k in affected.size - 1 downTo 0) counts.change(affected[k], oldValue, 1)
        return state.violationChange(before = counts.excess.toLong(), after = (counts.excess + delta).toLong())
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val newValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return 0
        val affected = positions[intVar] ?: return 0
        val counts = state.refPayload[factorId] as Counts
        val before = counts.excess
        for (k in 0 until affected.size) counts.excess += counts.change(affected[k], oldValue, -1)
        for (k in 0 until affected.size) counts.excess += counts.change(affected[k], newValue, 1)
        return state.violationChange(before = before.toLong(), after = counts.excess.toLong())
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val counts = state.refPayload[factorId] as Counts
        if (counts.excess == 0) return
        val duplicates = counts.duplicates()
        var selected = duplicates.first()
        for (i in duplicates.indices) if (state.rng.nextInt(i + 1) == 0) selected = duplicates[i]
        val selectedWord = if (wordOffsets != null && selected.fitsLong()) selected.toLongExact() else null
        var occupant = -1
        var seen = 0
        for (i in vars.indices) {
            val source = state.assignment.intValue(vars[i])
            if (selectedWord != null) {
                if (word(i, source) != selectedWord) continue
            } else if (value(i, source) != selected) continue
            if (state.rng.nextInt(++seen) == 0) occupant = i
        }
        if (occupant < 0) return
        val variable = vars[occupant]
        val owner = state.seeding.ownerInt?.get(variable) ?: -1
        if (owner >= 0) {
            // A plain seeded AllDifferent can preserve its occupied values through its own swap kernel.
            (state.factors[owner] as? AllDifferentInvariant)?.proposeOwnedSwaps(state, owner, variable, sink)
            return
        }
        proposeSourceSwaps(state, variable, sink)
        val domain = state.rootDomains[variable]
        val targets = LongArray(ALL_DIFFERENT_REPAIR_TARGETS)
        var filled = 0
        var candidates = 0
        fun consider(source: Long) {
            if (counts.contains(occupant, source)) return
            candidates++
            if (filled < targets.size) targets[filled++] = source else {
                val slot = state.rng.nextInt(candidates)
                if (slot < targets.size) targets[slot] = source
            }
        }
        if (domain.spanOrNull(DEFAULT_DOMAIN_WALK_CAP) != null) {
            domain.values.forEach(::consider)
        } else {
            consider(domain.min)
            consider(domain.max)
            repeat(state.tuning.wideDomainDraws) { consider(domain.randomValue(state.rng)) }
        }
        for (i in 0 until filled) sink.addChannelingIntSet(state, variable, targets[i])
        if (filled > 0) return
        val current = state.assignment.intValue(variable)
        if (current < domain.max) sink.addChannelingIntSet(state, variable, domain.higher(current))
        if (current > domain.min) sink.addChannelingIntSet(state, variable, domain.lower(current))
    }

    private fun proposeSourceSwaps(state: LocalSearchState, variable: Int, sink: MoveSink) {
        if (!sink.allowsInt(variable)) return
        val before = sink.size
        val start = state.rng.nextInt(sources.size)
        val attempts = minOf(sources.size, GLOBAL_STRUCTURED_MOVE_CAP *
            GLOBAL_MOVE_ATTEMPT_STRIDE)
        for (step in 0 until attempts) {
            val other = sources[(start + step) % sources.size]
            if (!sink.allowsInt(other)) continue
            val move = PairSwap.intSwapMove(state, variable, other, sameShape = false, checkOwner = true) ?: continue
            sink.addCompound(move.parts)
            if (sink.size - before >= GLOBAL_STRUCTURED_MOVE_CAP) break
        }
    }
}
