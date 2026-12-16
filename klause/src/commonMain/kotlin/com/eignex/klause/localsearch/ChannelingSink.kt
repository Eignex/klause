package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.ReifiedLinear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.Move
import com.eignex.util.collections.IntHashSet

/**
 * Collects the sibling updates [Invariant.contributeChanneling] adds to a value-driven channeling move, seeded with
 * the driving `IntSet(intVar, newValue)`. The first contributor to pin an int variable owns it, so sibling factors
 * cannot propose conflicting shifts.
 */
class ChannelingSink internal constructor(intVar: Int, newValue: Long) {
    private val parts = ArrayList<Move>(INITIAL_PARTS)
    private val pinned = IntHashSet()
    private var indicatorFlips: IntHashSet? = null

    init {
        pinned.add(intVar)
        parts += Move.IntSet(intVar, newValue)
    }

    /** True iff [intVar] is already claimed, so a contributor must not change it. */
    fun isPinned(intVar: Int): Boolean = intVar in pinned

    /** Claim [intVar] so no later contributor shifts it again. */
    fun pin(intVar: Int) {
        pinned.add(intVar)
    }

    /** Append [move] as a part of the synthesized compound. */
    fun add(move: Move) {
        parts += move
    }

    internal fun addIndicatorFlip(boolVar: Int) {
        val indicators = indicatorFlips ?: IntHashSet().also { indicatorFlips = it }
        if (indicators.add(boolVar)) parts += Move.BoolFlip(boolVar)
    }

    internal fun carryBinaryChannels(state: LocalSearchState, eligibility: MoveSink) {
        if (parts.none { it is Move.BoolFlip }) return
        val flipped = IntHashSet()
        for (part in parts) {
            if (part is Move.BoolFlip && !flipped.add(part.varId)) flipped.remove(part.varId)
        }
        val visited = IntHashSet()
        val initialSize = parts.size
        for (i in 0 until initialSize) {
            val part = parts[i] as? Move.BoolFlip ?: continue
            val boolVar = part.varId
            if (boolVar !in flipped || !visited.add(boolVar) || !eligibility.allowsBool(boolVar)) continue
            carryBinaryChannels(state, boolVar, eligibility)
        }
    }

    private fun carryBinaryChannels(state: LocalSearchState, boolVar: Int, eligibility: MoveSink) {
        val desired = !state.assignment.boolValue(boolVar)
        state.projection.booleanOccurrences[boolVar].forEach { fid ->
            val row = state.problem.factors[fid] as? ReifiedLinear ?: return@forEach
            val value = binaryChannelValue(state, row, desired) ?: return@forEach
            val variable = row.vars[0]
            if (isPinned(variable) || !eligibility.allowsInt(variable)) return@forEach
            if (value == state.assignment.intValue(variable)) return@forEach
            pin(variable)
            parts += Move.IntSet(variable, value)
        }
    }

    private fun binaryChannelValue(state: LocalSearchState, row: ReifiedLinear, desired: Boolean): Long? {
        if (row.op != LinearOp.EQ || row.vars.size != 1) return null
        val constants = row.integerConstants ?: return null
        if (constants.coeff(0) != 1L || constants.bound !in 0L..1L) return null
        val domain = state.rootDomains[row.vars[0]]
        if (domain.min < 0L || domain.max > 1L) return null
        val value = if (desired) constants.bound else 1L - constants.bound
        return if (value in domain) value else null
    }

    internal fun toMove(): Move = if (parts.size == 1) parts[0] else Move.Compound(parts)

    private companion object {
        const val INITIAL_PARTS: Int = 4
    }
}
