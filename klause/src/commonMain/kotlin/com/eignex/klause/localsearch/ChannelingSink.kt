package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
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
    private val driver = Move.IntSet(intVar, newValue)
    private var parts: ArrayList<Move>? = null
    private var extraPins: IntHashSet? = null
    private var indicatorFlips: IntHashSet? = null

    /** True iff [intVar] is already claimed, so a contributor must not change it. */
    fun isPinned(intVar: Int): Boolean = intVar == driver.varId || extraPins?.contains(intVar) == true

    /** Claim [intVar] so no later contributor shifts it again. */
    fun pin(intVar: Int) {
        if (intVar == driver.varId) return
        val pins = extraPins ?: IntHashSet().also { extraPins = it }
        pins.add(intVar)
    }

    /** Append [move] as a part of the synthesized compound. */
    fun add(move: Move) {
        val moves = parts ?: ArrayList<Move>(INITIAL_PARTS).also {
            it.add(driver)
            parts = it
        }
        moves.add(move)
    }

    internal fun addIndicatorFlip(boolVar: Int) {
        val indicators = indicatorFlips ?: IntHashSet().also { indicatorFlips = it }
        if (indicators.add(boolVar)) add(Move.BoolFlip(boolVar))
    }

    internal fun carryBinaryChannels(state: LocalSearchState, eligibility: MoveSink) {
        val moves = parts ?: return
        if (moves.none { it is Move.BoolFlip }) return
        val flipped = IntHashSet()
        for (part in moves) {
            if (part is Move.BoolFlip && !flipped.add(part.varId)) flipped.remove(part.varId)
        }
        val visited = IntHashSet()
        val initialSize = moves.size
        for (i in 0 until initialSize) {
            val part = moves[i] as? Move.BoolFlip ?: continue
            val boolVar = part.varId
            if (boolVar !in flipped || !visited.add(boolVar) || !eligibility.allowsBool(boolVar)) continue
            carryBinaryChannels(state, boolVar, eligibility)
        }
    }

    private fun carryBinaryChannels(state: LocalSearchState, boolVar: Int, eligibility: MoveSink) {
        val desired = !state.assignment.boolValue(boolVar)
        for (fid in state.projection.boolOccurrences[boolVar]) {
            val row = (state.problem.factors[fid] as? Linear)?.takeIf { it.isReifiedIntegerRow } ?: continue
            val value = binaryChannelValue(state, row, desired) ?: continue
            val variable = row.vars[0]
            if (isPinned(variable) || !eligibility.allowsInt(variable)) continue
            if (value == state.assignment.intValue(variable)) continue
            pin(variable)
            add(Move.IntSet(variable, value))
        }
    }

    private fun binaryChannelValue(state: LocalSearchState, row: Linear, desired: Boolean): Long? {
        if (row.op != LinearOp.EQ || row.vars.size != 1) return null
        val constants = row.integerConstants ?: return null
        if (constants.coeff(0) != 1L || constants.bound !in 0L..1L) return null
        val domain = state.rootDomains[row.vars[0]]
        if (domain.min < 0L || domain.max > 1L) return null
        val value = if (desired) constants.bound else 1L - constants.bound
        return if (value in domain) value else null
    }

    internal fun toMove(): Move = parts?.let { Move.Compound(it) } ?: driver

    private companion object {
        const val INITIAL_PARTS: Int = 4
    }
}
