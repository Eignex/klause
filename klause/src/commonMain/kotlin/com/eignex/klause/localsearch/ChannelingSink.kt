package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntHashSet

/**
 * Collects the sibling updates [Invariant.contributeChanneling] adds to a value-driven channeling move, seeded with
 * the driving `IntSet(intVar, newValue)`. The first contributor to pin an int variable owns it, so sibling factors
 * cannot propose conflicting shifts.
 */
class ChannelingSink internal constructor(private val intVar: Int, private val newValue: Long) {
    private var parts: ArrayList<Move>? = null
    private var extraPins: IntHashSet? = null
    private var indicatorFlips: IntHashSet? = null
    private var hasDirectFlips = false

    /** True iff [intVar] is already claimed, so a contributor must not change it. */
    fun isPinned(intVar: Int): Boolean = intVar == this.intVar || extraPins?.contains(intVar) == true

    /** Claim [intVar] so no later contributor shifts it again. */
    fun pin(intVar: Int) {
        if (intVar == this.intVar) return
        val pins = extraPins ?: IntHashSet().also { extraPins = it }
        pins.add(intVar)
    }

    /** Append [move] as a part of the synthesized compound. */
    fun add(move: Move) {
        if (move is Move.BoolFlip) hasDirectFlips = true
        append(move)
    }

    private fun append(move: Move) {
        val moves = parts ?: ArrayList<Move>(CHANNELING_SINK_INITIAL_PARTS).also {
            it.add(Move.IntSet(intVar, newValue))
            parts = it
        }
        moves.add(move)
    }

    internal fun addIndicatorFlip(boolVar: Int) {
        val indicators = indicatorFlips ?: IntHashSet().also { indicatorFlips = it }
        if (indicators.add(boolVar)) append(Move.BoolFlip(boolVar))
    }

    internal fun carryBinaryChannels(state: LocalSearchState, eligibility: MoveSink) {
        val moves = parts ?: return
        if (!hasDirectFlips && indicatorFlips == null) return
        // Indicator flips are unique. Direct contributions can repeat or cancel an indicator.
        val remaining = if (hasDirectFlips) oddFlips(moves) else null
        val initialSize = moves.size
        for (i in 0 until initialSize) {
            val part = moves[i] as? Move.BoolFlip ?: continue
            val boolVar = part.varId
            if (remaining?.remove(boolVar) == false || !eligibility.allowsBool(boolVar)) continue
            carryBinaryChannels(state, boolVar, eligibility)
        }
    }

    private fun oddFlips(moves: List<Move>): IntHashSet {
        val flipped = IntHashSet()
        for (part in moves) {
            if (part is Move.BoolFlip && !flipped.add(part.varId)) flipped.remove(part.varId)
        }
        return flipped
    }

    private fun carryBinaryChannels(state: LocalSearchState, boolVar: Int, eligibility: MoveSink) {
        val desired = !state.assignment.boolValue(boolVar)
        for (fid in state.projection.boolOccurrences[boolVar]) {
            val row = state.problem.factors[fid].asValueIndicator() ?: continue
            val value = binaryChannelValue(state, row, desired) ?: continue
            if (value !in state.rootDomains[row.vars[0]]) continue
            val variable = row.vars[0]
            if (isPinned(variable) || !eligibility.allowsInt(variable)) continue
            if (value == state.assignment.intValue(variable)) continue
            pin(variable)
            add(Move.IntSet(variable, value))
        }
    }

    internal fun contribute(
        state: LocalSearchState,
        intVar: Int,
        newValue: Long,
        contributors: IntArray = state.channelingFactors(intVar),
    ) {
        val current = state.assignment.intValue(intVar)
        for (fid in contributors) {
            state.factors[fid].contributeChanneling(state, fid, intVar, current, newValue, this)
        }
    }

    internal fun toParts(): List<Move> = parts ?: listOf(Move.IntSet(intVar, newValue))

    internal fun compoundOrNull(): Move.Compound? = parts?.let { Move.Compound(it) }

    internal fun toMove(): Move = compoundOrNull() ?: Move.IntSet(intVar, newValue)
}

// The parts that set `coordinates` together while every variable of `held` stays pinned. A coordinate's own
// counter-shifts cannot reconcile the combined change and may overwrite another coordinate, so only its indicator
// flips join; `contributing` alone, when given, takes its factors' full contribution.
internal fun jointParts(
    state: LocalSearchState,
    coordinates: List<Move.IntSet>,
    held: IntArray,
    eligibility: MoveSink,
    contributing: Int = -1,
): List<Move> {
    val joint = ChannelingSink(coordinates[0].varId, coordinates[0].newValue)
    for (variable in held) joint.pin(variable)
    for (i in 1 until coordinates.size) joint.add(coordinates[i])
    for (coordinate in coordinates) {
        if (coordinate.varId == contributing) {
            joint.contribute(state, coordinate.varId, coordinate.newValue)
            continue
        }
        val channeling = state.channelingCompound(coordinate.varId, coordinate.newValue) ?: continue
        for (part in channeling.parts) if (part is Move.BoolFlip) joint.addIndicatorFlip(part.varId)
    }
    joint.carryBinaryChannels(state, eligibility)
    return joint.toParts()
}

// This factor as a row `indicator <-> x = k` over the one variable `x`; null for any other factor.
internal fun Factor.asValueIndicator(): Linear? = (this as? Linear)?.takeIf {
    it.isReifiedIntegerRow && it.op == LinearOp.EQ && it.vars.size == 1 && it.integerConstants?.coeff(0) == 1L
}

// The value a 0/1 variable takes when its value indicator `row` evaluates to `truth`; null over any other domain.
internal fun binaryChannelValue(state: LocalSearchState, row: Linear, truth: Boolean): Long? {
    val constants = row.integerConstants?.takeIf { it.bound in 0L..1L } ?: return null
    val domain = state.rootDomains[row.vars[0]]
    if (domain.min < 0L || domain.max > 1L) return null
    return if (truth) constants.bound else 1L - constants.bound
}
