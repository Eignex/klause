package com.eignex.klause.localsearch.factor.bool

import com.eignex.klause.factor.bool.BOOL_PAIR_PROPOSAL_CAP
import com.eignex.klause.factor.bool.internals.PB_NO_LOWER
import com.eignex.klause.factor.bool.internals.PB_NO_UPPER
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.factor.arithmetic.forEachRepairIndex
import com.eignex.klause.localsearch.factor.bool.internals.rangeDistance
import com.eignex.klause.localsearch.factor.bool.internals.updateBreakMake
import com.eignex.klause.localsearch.factor.bool.internals.weightedTrueSum
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableLongObjectMap
import kotlin.math.abs

// `lower ≤ Σ weights(i)·literals(i) ≤ upper` with the weighted sum as the payload. [literals] are sorted and distinct,
// so the literals of a variable are neighbours and follow the order of [boolVars]. [PB_NO_LOWER] and [PB_NO_UPPER]
// leave a side open.
internal class PseudoBooleanInvariant(
    private val weights: LongConstList,
    private val literals: IntArray,
    private val boolVars: IntArray,
    private val lower: Long,
    private val upper: Long,
) : Invariant {

    private val oneSided = lower == PB_NO_LOWER || upper == PB_NO_UPPER
    private val maxFlip: Long
    private val secondFlip: Long
    private val maxVariable: Int
    private val singlePolarity = boolVars.size == literals.size
    private val firstVariable = boolVars.firstOrNull() ?: 0

    init {
        var largest = 0L
        var second = 0L
        var heaviest = -1
        forEachSignedWeight { variable, change ->
            val magnitude = abs(change)
            if (magnitude > largest) {
                second = largest
                largest = magnitude
                heaviest = variable
            } else {
                second = maxOf(second, magnitude)
            }
        }
        maxFlip = largest
        secondFlip = second
        maxVariable = heaviest
    }

    private fun signedTerm(term: Int): Long =
        if (Lit.isPositive(literals[term])) weights.at(term) else -weights.at(term)

    private inline fun forEachSignedWeight(visit: (Int, Long) -> Unit) {
        var term = 0
        while (term < literals.size) {
            val variable = Lit.variable(literals[term])
            var weight = 0L
            do {
                weight += signedTerm(term)
                term++
            } while (term < literals.size && Lit.variable(literals[term]) == variable)
            visit(variable, weight)
        }
    }

    private fun signedForVar(variable: Int): Long {
        // A consecutive prefix needs no search. A gap or a second polarity can shift the term index.
        val offset = variable - firstVariable
        if (singlePolarity && offset in literals.indices && Lit.variable(literals[offset]) == variable) {
            return signedTerm(offset)
        }
        val first = literals.binarySearchInt(Lit.make(variable, positive = true))
        var term = if (first < 0) first.inv() else first
        var weight = 0L
        while (term < literals.size && Lit.variable(literals[term]) == variable) {
            weight += signedTerm(term)
            term++
        }
        return weight
    }

    // The change of the sum when `boolVars[index]` flips.
    private fun flipChangeAt(state: LocalSearchState, index: Int): Long {
        val variable = boolVars[index]
        val signed = if (singlePolarity) signedTerm(index) else signedForVar(variable)
        return if (state.assignment.boolValue(variable)) -signed else signed
    }

    private fun holds(sum: Long): Boolean = sum in lower..upper

    private fun distance(sum: Long): Long = rangeDistance(sum, lower, upper)

    private fun degree(sum: Long, softCap: Int): Int {
        val distance = distance(sum)
        return if (distance == 0L) 0 else compressViolation(distance, softCap)
    }

    // How far the sum may move either way before the row breaks; negative in a violated row.
    private fun slack(sum: Long): Long = minOf(
        if (lower == PB_NO_LOWER) Long.MAX_VALUE else sum - lower,
        if (upper == PB_NO_UPPER) Long.MAX_VALUE else upper - sum,
    )

    override fun initialize(state: LocalSearchState, factorId: Int) {
        state.longPayload[factorId] = weightedTrueSum(state, weights, literals)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = !holds(state.longPayload[factorId])

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        degree(state.longPayload[factorId], state.violationSoftCap)

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val signed = signedForVar(boolVar)
        val change = if (state.assignment.boolValue(boolVar)) -signed else signed
        val sum = state.longPayload[factorId]
        return degree(sum + change, state.violationSoftCap) - degree(sum, state.violationSoftCap)
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        val signed = signedForVar(boolVar)
        state.longPayload[factorId] += if (state.assignment.boolValue(boolVar)) signed else -signed
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val sum = state.longPayload[factorId]
        val current = distance(sum)
        if (current == 0L) return
        forEachRepairIndex(state, boolVars.size) { i ->
            val change = flipChangeAt(state, i)
            if (change != 0L && distance(sum + change) <= current) sink.addChannelingBoolFlip(state, boolVars[i])
        }
    }

    // Single flips that keep the row satisfied, and pairs whose changes cancel.
    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val sum = state.longPayload[factorId]
        val decreasingByDelta = MutableLongObjectMap<IntArrayList>()
        val increasingByDelta = MutableLongObjectMap<IntArrayList>()
        forEachRepairIndex(state, boolVars.size) { i ->
            val v = boolVars[i]
            val change = flipChangeAt(state, i)
            if (holds(sum + change)) sink.addBoolFlip(v)
            if (change < 0L) {
                decreasingByDelta.getOrPut(-change) { IntArrayList() }.add(v)
            } else if (change > 0L) {
                increasingByDelta.getOrPut(change) { IntArrayList() }.add(v)
            }
        }
        val pairs = ArrayList<FlipPairs>()
        decreasingByDelta.forEach { delta, decreasing ->
            increasingByDelta[delta]?.let { pairs.add(FlipPairs(decreasing, it)) }
        }
        proposePairs(state, pairs, sink)
    }

    private class FlipPairs(private val decreasing: IntArrayList, private val increasing: IntArrayList) {
        val count: Int get() = decreasing.size * increasing.size

        fun propose(index: Int, sink: MoveSink) =
            sink.addBoolPair(decreasing[index / increasing.size], increasing[index % increasing.size])
    }

    private fun proposePairs(state: LocalSearchState, pairs: List<FlipPairs>, sink: MoveSink) {
        val total = pairs.sumOf { it.count }
        if (total <= BOOL_PAIR_PROPOSAL_CAP) {
            for (group in pairs) for (index in 0 until group.count) group.propose(index, sink)
            return
        }
        repeat(BOOL_PAIR_PROPOSAL_CAP) {
            var index = state.rng.nextInt(total)
            var group = 0
            while (index >= pairs[group].count) index -= pairs[group++].count
            pairs[group].propose(index, sink)
        }
    }

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        val signedFlipped = signedForVar(flippedVar)
        if (signedFlipped == 0L) return
        val newSum = state.longPayload[factorId]
        val oldSum = newSum - if (state.assignment.boolValue(flippedVar)) signedFlipped else -signedFlipped
        if (updateSlackBreak(state, flippedVar, oldSum, newSum)) return

        if (oneSided) {
            val cap = minOf(state.violationSoftCap, Int.MAX_VALUE - 1).toLong()
            val before = distance(oldSum)
            val after = distance(newSum)
            // Inside the strictly increasing part of a violated inequality, any nonzero change
            // has the same score direction from either sum. Only the flipped variable reverses.
            if (before in 1L..cap && after in 1L..cap) {
                val direction = after.compareTo(before)
                state.updateBreakMake(flippedVar, direction, -direction)
                return
            }
        }

        val cap = state.violationSoftCap
        val oldDegree = degree(oldSum, cap)
        val newDegree = degree(newSum, cap)
        forEachSignedWeight { variable, signed ->
            if (signed == 0L) return@forEachSignedWeight
            val change = if (state.assignment.boolValue(variable)) -signed else signed
            val oldChange = if (variable == flippedVar) -change else change
            val before = degree(oldSum + oldChange, cap) - oldDegree
            val after = degree(newSum + change, cap) - newDegree
            state.updateBreakMake(variable, before, after)
        }
    }

    private fun updateSlackBreak(state: LocalSearchState, flippedVar: Int, oldSum: Long, newSum: Long): Boolean {
        // When the slack covers the second-largest flip, only the largest can break the row.
        // If that was the move itself, flipping back also satisfies the row.
        val slack = minOf(slack(oldSum), slack(newSum))
        if (slack < secondFlip) return false
        if (flippedVar == maxVariable || slack >= maxFlip) return true
        val signed = signedForVar(maxVariable)
        val change = if (state.assignment.boolValue(maxVariable)) -signed else signed
        state.updateBreakMake(
            maxVariable, if (holds(oldSum + change)) 0 else 1, if (holds(newSum + change)) 0 else 1,
        )
        return true
    }
}
