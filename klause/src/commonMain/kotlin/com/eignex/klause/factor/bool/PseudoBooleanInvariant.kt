package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.nonReifiedBoolUpdateBreakMakeLoop
import com.eignex.klause.factor.bool.internals.pbDegree
import com.eignex.klause.factor.bool.internals.pbDistance
import com.eignex.klause.factor.bool.internals.pbHolds
import com.eignex.klause.factor.bool.internals.updateBreakMake
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.model.PbOp
import com.eignex.klause.solution.Move.BoolFlip
import com.eignex.util.arrays.binarySearchInt
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableLongObjectMap
import kotlin.math.abs

internal class PseudoBooleanInvariant(
    private val source: PseudoBoolean,
) : Invariant {

    private val words get() = checkNotNull(source.integerConstants)
    private val literals get() = source.literals
    private val op get() = source.op
    private val bound get() = words.bound
    private val maxFlip = largestFlip()
    private val singlePolarity = source.boolVars.size == literals.size
    private val firstVariable = source.boolVars.firstOrNull() ?: 0

    private fun largestFlip(): Long {
        if (op == PbOp.EQ) return 0L
        val weights = words.coefficients
        var largest = 0L
        var term = 0
        while (term < literals.size) {
            val variable = Lit.variable(literals[term])
            var change = 0L
            do {
                change += signed(literals[term], weights.at(term))
                term++
            } while (term < literals.size && Lit.variable(literals[term]) == variable)
            largest = maxOf(largest, abs(change))
        }
        return largest
    }

    private fun signedForVar(variable: Int, weights: LongConstList = words.coefficients): Long {
        // A consecutive prefix needs no search. A gap or a second polarity can shift the term index.
        val offset = variable - firstVariable
        if (singlePolarity && offset in literals.indices && Lit.variable(literals[offset]) == variable) {
            return signed(literals[offset], weights.at(offset))
        }
        val first = literals.binarySearchInt(Lit.make(variable, positive = true))
        var term = if (first < 0) first.inv() else first
        var weight = 0L
        while (term < literals.size && Lit.variable(literals[term]) == variable) {
            weight += signed(literals[term], weights.at(term))
            term++
        }
        return weight
    }

    private fun signed(literal: Int, weight: Long): Long = if (Lit.isPositive(literal)) weight else -weight

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val weights = words.coefficients
        var sum = 0L
        for (i in literals.indices) {
            if (Lit.evaluate(literals[i], state.assignment.boolValue(Lit.variable(literals[i])))) {
                sum += weights.at(i)
            }
        }
        state.longPayload[factorId] = sum
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        !pbHolds(state.longPayload[factorId], op, bound)

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        pbDegree(state.longPayload[factorId], op, bound, state.violationSoftCap)

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val signed = signedForVar(boolVar)
        val pre = state.assignment.boolValue(boolVar)
        val change = if (pre) -signed else signed
        val sum = state.longPayload[factorId]
        return pbDegree(
            sum + change,
            op,
            bound,
            state.violationSoftCap,
        ) - pbDegree(sum, op, bound, state.violationSoftCap)
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        val signed = signedForVar(boolVar)
        state.longPayload[factorId] += if (state.assignment.boolValue(boolVar)) signed else -signed
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val sum = state.longPayload[factorId]
        if (pbHolds(sum, op, bound)) return
        val curDist = pbDistance(sum, op, bound)
        val weights = words.coefficients
        for (i in literals.indices) {
            val lit = literals[i]
            val v = Lit.variable(lit)
            val isTrue = Lit.evaluate(lit, state.assignment.boolValue(v))
            val weight = weights.at(i)
            val change = if (isTrue) -weight else weight
            if (pbDistance(sum + change, op, bound) <= curDist) sink.addChannelingBoolFlip(state, v)
        }
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (literals.size < 2) return
        val sum = state.longPayload[factorId]
        val weights = words.coefficients
        val trueByWeight = MutableLongObjectMap<IntArrayList>()
        val falseByWeight = MutableLongObjectMap<IntArrayList>()
        for (i in literals.indices) {
            val lit = literals[i]
            val v = Lit.variable(lit)
            val isTrue = Lit.evaluate(lit, state.assignment.boolValue(v))
            val effW = signed(lit, weights.at(i))
            val bucket = if (isTrue) trueByWeight else falseByWeight
            bucket.getOrPut(effW) { IntArrayList() }.add(v)
        }
        var proposed = 0
        trueByWeight.forEach { w, trueVars ->
            if (proposed < BOOL_PAIR_PROPOSAL_CAP) {
                val falseVars = falseByWeight[w]
                if (falseVars != null) {
                    for (i in 0 until trueVars.size) {
                        for (j in 0 until falseVars.size) {
                            if (trueVars[i] == falseVars[j]) continue
                            sink.addCompound(
                                listOf(
                                    BoolFlip(trueVars[i]),
                                    BoolFlip(falseVars[j]),
                                ),
                            )
                            proposed++
                            if (proposed >= BOOL_PAIR_PROPOSAL_CAP) return@forEach
                        }
                    }
                }
            }
        }
        val slack = when (op) {
            PbOp.LE -> bound - sum
            PbOp.GE -> sum - bound
            PbOp.EQ -> 0L
        }
        if (slack > 0L) {
            for (i in literals.indices) {
                val lit = literals[i]
                val v = Lit.variable(lit)
                val isTrue = Lit.evaluate(lit, state.assignment.boolValue(v))
                val weight = weights.at(i)
                val change = if (isTrue) -weight else weight
                val newSum = sum + change
                if (op == PbOp.LE && newSum <= bound) {
                    sink.addBoolFlip(v)
                } else if (op == PbOp.GE && newSum >= bound) {
                    sink.addBoolFlip(v)
                }
            }
        }
    }

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        val words = words
        val weights = words.coefficients
        val signedFlipped = signedForVar(flippedVar, weights)
        if (signedFlipped == 0L) return
        val newSum = state.longPayload[factorId]
        val flippedPost = state.assignment.boolValue(flippedVar)
        val changeV = if (flippedPost) signedFlipped else -signedFlipped
        val oldSum = newSum - changeV
        val op = op

        // If both assignments can absorb every single flip, every break and make contribution stays zero.
        if (op == PbOp.LE && words.bound - maxOf(oldSum, newSum) >= maxFlip) return
        if (op == PbOp.GE && minOf(oldSum, newSum) - words.bound >= maxFlip) return

        if (op != PbOp.EQ) {
            val before = pbDistance(oldSum, op, words.bound)
            val after = pbDistance(newSum, op, words.bound)
            val cap = minOf(state.violationSoftCap, Int.MAX_VALUE - 1).toLong()
            // Inside the strictly increasing part of a violated inequality, any nonzero change
            // has the same score direction from either sum. Only the flipped variable reverses.
            if (before in 1L..cap && after in 1L..cap) {
                val direction = after.compareTo(before)
                state.updateBreakMake(flippedVar, direction, -direction)
                return
            }
        }

        // The variables and canonical literals follow the same variable order.
        var term = 0
        nonReifiedBoolUpdateBreakMakeLoop(state, flippedVar, { variable ->
            var weight = 0L
            while (term < literals.size && Lit.variable(literals[term]) == variable) {
                weight += signed(literals[term], weights.at(term))
                term++
            }
            weight
        }, source.boolVars, oldSum, newSum) { sum, cap ->
            pbDegree(sum, op, words.bound, cap)
        }
    }
}
