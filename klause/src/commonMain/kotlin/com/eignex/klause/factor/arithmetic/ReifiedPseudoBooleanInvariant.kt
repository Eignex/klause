package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.bool.internals.pbDistance
import com.eignex.klause.factor.bool.internals.pbHolds
import com.eignex.klause.factor.bool.internals.reifiedBoolApply
import com.eignex.klause.factor.bool.internals.reifiedBoolDelta
import com.eignex.klause.factor.bool.internals.reifiedBoolUpdateBreakMake
import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move.BoolFlip
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.model.PbOp
import com.eignex.util.arrays.binarySearchInt

internal class ReifiedPseudoBooleanInvariant(
    private val source: ReifiedPseudoBoolean,
) : Invariant {
    private val words get() = checkNotNull(source.integerConstants)

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val literals = source.literals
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
        state.assignment.boolValue(source.auxBoolVar) != pbHolds(state.longPayload[factorId], source.op, words.bound)

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val aux = state.assignment.boolValue(source.auxBoolVar)
        return reifDegree(state.longPayload[factorId], aux, state.violationSoftCap, source.op, words.bound)
    }

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val literals = source.literals
        val constants = words
        val op = source.op
        return reifiedBoolDelta(state, factorId, boolVar, source.auxBoolVar, {
            signedWeight(literals, constants.coefficients, it)
        }) { total, aux, cap ->
            reifDegree(total, aux, cap, op, constants.bound)
        }
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val literals = source.literals
        val constants = words
        val op = source.op
        return reifiedBoolApply(state, factorId, boolVar, source.auxBoolVar, {
            signedWeight(literals, constants.coefficients, it)
        }) { total, aux, cap ->
            reifDegree(total, aux, cap, op, constants.bound)
        }
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val auxBoolVar = source.auxBoolVar
        val literals = source.literals
        val constants = words
        val weights = constants.coefficients
        val bound = constants.bound
        val op = source.op
        val aux = state.assignment.boolValue(auxBoolVar)
        val sum = state.longPayload[factorId]
        if (aux == pbHolds(sum, op, bound)) return
        sink.addBoolFlip(auxBoolVar)
        val auxFlip = BoolFlip(auxBoolVar)
        val wantHolds = aux
        val curDist = pbDistance(sum, op, bound)
        for (i in literals.indices) {
            val lit = literals[i]
            val v = Lit.variable(lit)
            if (v == auxBoolVar) continue
            val isTrue = Lit.evaluate(lit, state.assignment.boolValue(v))
            val weight = weights.at(i)
            val change = if (isTrue) -weight else weight
            val newDist = pbDistance(sum + change, op, bound)
            val improvesSame = if (wantHolds) newDist <= curDist else newDist >= curDist
            if (improvesSame) sink.addBoolFlip(v)
            val improvesOpp = if (wantHolds) newDist >= curDist else newDist <= curDist
            if (improvesOpp && !improvesSame) sink.addCompound(listOf(auxFlip, BoolFlip(v)))
        }
    }

    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        val literals = source.literals
        val constants = words
        val weights = constants.coefficients
        val op = source.op
        // After the indicator, the member loop visits the same variable order as the canonical terms.
        var term = 0
        reifiedBoolUpdateBreakMake(
            state, factorId, flippedVar, source.auxBoolVar, { signedWeight(literals, weights, flippedVar) },
            source.boolVars, { variable ->
                var weight = 0L
                while (term < literals.size && Lit.variable(literals[term]) == variable) {
                    weight += signed(literals[term], weights.at(term))
                    term++
                }
                weight
            },
        ) { total, aux, cap ->
            reifDegree(total, aux, cap, op, constants.bound)
        }
    }

    private fun signedWeight(literals: IntArray, weights: LongConstList, variable: Int): Long {
        val positive = Lit.make(variable, positive = true)
        val found = literals.binarySearchInt(positive)
        var index = if (found >= 0) found else found.inv()
        var weight = 0L
        while (index < literals.size && Lit.variable(literals[index]) == variable) {
            weight += signed(literals[index], weights.at(index))
            index++
        }
        return weight
    }

    private fun signed(literal: Int, weight: Long): Long = if (Lit.isPositive(literal)) weight else -weight

    private fun reifDegree(sum: Long, aux: Boolean, softCap: Int, op: PbOp, bound: Long): Int =
        reifiedDegree(aux, pbHolds(sum, op, bound)) { compressViolation(pbDistance(sum, op, bound), softCap) }
}
