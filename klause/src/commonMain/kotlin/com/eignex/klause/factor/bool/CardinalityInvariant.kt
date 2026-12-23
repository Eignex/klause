package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.buildSignedWeightByVar
import com.eignex.klause.factor.bool.internals.nonReifiedBoolUpdateBreakMakeLoop
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move.BoolFlip
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.IntLongMap

internal class CardinalityInvariant(
    private val boolVars: IntArray,
    private val literals: IntArray,
    private val min: Int,
    private val max: Int,
) : Invariant {

    private val signedByVar: IntLongMap = buildSignedWeightByVar(UnitConsts(literals.size), literals)

    private fun signedForVar(v: Int): Long = signedByVar[v]

    override fun initialize(state: LocalSearchState, factorId: Int) {
        var count = 0L
        for (lit in literals) {
            if (Lit.evaluate(lit, state.assignment.boolValue(Lit.variable(lit)))) count++
        }
        state.longPayload[factorId] = count
    }

    // Bounds the count change of a single flip, for the early-out in `updateBoolBreakMakeForFlip`.
    private val maxAbsSigned: Long = run {
        var m = 0L
        for (v in boolVars) {
            val s = signedByVar[v]
            val a = if (s < 0) -s else s
            if (a > m) m = a
        }
        m
    }

    private fun cardHolds(n: Long): Boolean = n >= min && n <= max

    private fun cardDegree(n: Long, softCap: Int): Int {
        val dist = (if (n < min) min - n else 0L) + (if (n > max) n - max else 0L)
        if (dist == 0L) return 0
        return compressViolation(dist, softCap)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = !cardHolds(state.longPayload[factorId])

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        cardDegree(state.longPayload[factorId], state.violationSoftCap)

    // Compressed violation-degree delta if `u` (currently `uVal`) were flipped at true-count `n`.
    private fun signedDelta(n: Long, u: Int, uVal: Boolean, softCap: Int): Int {
        val signedU = signedForVar(u)
        if (signedU == 0L) return 0
        val changeU = if (uVal) -signedU else signedU
        return cardDegree(n + changeU, softCap) - cardDegree(n, softCap)
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        signedDelta(state.longPayload[factorId], boolVar, state.assignment.boolValue(boolVar), state.violationSoftCap)

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val signed = signedForVar(boolVar)
        val nowTrue = state.assignment.boolValue(boolVar)
        val change = if (nowTrue) signed else -signed
        val oldN = state.longPayload[factorId]
        val newN = oldN + change
        state.longPayload[factorId] = newN
        return cardDegree(newN, state.violationSoftCap) - cardDegree(oldN, state.violationSoftCap)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val n = state.longPayload[factorId]
        if (cardHolds(n)) return
        val wantIncrease = n < min
        if (boolVars.size == literals.size) {
            for (lit in literals) {
                val v = Lit.variable(lit)
                val isTrue = Lit.evaluate(lit, state.assignment.boolValue(v))
                val helpsIncrease = !isTrue
                if (wantIncrease == helpsIncrease) sink.addChannelingBoolFlip(state, v)
            }
            return
        }
        for (v in boolVars) {
            var netChange = 0
            for (lit in literals) {
                if (Lit.variable(lit) != v) continue
                netChange += if (Lit.evaluate(lit, state.assignment.boolValue(v))) -1 else +1
            }
            if (wantIncrease && netChange > 0) {
                sink.addChannelingBoolFlip(state, v)
            } else if (!wantIncrease && netChange < 0) {
                sink.addChannelingBoolFlip(state, v)
            }
        }
    }

    // Swaps one true literal with one false literal, preserving the count during objective descent.
    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (boolVars.size < 2 || literals.size < 2) return
        if (boolVars.size != literals.size) return
        val trueLits = IntArray(literals.size)
        val falseLits = IntArray(literals.size)
        var nT = 0
        var nF = 0
        for (lit in literals) {
            val v = Lit.variable(lit)
            if (Lit.evaluate(lit, state.assignment.boolValue(v))) {
                trueLits[nT++] = v
            } else {
                falseLits[nF++] = v
            }
        }
        if (nT == 0 || nF == 0) return
        val total = nT * nF
        if (total <= BOOL_PAIR_PROPOSAL_CAP) {
            for (i in 0 until nT) {
                for (j in 0 until nF) {
                    sink.addCompound(
                        listOf(
                            BoolFlip(trueLits[i]),
                            BoolFlip(falseLits[j]),
                        ),
                    )
                }
            }
        } else {
            val rng = state.rng
            repeat(BOOL_PAIR_PROPOSAL_CAP) {
                val a = trueLits[rng.nextInt(nT)]
                val b = falseLits[rng.nextInt(nF)]
                sink.addCompound(
                    listOf(
                        BoolFlip(a),
                        BoolFlip(b),
                    ),
                )
            }
        }
    }

    override val maintainsBreakMakeIncrementally: Boolean get() = true

    // Early-out when both pre- and post-flip counts sit at least `maxAbsSigned` inside `[min, max]`, where no
    // single flip can change violation.
    override fun updateBoolBreakMakeForFlip(state: LocalSearchState, factorId: Int, flippedVar: Int) {
        val signedFlipped = signedForVar(flippedVar)
        if (signedFlipped == 0L) return
        val newN = state.longPayload[factorId]
        val flippedPost = state.assignment.boolValue(flippedVar)
        val changeV = if (flippedPost) signedFlipped else -signedFlipped
        val oldN = newN - changeV
        val oldViolated = oldN < min || oldN > max
        val newViolated = newN < min || newN > max
        if (!oldViolated && !newViolated &&
            oldN - maxAbsSigned >= min && oldN + maxAbsSigned <= max &&
            newN - maxAbsSigned >= min && newN + maxAbsSigned <= max
        ) {
            return
        }
        nonReifiedBoolUpdateBreakMakeLoop(
            state,
            flippedVar,
            { signedByVar[it] },
            boolVars,
            oldN,
            newN,
        ) { sum, cap -> cardDegree(sum, cap) }
    }
}
