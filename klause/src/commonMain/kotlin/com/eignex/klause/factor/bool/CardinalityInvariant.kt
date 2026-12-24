package com.eignex.klause.factor.bool

import com.eignex.klause.factor.bool.internals.buildSignedWeightByVar
import com.eignex.klause.factor.bool.internals.nonReifiedBoolUpdateBreakMakeLoop
import com.eignex.klause.factor.bool.internals.signedFlipDelta
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.UnitConsts
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.solution.Move.BoolFlip
import com.eignex.util.collections.IntLongMap

internal class CardinalityInvariant(
    private val boolVars: IntArray,
    private val literals: IntArray,
    private val min: Int,
    private val max: Int,
) : Invariant {

    private val signedByVar: IntLongMap = buildSignedWeightByVar(UnitConsts(literals.size), literals)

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

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val change = signedFlipDelta(state, signedByVar, boolVar, current = true)
        if (change == 0L) return 0
        val n = state.longPayload[factorId]
        return cardDegree(n + change, state.violationSoftCap) - cardDegree(n, state.violationSoftCap)
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val oldN = state.longPayload[factorId]
        val newN = oldN + signedFlipDelta(state, signedByVar, boolVar, current = false)
        state.longPayload[factorId] = newN
        return cardDegree(newN, state.violationSoftCap) - cardDegree(oldN, state.violationSoftCap)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val n = state.longPayload[factorId]
        if (cardHolds(n)) return
        val wantIncrease = n < min
        var i = 0
        // The literals are sorted, so those of one variable are adjacent.
        while (i < literals.size) {
            val v = Lit.variable(literals[i])
            val value = state.assignment.boolValue(v)
            var netChange = 0
            while (i < literals.size && Lit.variable(literals[i]) == v) {
                netChange += if (Lit.evaluate(literals[i++], value)) -1 else 1
            }
            val helps = if (wantIncrease) netChange > 0 else netChange < 0
            if (helps) sink.addChannelingBoolFlip(state, v)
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
        val change = signedFlipDelta(state, signedByVar, flippedVar, current = false)
        if (change == 0L) return
        val newN = state.longPayload[factorId]
        val oldN = newN - change
        if (oldN - maxAbsSigned >= min && oldN + maxAbsSigned <= max &&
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
