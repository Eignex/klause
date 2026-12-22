package com.eignex.klause.factor

import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.ir.Factor
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.forEachCandidate
import com.eignex.util.collections.IntHashSet

internal class ReifiedInvariant(
    private val auxBoolVar: Int,
    private val body: Factor,
    private val bodyInvariant: Invariant,
) : Invariant {

    private val bodyBools: IntArray = body.boolVars
    private val bodyInts: IntArray = body.intVars
    private val bodyBoolSet: IntHashSet = IntHashSet(bodyBools.size).also { set ->
        for (v in bodyBools) set.add(v)
    }

    internal fun bodyHoldsNow(state: LocalSearchState, factorId: Int): Boolean =
        !bodyInvariant.isViolated(state, factorId)

    internal fun bodyResidualNow(state: LocalSearchState, factorId: Int, softCap: Int): Int {
        val deg = bodyInvariant.violationDegree(state, factorId)
        return minOf(deg, softCap)
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        bodyInvariant.initialize(state, factorId)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val holds = !bodyInvariant.isViolated(state, factorId)
        return state.assignment.boolValue(auxBoolVar) != holds
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val bodyDeg = bodyInvariant.violationDegree(state, factorId)
        return reifiedDegree(state.assignment.boolValue(auxBoolVar), bodyDeg == 0) { bodyDeg }
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val aux = state.assignment.boolValue(auxBoolVar)
        val bodyBefore = bodyInvariant.violationDegree(state, factorId)
        val bodyDelta = withBodyDegree(state, factorId, bodyBefore) {
            bodyInvariant.deltaIfIntSet(state, factorId, intVar, newValue)
        }
        val bodyAfter = (bodyBefore + bodyDelta).coerceAtLeast(0)
        return reifiedDegree(aux, bodyAfter == 0) { bodyAfter } -
            reifiedDegree(aux, bodyBefore == 0) { bodyBefore }
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val aux = state.assignment.boolValue(auxBoolVar)
        val bodyBefore = bodyInvariant.violationDegree(state, factorId)
        val bodyDelta = withBodyDegree(state, factorId, bodyBefore) {
            bodyInvariant.applyIntSet(state, factorId, intVar, oldValue)
        }
        val bodyAfter = (bodyBefore + bodyDelta).coerceAtLeast(0)
        return reifiedDegree(aux, bodyAfter == 0) { bodyAfter } -
            reifiedDegree(aux, bodyBefore == 0) { bodyBefore }
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val oldAux = state.assignment.boolValue(auxBoolVar)
        val newAux = if (boolVar == auxBoolVar) !oldAux else oldAux
        val bodyBefore = bodyInvariant.violationDegree(state, factorId)
        val bodyDelta = if (boolVar in bodyBoolSet) {
            withBodyDegree(state, factorId, bodyBefore) {
                bodyInvariant.deltaIfBoolFlipped(state, factorId, boolVar)
            }
        } else {
            0
        }
        val bodyAfter = (bodyBefore + bodyDelta).coerceAtLeast(0)
        return reifiedDegree(newAux, bodyAfter == 0) { bodyAfter } -
            reifiedDegree(oldAux, bodyBefore == 0) { bodyBefore }
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val nowAux = state.assignment.boolValue(auxBoolVar)
        val oldAux = if (boolVar == auxBoolVar) !nowAux else nowAux
        val bodyBefore = bodyInvariant.violationDegree(state, factorId)
        val bodyDelta = if (boolVar in bodyBoolSet) {
            withBodyDegree(state, factorId, bodyBefore) {
                bodyInvariant.applyBoolFlip(state, factorId, boolVar)
            }
        } else {
            0
        }
        val bodyAfter = (bodyBefore + bodyDelta).coerceAtLeast(0)
        return reifiedDegree(nowAux, bodyAfter == 0) { bodyAfter } -
            reifiedDegree(oldAux, bodyBefore == 0) { bodyBefore }
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        sink.addBoolFlip(auxBoolVar)
        if (state.assignment.boolValue(auxBoolVar)) {
            val bodyDeg = bodyInvariant.violationDegree(state, factorId)
            withBodyDegree(state, factorId, bodyDeg) {
                bodyInvariant.proposeRepairMoves(state, factorId, sink)
            }
        } else {
            for (v in bodyBools) {
                state.checkScoringWork()
                if (v != auxBoolVar) sink.addBoolFlip(v)
            }
            for (v in bodyInts) {
                state.checkScoringWork()
                val cur = state.assignment.intValue(v)
                var pick: Long? = null
                state.rootDomains[v].forEachCandidate(state.rng) { candidate ->
                    if (pick == null && candidate != cur) pick = candidate
                }
                pick?.let { sink.addChannelingIntSet(state, v, it) }
            }
        }
    }

    private inline fun <T> withBodyDegree(
        state: LocalSearchState,
        factorId: Int,
        bodyBefore: Int,
        block: () -> T,
    ): T {
        val saved = state.factorDegree[factorId]
        state.factorDegree[factorId] = bodyBefore
        return try {
            block()
        } finally {
            state.factorDegree[factorId] = saved
        }
    }
}
