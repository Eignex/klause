package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.OptionalPresence
import com.eignex.klause.localsearch.forEachCandidate
import com.eignex.util.numbers.saturatedAdd

internal class ReifiedCumulativeInvariant(
    private val auxBoolVar: Int,
    private val starts: IntArray,
    private val durations: LongArray,
    private val resources: LongArray,
    private val capacity: Long,
    private val presents: IntArray,
) : Invariant {

    override fun initialize(state: LocalSearchState, factorId: Int) {
        state.longPayload[factorId] = computePeakOverage(state)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val holds = state.longPayload[factorId] == 0L
        return state.assignment.boolValue(auxBoolVar) != holds
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        degree(state.assignment.boolValue(auxBoolVar), state.longPayload[factorId], state.violationSoftCap)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val aux = state.assignment.boolValue(auxBoolVar)
        val before = degree(aux, state.longPayload[factorId], state.violationSoftCap)
        val after = computePeakOverage(state, overrideVar = intVar, overrideValue = newValue, interruptible = true)
        return degree(aux, after, state.violationSoftCap) - before
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val aux = state.assignment.boolValue(auxBoolVar)
        val before = degree(aux, state.longPayload[factorId], state.violationSoftCap)
        val after = computePeakOverage(state)
        state.longPayload[factorId] = after
        return degree(aux, after, state.violationSoftCap) - before
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val oldAux = state.assignment.boolValue(auxBoolVar)
        val newAux = if (boolVar == auxBoolVar) !oldAux else oldAux
        val before = degree(oldAux, state.longPayload[factorId], state.violationSoftCap)
        val affectsPresence = presents.any { Lit.variable(it) == boolVar }
        val after = if (affectsPresence) {
            computePeakOverage(state, flippedBool = boolVar, interruptible = true)
        } else {
            state.longPayload[factorId]
        }
        return degree(newAux, after, state.violationSoftCap) - before
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val nowAux = state.assignment.boolValue(auxBoolVar)
        val oldAux = if (boolVar == auxBoolVar) !nowAux else nowAux
        val before = degree(oldAux, state.longPayload[factorId], state.violationSoftCap)
        val after = computePeakOverage(state)
        state.longPayload[factorId] = after
        return degree(nowAux, after, state.violationSoftCap) - before
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        sink.addBoolFlip(auxBoolVar)
        for (i in starts.indices) {
            state.checkScoringWork()
            if (durations[i] <= 0L || resources[i] <= 0L) continue
            if (!OptionalPresence.isPresentInAssignment(presents, i, state)) continue
            val variable = starts[i]
            val current = state.assignment.intValue(variable)
            var pick: Long? = null
            state.rootDomains[variable].forEachCandidate(state.rng) { candidate ->
                if (pick == null && candidate != current) pick = candidate
            }
            pick?.let { sink.addChannelingIntSet(state, variable, it) }
        }
    }

    private fun degree(aux: Boolean, overage: Long, softCap: Int): Int =
        reifiedDegree(aux, overage == 0L) { compressViolation(overage, softCap) }

    private fun computePeakOverage(
        state: LocalSearchState,
        overrideVar: Int = -1,
        overrideValue: Long = 0L,
        flippedBool: Int = -1,
        interruptible: Boolean = false,
    ): Long {
        fun isPresent(index: Int): Boolean {
            if (presents.isEmpty()) return true
            val lit = presents[index]
            val v = Lit.variable(lit)
            val value = state.assignment.boolValue(v).let { if (v == flippedBool) !it else it }
            return Lit.evaluate(lit, value)
        }
        fun startOf(index: Int): Long {
            val v = starts[index]
            return if (v == overrideVar) overrideValue else state.assignment.intValue(v)
        }
        var peakOverage = 0L
        for (i in starts.indices) {
            if (interruptible) state.checkScoringWork()
            if (durations[i] <= 0L || resources[i] <= 0L || !isPresent(i)) continue
            val t = startOf(i)
            var remaining = capacity
            var over = 0L
            for (j in starts.indices) {
                if (interruptible) state.checkScoringWork()
                if (durations[j] <= 0L || resources[j] <= 0L || !isPresent(j)) continue
                if (taskCoversTime(t, startOf(j), durations[j])) {
                    val demand = resources[j]
                    if (demand <= remaining) {
                        remaining -= demand
                    } else {
                        over = saturatedAdd(over, demand - remaining)
                        remaining = 0L
                    }
                }
            }
            if (over > peakOverage) peakOverage = over
        }
        return peakOverage
    }
}
