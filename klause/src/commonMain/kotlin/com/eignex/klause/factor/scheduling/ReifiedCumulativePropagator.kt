package com.eignex.klause.factor.scheduling

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.arithmetic.internals.reifiedAuxTail
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.collections.IntArrayList

internal class ReifiedCumulativePropagator(
    private val auxBoolVar: Int,
    private val starts: IntArray,
    private val durations: LongArray,
    private val resources: LongArray,
    private val capacity: Long,
    private val presents: IntArray,
    val boolVars: IntArray,
    val intVars: IntArray,
) : InterruptiblePropagator {

    override fun interrupted(state: PropagationState, factorId: Int) = Unit

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        val auxVal = state.boolValues[auxBoolVar]
        val auxLit = auxVal?.let { Lit.make(auxBoolVar, !it) } ?: Lit.NONE
        return collectPremises(state, auxLit, excludeAux = false)
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val neverHolds = hasCompulsoryOverload(state)
        val alwaysHolds = !neverHolds && cannotOverload(state)
        return state.reifiedAuxTail(
            auxBoolVar = auxBoolVar,
            alwaysHolds = alwaysHolds,
            neverHolds = neverHolds,
            pinAntecedent = { collectPremises(state, Lit.NONE, excludeAux = true) },
            propagateTrue = { auxAnt -> propagateWhenTrue(state, auxAnt) },
            propagateFalse = { true },
        )
    }

    private fun propagateWhenTrue(state: PropagationState, auxAnt: Int): Boolean {
        if (presents.isEmpty()) return true
        for (i in starts.indices) {
            state.checkFiniteWork()
            if (durations[i] <= 0L || resources[i] <= capacity) continue
            if (OptionalPresence.isDefinitelyAbsent(presents, i, state)) continue
            val lit = presents[i]
            val variable = Lit.variable(lit)
            if (state.boolValues[variable] == null) {
                if (!state.pinBool(variable, !Lit.isPositive(lit), intArrayOf(auxAnt))) return false
            }
        }
        return true
    }

    // Compulsory parts `[lst_j, est_j + d_j)` only step upward at `lst_i`, so checking each active task's `lst_i`
    // detects every compulsory overload without horizon enumeration or `est + d` wraparound. Comparing each demand
    // against remaining capacity avoids saturation masking an overload when capacity is `Long.MAX_VALUE`.
    private fun hasCompulsoryOverload(state: PropagationState): Boolean {
        for (i in starts.indices) {
            state.checkFiniteWork()
            if (durations[i] <= 0L || resources[i] <= 0L) continue
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            if (resources[i] > capacity) return true
            val dI = state.intDomains[starts[i]]
            if (!hasCompulsoryPart(dI.min, dI.max, durations[i])) continue
            val t = dI.max
            var remaining = capacity
            for (j in starts.indices) {
                state.checkFiniteWork()
                if (durations[j] <= 0L || resources[j] <= 0L) continue
                if (!OptionalPresence.isDefinitelyPresent(presents, j, state)) continue
                val dJ = state.intDomains[starts[j]]
                if (compulsoryCovers(t, dJ.min, dJ.max, durations[j])) {
                    if (resources[j] > remaining) return true
                    remaining -= resources[j]
                }
            }
        }
        return false
    }

    // Any overload occurs at some active task's start `s_i`; if even the worst-case overlap set at every
    // non-absent active task fits within `capacity`, the cumulative relation holds for every completion.
    private fun cannotOverload(state: PropagationState): Boolean {
        for (i in starts.indices) {
            state.checkFiniteWork()
            if (durations[i] <= 0L || resources[i] <= 0L) continue
            if (OptionalPresence.isDefinitelyAbsent(presents, i, state)) continue
            val dI = state.intDomains[starts[i]]
            if (resources[i] > capacity) return false
            var remaining = capacity - resources[i]
            for (j in starts.indices) {
                state.checkFiniteWork()
                if (j == i || durations[j] <= 0L || resources[j] <= 0L) continue
                if (OptionalPresence.isDefinitelyAbsent(presents, j, state)) continue
                val dJ = state.intDomains[starts[j]]
                if (canRunAtStart(dI.min, dI.max, dJ.min, dJ.max, durations[j])) {
                    if (resources[j] > remaining) return false
                    remaining -= resources[j]
                }
            }
        }
        return true
    }

    private fun collectPremises(state: PropagationState, extraLit: Int, excludeAux: Boolean): IntArray? {
        val base = OptionalPresence.withPresencePremises(
            presents,
            state,
            collectHoleAndBoundAntecedents(state, intVars),
        )
        val out = IntArrayList((base?.size ?: 0) + 1)
        if (extraLit != Lit.NONE) out.add(extraLit)
        if (base != null) {
            for (lit in base) {
                if (excludeAux && Lit.variable(lit) == auxBoolVar) continue
                if (lit != extraLit) out.add(lit)
            }
        }
        return out.toIntArray()
    }
}

internal fun hasCompulsoryPart(est: Long, lst: Long, duration: Long): Boolean =
    duration > 0L && (lst - est).toULong() < duration.toULong()

internal fun compulsoryCovers(t: Long, est: Long, lst: Long, duration: Long): Boolean =
    duration > 0L && t >= lst && (t - est).toULong() < duration.toULong()

internal fun canRunAtStart(estI: Long, lstI: Long, estJ: Long, lstJ: Long, durationJ: Long): Boolean =
    durationJ > 0L && estJ <= lstI && (estI < lstJ || (estI - lstJ).toULong() < durationJ.toULong())

internal fun taskCoversTime(t: Long, start: Long, duration: Long): Boolean =
    duration > 0L && t >= start && (t - start).toULong() < duration.toULong()
