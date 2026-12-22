package com.eignex.klause.factor.global

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.arithmetic.internals.reifiedAuxTail
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.values
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.arrays.argsortBy
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet

private const val UNION_COUNT_WALK_CAP: Long = 256L

internal class ReifiedNValuePropagator(
    private val auxBoolVar: Int,
    private val n: Int,
    private val xs: IntArray,
    private val mode: NValue.Mode,
    private val presents: IntArray,
    private val exceptSorted: LongArray,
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
        val minDistinct = computeMinDistinct(state)
        val maxDistinct = computeMaxDistinct(state)
        val nDom = state.intDomains[n]
        val nLo = nDom.min
        val nHi = nDom.max
        val minD = minDistinct.toLong()
        val maxD = maxDistinct.toLong()

        val alwaysHolds = when (mode) {
            NValue.Mode.Eq -> minD == maxD && nLo == nHi && nLo == minD
            NValue.Mode.AtLeast -> nHi <= minD
            NValue.Mode.AtMost -> nLo >= maxD
        }
        val neverHolds = when (mode) {
            NValue.Mode.Eq -> maxD < nLo || minD > nHi
            NValue.Mode.AtLeast -> nLo > maxD
            NValue.Mode.AtMost -> nHi < minD
        }

        return state.reifiedAuxTail(
            auxBoolVar = auxBoolVar,
            alwaysHolds = alwaysHolds,
            neverHolds = neverHolds,
            pinAntecedent = { collectPremises(state, Lit.NONE, excludeAux = true) },
            propagateTrue = { auxAnt -> propagateWhenTrue(state, auxAnt, minD, maxD) },
            propagateFalse = { auxAnt -> propagateWhenFalse(state, auxAnt, minD, maxD) },
        )
    }

    private fun propagateWhenTrue(state: PropagationState, auxAnt: Int, minD: Long, maxD: Long): Boolean {
        val ant = collectPremises(state, auxAnt, excludeAux = false)
        return when (mode) {
            NValue.Mode.Eq -> state.tightenIntMin(n, minD, ant) && state.tightenIntMax(n, maxD, ant)
            NValue.Mode.AtLeast -> state.tightenIntMax(n, maxD, ant)
            NValue.Mode.AtMost -> state.tightenIntMin(n, minD, ant)
        }
    }

    private fun propagateWhenFalse(state: PropagationState, auxAnt: Int, minD: Long, maxD: Long): Boolean {
        if (minD != maxD) return true
        val ant = collectPremises(state, auxAnt, excludeAux = false)
        return when (mode) {
            NValue.Mode.Eq -> state.excludeIntValue(n, minD, ant)
            NValue.Mode.AtLeast -> minD < Long.MAX_VALUE && state.tightenIntMin(n, minD + 1L, ant)
            NValue.Mode.AtMost -> minD > Long.MIN_VALUE && state.tightenIntMax(n, minD - 1L, ant)
        }
    }

    // Disjoint interval packing over definitely-present non-excepted columns: exact at leaves, O(k log k) wide.
    private fun computeMinDistinct(state: PropagationState): Int {
        val candidates = IntArrayList(xs.size)
        for (i in xs.indices) {
            state.checkFiniteWork()
            if (!OptionalPresence.isDefinitelyPresent(presents, i, state)) continue
            val d = state.intDomains[xs[i]]
            if (exceptSorted.isEmpty() || !overlapsExcept(d.min, d.max)) {
                candidates.add(xs[i])
            }
        }
        val count = candidates.size
        if (count <= 1) return count
        val order = argsortBy(count) { a, b ->
            val da = state.intDomains[candidates[a]]
            val db = state.intDomains[candidates[b]]
            val byMax = da.max.compareTo(db.max)
            if (byMax != 0) byMax else da.min.compareTo(db.min)
        }
        var disjoint = 0
        var lastMax = Long.MIN_VALUE
        for (idx in order) {
            state.checkFiniteWork()
            val d = state.intDomains[candidates[idx]]
            if (disjoint == 0 || d.min > lastMax) {
                disjoint++
                lastMax = d.max
            }
        }
        return disjoint
    }

    private fun computeMaxDistinct(state: PropagationState): Int {
        val fixedValues = LongHashSet()
        var unfixed = 0
        var smallDomains = true
        var nonAbsentCount = 0
        for (i in xs.indices) {
            state.checkFiniteWork()
            if (OptionalPresence.isDefinitelyAbsent(presents, i, state)) continue
            nonAbsentCount++
            val d = state.intDomains[xs[i]]
            if (d.min == d.max) {
                if (exceptSorted.binarySearchLong(d.min) < 0) fixedValues.add(d.min)
            } else {
                unfixed++
                if (smallDomains && d.spanOrNull(UNION_COUNT_WALK_CAP) == null) smallDomains = false
            }
        }
        val upper = fixedValues.size + unfixed
        if (unfixed == 0 || !smallDomains) return upper
        val union = LongHashSet()
        for (i in xs.indices) {
            state.checkFiniteWork()
            if (OptionalPresence.isDefinitelyAbsent(presents, i, state)) continue
            state.intDomains[xs[i]].values.forEach { v ->
                state.checkFiniteWork()
                if (exceptSorted.binarySearchLong(v) < 0) union.add(v)
            }
        }
        return minOf(upper, minOf(union.size, nonAbsentCount))
    }

    private fun overlapsExcept(lo: Long, hi: Long): Boolean {
        val idx = exceptSorted.binarySearchLong(lo)
        if (idx >= 0) return true
        val insert = -idx - 1
        return insert < exceptSorted.size && exceptSorted[insert] <= hi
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
