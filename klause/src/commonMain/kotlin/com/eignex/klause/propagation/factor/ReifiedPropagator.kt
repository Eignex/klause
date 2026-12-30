package com.eignex.klause.propagation.factor

import com.eignex.klause.factor.circuit.Circuit
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.OptionalPresence
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.solution.Assumptions
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet

private class GenericLeafEvaluator(
    val bodyBools: IntArray,
    val bodyInts: IntArray,
    val localBody: Factor,
)

internal class ReifiedPropagator(
    private val auxBoolVar: Int,
    private val body: Factor,
    val boolVars: IntArray,
) : InterruptiblePropagator {

    private val bodyBools: IntArray = body.boolVars
    private val bodyInts: IntArray = body.intVars

    private val nValueExceptSorted: LongArray = if (body is NValue && body.exceptSet.isNotEmpty()) {
        body.exceptSet.copyOf().also { it.sort() }
    } else {
        LongArray(0)
    }

    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(bodyInts)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        collectAntecedents(state, includeAux = true)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val holds: Boolean = when (body) {
            is NValue -> evaluateNValue(state, body) ?: return true
            is Cumulative -> evaluateCumulative(state, body, factorId) ?: return true
            is Circuit -> evaluateCircuit(state, body) ?: return true
            else -> evaluateGenericLeaf(state, factorId) ?: return true
        }
        return enforceAux(state, holds)
    }

    private fun enforceAux(state: PropagationState, holds: Boolean): Boolean {
        val assigned = state.boolValues[auxBoolVar]
        if (assigned == null) {
            return state.pinBool(auxBoolVar, holds, collectAntecedents(state, includeAux = false))
        }
        return assigned == holds
    }

    private fun evaluateNValue(state: PropagationState, nv: NValue): Boolean? {
        val fixedValues = LongHashSet()
        var maybePresentUnfixed = 0
        var maybePresentFixed = 0
        for (i in nv.xs.indices) {
            state.checkFiniteWork()
            if (OptionalPresence.isDefinitelyAbsent(nv.presents, i, state)) continue
            val defPresent = OptionalPresence.isDefinitelyPresent(nv.presents, i, state)
            val dom = state.intDomains[nv.xs[i]]
            if (dom.isFixed) {
                val value = dom.min
                val excepted = nValueExceptSorted.isNotEmpty() && nValueExceptSorted.binarySearchLong(value) >= 0
                if (excepted) continue
                if (defPresent) {
                    fixedValues.add(value)
                } else if (value !in fixedValues) {
                    maybePresentFixed++
                }
            } else {
                maybePresentUnfixed++
            }
        }
        val minDistinct = fixedValues.size.toLong()
        val maxDistinct = minDistinct + maybePresentFixed + maybePresentUnfixed
        val nDom = state.intDomains[nv.n]
        val nMin = nDom.min
        val nMax = nDom.max
        return when (nv.mode) {
            NValue.Mode.Eq -> when {
                minDistinct == maxDistinct && nMin == nMax -> minDistinct == nMin
                maxDistinct < nMin || minDistinct > nMax -> false
                else -> null
            }
            NValue.Mode.AtLeast -> when {
                minDistinct >= nMax -> true
                maxDistinct < nMin -> false
                else -> null
            }
            NValue.Mode.AtMost -> when {
                maxDistinct <= nMin -> true
                minDistinct > nMax -> false
                else -> null
            }
        }
    }

    private fun evaluateCumulative(state: PropagationState, cum: Cumulative, factorId: Int): Boolean? {
        if (cum.durationVars.isNotEmpty() || cum.resourceVars.isNotEmpty() || cum.capacityVar >= 0) {
            return evaluateGenericLeaf(state, factorId)
        }
        val starts = cum.starts
        val durations = cum.durations
        val resources = cum.resources
        val capacity = cum.capacity
        val presents = cum.presents
        var allFixed = true
        for (i in starts.indices) {
            state.checkFiniteWork()
            if (durations[i] <= 0L || resources[i] <= 0L) continue
            if (OptionalPresence.isDefinitelyAbsent(presents, i, state)) continue
            val defPresent = OptionalPresence.isDefinitelyPresent(presents, i, state)
            if (defPresent && resources[i] > capacity) return false
            if (!defPresent || !state.intDomains[starts[i]].isFixed) {
                allFixed = false
                continue
            }
            val t = state.intDomains[starts[i]].min
            var remaining = capacity
            for (j in starts.indices) {
                state.checkFiniteWork()
                if (durations[j] <= 0L || resources[j] <= 0L) continue
                if (!OptionalPresence.isDefinitelyPresent(presents, j, state)) continue
                val domJ = state.intDomains[starts[j]]
                if (!domJ.isFixed) continue
                if (taskCoversTime(t, domJ.min, durations[j])) {
                    if (resources[j] > remaining) return false
                    remaining -= resources[j]
                }
            }
        }
        if (allFixed) return true
        return if (cannotOverload(state, cum)) true else null
    }

    private fun cannotOverload(state: PropagationState, cum: Cumulative): Boolean {
        val starts = cum.starts
        val durations = cum.durations
        val resources = cum.resources
        val capacity = cum.capacity
        val presents = cum.presents
        for (i in starts.indices) {
            state.checkFiniteWork()
            if (durations[i] <= 0L || resources[i] <= 0L) continue
            if (OptionalPresence.isDefinitelyAbsent(presents, i, state)) continue
            val domI = state.intDomains[starts[i]]
            var remaining = capacity
            for (j in starts.indices) {
                state.checkFiniteWork()
                if (durations[j] <= 0L || resources[j] <= 0L) continue
                if (OptionalPresence.isDefinitelyAbsent(presents, j, state)) continue
                val domJ = state.intDomains[starts[j]]
                if (intervalsMayOverlap(domI.min, domI.max, durations[i], domJ.min, domJ.max, durations[j])) {
                    if (resources[j] > remaining) return false
                    remaining -= resources[j]
                }
            }
        }
        return true
    }

    // Fixed successors that share a target, or close a cycle leaving out a node the cycle must visit, already
    // falsify the relation. A complete assignment without either is one (sub)circuit.
    private fun evaluateCircuit(state: PropagationState, circuit: Circuit): Boolean? {
        val n = circuit.n
        val next = IntArray(n) { -1 }
        val claimed = BooleanArray(n)
        var allFixed = true
        var required = 0
        for (i in 0 until n) {
            state.checkFiniteWork()
            val domain = state.intDomains[circuit.succ[i]]
            if (domain.max < 0L || domain.min >= n) return false
            if (!circuit.subcircuit || i.toLong() !in domain) required++
            if (!domain.isFixed) {
                allFixed = false
                continue
            }
            val target = domain.min.toInt()
            if (claimed[target]) return false
            claimed[target] = true
            next[i] = target
        }
        val visited = BooleanArray(n)
        for (start in 0 until n) {
            var node = start
            var length = 0
            while (node >= 0 && !visited[node]) {
                state.checkFiniteWork()
                visited[node] = true
                node = next[node]
                length++
            }
            val excluded = circuit.subcircuit && next[start] == start
            if (length > 0 && node == start && !excluded && length < required) return false
        }
        return if (allFixed) true else null
    }

    private fun evaluateGenericLeaf(state: PropagationState, factorId: Int): Boolean? {
        for (b in bodyBools) {
            state.checkFiniteWork()
            if (state.boolValues[b] == null) return null
        }
        for (v in bodyInts) {
            state.checkFiniteWork()
            if (!state.intDomains[v].isFixed) return null
        }
        val eval = (state.refPayload[factorId] as? GenericLeafEvaluator) ?: buildLeafEvaluator().also {
            state.refPayload[factorId] = it
        }
        val domains = Array(eval.bodyInts.size) { i ->
            state.checkFiniteWork()
            val value = state.intDomains[eval.bodyInts[i]].min
            IntDomain(value, value)
        }
        val boolKeys = IntArray(eval.bodyBools.size) { it }
        val boolVals = BooleanArray(eval.bodyBools.size) { i ->
            state.checkFiniteWork()
            state.boolValues[eval.bodyBools[i]] == true
        }
        val localProblem = Problem(eval.bodyBools.size, eval.bodyInts.size, domains, arrayOf(eval.localBody))
        val localState = PropagationState(
            localProblem,
            Assumptions(boolKeys, boolVals, emptyIntArray(), emptyLongArray()),
            nativeSat = false,
        )
        val remaining = state.workLimit - state.work
        if (remaining <= 0L) throw FinitePropagationInterrupted()
        localState.workLimit = remaining
        val conflict = if (!localState.seeded) {
            emptyIntArray()
        } else {
            localState.runToFixpoint(allFactors = true, cancellation = state.finiteWork.cancellation)
        }
        state.work += localState.work
        if (localState.runCancelled) throw FinitePropagationInterrupted()
        return conflict == null
    }

    private fun buildLeafEvaluator(): GenericLeafEvaluator {
        val maxBool = bodyBools.maxOrNull() ?: -1
        val maxInt = bodyInts.maxOrNull() ?: -1
        val boolTable = if (maxBool >= 0) IntArray(maxBool + 1) { -1 } else IntArray(0)
        for (i in bodyBools.indices) boolTable[bodyBools[i]] = i
        val intTable = if (maxInt >= 0) IntArray(maxInt + 1) { -1 } else IntArray(0)
        for (i in bodyInts.indices) intTable[bodyInts[i]] = i
        val localBody = body.remap(VarRemap.takeCoordinates(boolTable, intTable))
        return GenericLeafEvaluator(bodyBools, bodyInts, localBody)
    }

    private fun collectAntecedents(state: PropagationState, includeAux: Boolean): IntArray? {
        val out = IntArrayList()
        collectHoleAndBoundAntecedents(state, bodyInts)?.let { for (lit in it) out.add(lit) }
        val boolTargets = if (includeAux) boolVars else bodyBools
        for (v in boolTargets) {
            val assigned = state.boolValues[v] ?: continue
            out.add(Lit.make(v, !assigned))
        }
        return if (out.isEmpty()) null else out.toIntArray()
    }
}

private fun taskCoversTime(t: Long, start: Long, duration: Long): Boolean =
    t >= start && (t - start).toULong() < duration.toULong()

private fun intervalsMayOverlap(
    minI: Long,
    maxI: Long,
    durI: Long,
    minJ: Long,
    maxJ: Long,
    durJ: Long,
): Boolean {
    val iBeforeJ = maxI <= minJ && (minJ - maxI).toULong() >= durI.toULong()
    val jBeforeI = maxJ <= minI && (minI - maxJ).toULong() >= durJ.toULong()
    return !iBeforeJ && !jBeforeI
}
