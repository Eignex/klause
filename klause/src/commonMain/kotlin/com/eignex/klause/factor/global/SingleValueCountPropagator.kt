package com.eignex.klause.factor.global

import com.eignex.klause.factor.table.internals.allEventWatches
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevIntArray
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

internal class SingleValueCountPropagator(factor: GlobalCardinality) : InterruptiblePropagator {
    private val value = factor.cover.single()
    private val count = factor.countVars?.single()
    private val fixedLower = factor.countLow?.single()?.toLong() ?: 0L
    private val fixedUpper = factor.countHigh?.single()?.toLong() ?: factor.xs.size.toLong()
    private val arity = factor.xs.size
    private val indices = MutableIntIntMap(arity)
    private val inputs: IntArray
    private val weights: IntArray
    private val maxWeight: Int

    init {
        val distinct = IntArrayList()
        val occurrences = IntArray(arity)
        for (variable in factor.xs) {
            var i = indices.getOrDefault(variable, -1)
            if (i == -1) {
                i = distinct.size
                indices.put(variable, i)
                distinct.add(variable)
            }
            occurrences[i]++
        }
        inputs = distinct.toIntArray()
        weights = if (inputs.size == arity) occurrences else occurrences.copyOf(inputs.size)
        maxWeight = weights.maxOrNull() ?: 0
    }

    override val initialIntEventWatches = allEventWatches(factor.intVars)
    override val consumesIntEventDelta = true

    override fun interrupted(state: PropagationState, factorId: Int) {
        // The drained delta may have had an unvisited suffix.
        (state.refPayload[factorId] as? Counts)?.initialized?.set(0)
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this]

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val counts = (state.refPayload[factorId] as? Counts) ?: Counts(state).also {
            state.refPayload[factorId] = it
        }
        val dirty = state.drainIntEventDirtyVars(factorId)
        if (counts.initialized.value == 0) {
            for (i in inputs.indices) counts.update(state, i)
            counts.initialized.set(1)
        } else {
            for (variable in dirty) {
                val i = indices.getOrDefault(variable, -1)
                if (i >= 0) counts.update(state, i)
            }
        }

        val definite = counts.definite.value.toLong()
        val possible = counts.possible.value.toLong()
        val countDomain = count?.let { state.intDomains[it] }
        var lower = countDomain?.min ?: fixedLower
        var upper = countDomain?.max ?: fixedUpper
        if (lower > upper) return false
        if (definite > upper) return fail(state, pinned = true, countBound = upper)
        if (possible < lower) return fail(state, pinned = false, countBound = lower)
        if (count != null) {
            if (definite > lower) {
                check(state.tightenIntMin(count, definite, reason(state, pinned = true)))
                lower = state.intDomains[count].min
                // Tightening can land past the last possible count when the count has holes.
                if (possible < lower) return fail(state, pinned = false, countBound = lower)
            }
            if (possible < upper) {
                check(state.tightenIntMax(count, possible, reason(state, pinned = false)))
                upper = state.intDomains[count].max
            }
        }
        if (definite == possible) return true
        prune(state, pinned = true, countBound = upper, slack = upper - definite)
        prune(state, pinned = false, countBound = lower, slack = possible - lower)
        return true
    }

    private fun prune(state: PropagationState, pinned: Boolean, countBound: Long, slack: Long) {
        if (slack >= maxWeight) return
        var antecedents: IntArray? = null
        for (i in inputs.indices) {
            state.checkFiniteWork()
            if (weights[i] <= slack) continue
            val variable = inputs[i]
            val domain = state.intDomains[variable]
            if (domain.min == domain.max || value !in domain) continue
            if (state.currentLevel > 0 && antecedents == null) antecedents = reason(state, pinned, countBound)
            if (pinned) {
                check(state.excludeIntValue(variable, value, antecedents))
            } else {
                check(state.setInt(variable, value, antecedents))
            }
        }
    }

    private fun fail(state: PropagationState, pinned: Boolean, countBound: Long): Boolean {
        state.propagatorFailures[this] = reason(state, pinned, countBound)
        return false
    }

    // Pinned inputs certify a minimum, while exclusions certify a maximum. Reuse one reason for
    // all deductions on that side of the same count bound.
    private fun reason(state: PropagationState, pinned: Boolean, countBound: Long? = null): IntArray? {
        if (state.currentLevel == 0) return null
        val out = IntArrayList()
        for (variable in inputs) {
            state.checkFiniteWork()
            val domain = state.intDomains[variable]
            val root = state.rootDomains[variable]
            if (pinned) {
                if (domain.min == value && domain.max == value && root.min != root.max) {
                    out.add(Lit.make(state.atomVarEq(variable, value), false))
                }
            } else if (value !in domain && value in root) {
                out.add(Lit.make(state.atomVarEq(variable, value), true))
            }
        }
        if (count != null && countBound != null) {
            val bound = state.boundLiteral(count, !pinned, countBound, state.undo.size, state.currentLevel)
            if (bound != Lit.NONE) out.add(bound)
        }
        return out.toIntArray()
    }

    private inner class Counts(state: PropagationState) {
        val initialized = RevInt(state, 0)
        val definite = RevInt(state, 0)
        val possible = RevInt(state, arity)
        private val status = RevIntArray(state, inputs.size, UNDECIDED)

        fun update(state: PropagationState, i: Int) {
            state.checkFiniteWork()
            val domain = state.intDomains[inputs[i]]
            val old = status[i]
            val next = when {
                domain.min == value && domain.max == value -> PINNED
                value !in domain -> EXCLUDED
                else -> UNDECIDED
            }
            if (old == next) return
            val weight = weights[i]
            if (old == PINNED) definite.set(definite.value - weight)
            if (next == PINNED) definite.set(definite.value + weight)
            if (old == EXCLUDED) possible.set(possible.value + weight)
            if (next == EXCLUDED) possible.set(possible.value - weight)
            status[i] = next
        }
    }

    private companion object {
        const val UNDECIDED = 0
        const val PINNED = 1
        const val EXCLUDED = 2
    }
}
