package com.eignex.klause.factor.global

import com.eignex.klause.factor.table.internals.allEventWatches
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.RevInt
import com.eignex.klause.propagation.RevIntArray
import com.eignex.klause.propagation.RevLong
import com.eignex.klause.propagation.boundLiteral
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap

internal class SingleValueCountPropagator(factor: GlobalCardinality) : Propagator {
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

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this]

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val counts = (state.refPayload[factorId] as? Counts) ?: Counts(state).also {
            state.refPayload[factorId] = it
        }
        val resumed = counts.parked
        counts.discardRetractedFire()
        val feasible = try {
            counts.synchronize(state, factorId)
            filter(state, counts)
        } catch (interrupted: FinitePropagationInterrupted) {
            // Count scans resume at their cursors. Each integer publication completes its atom wakes atomically.
            counts.park()
            throw interrupted
        }
        counts.clearFire()
        // Other factors can dispatch a new delta while this fire is parked.
        if (resumed && feasible && state.hasIntEventDirtyVars(factorId)) state.propEnq(factorId)
        return feasible
    }

    private fun filter(state: PropagationState, counts: Counts): Boolean {
        val definite = counts.definite.value.toLong()
        val possible = counts.possible.value.toLong()
        val countDomain = count?.let { state.intDomains[it] }
        var lower = countDomain?.min ?: fixedLower
        var upper = countDomain?.max ?: fixedUpper
        if (lower > upper) return false
        if (definite > upper) return fail(state, counts, pinned = true, countBound = upper)
        if (possible < lower) return fail(state, counts, pinned = false, countBound = lower)
        if (count != null) {
            if (definite > lower) {
                check(state.tightenIntMin(count, definite, reason(state, counts, pinned = true)))
                lower = state.intDomains[count].min
                // Tightening can land past the last possible count when the count has holes.
                if (possible < lower) return fail(state, counts, pinned = false, countBound = lower)
            }
            if (possible < upper) {
                check(state.tightenIntMax(count, possible, reason(state, counts, pinned = false)))
                upper = state.intDomains[count].max
            }
        }
        if (definite == possible) return true
        prune(state, counts, pinned = true, countBound = upper, slack = upper - definite)
        prune(state, counts, pinned = false, countBound = lower, slack = possible - lower)
        return true
    }

    private fun prune(state: PropagationState, counts: Counts, pinned: Boolean, countBound: Long, slack: Long) {
        val scan = counts.pruning(pinned, countBound, slack) ?: return
        while (scan.next < inputs.size) {
            val i = scan.next
            if (!scan.charged) {
                state.checkFiniteWork()
                scan.charged = true
            }
            if (weights[i] > scan.slack && counts.status[i] == UNDECIDED) {
                val variable = inputs[i]
                val domain = state.intDomains[variable]
                if (domain.min != domain.max && value in domain) {
                    if (state.currentLevel > 0 && scan.reason == null) {
                        scan.reason = reason(state, counts, pinned, scan.countBound)
                    }
                    if (pinned) {
                        check(state.excludeIntValue(variable, value, scan.reason))
                    } else {
                        check(state.setInt(variable, value, scan.reason))
                    }
                }
            }
            scan.next++
            scan.charged = false
        }
    }

    private fun fail(state: PropagationState, counts: Counts, pinned: Boolean, countBound: Long): Boolean {
        state.propagatorFailures[this] = reason(state, counts, pinned, countBound)
        return false
    }

    // The completed count snapshot keeps later deductions from entering their own premises.
    private fun reason(state: PropagationState, counts: Counts, pinned: Boolean, countBound: Long? = null): IntArray? {
        if (state.currentLevel == 0) return null
        val premises = counts.premises(pinned)
        val base = premises.result ?: run {
            val status = if (pinned) PINNED else EXCLUDED
            while (premises.next < inputs.size) {
                state.checkFiniteWork()
                val i = premises.next++
                if (counts.status[i] != status) continue
                val variable = inputs[i]
                val root = state.rootDomains[variable]
                if (if (pinned) root.min != root.max else value in root) {
                    premises.literals.add(Lit.make(state.atomVarEq(variable, value), !pinned))
                }
            }
            premises.literals.toIntArray().also { premises.result = it }
        }
        if (count != null && countBound != null) {
            val bound = state.boundLiteral(count, !pinned, countBound, state.undo.size, state.currentLevel)
            if (bound != Lit.NONE) return base + bound
        }
        return base
    }

    private class Pruning(val countBound: Long, val slack: Long) {
        var next = 0
        var charged = false
        var reason: IntArray? = null
    }

    private class Premises {
        var next = 0
        val literals = IntArrayList()
        var result: IntArray? = null
    }

    private inner class Counts(state: PropagationState) {
        private val initialized = RevInt(state, 0)
        val definite = RevInt(state, 0)
        val possible = RevInt(state, arity)
        val status = RevIntArray(state, inputs.size, UNDECIDED)
        private val ticket = RevLong(state, 0L)
        private var lastTicket = 0L
        private var paused = false
        private var membershipReady = false
        private var nextInput = 0
        private var dirty = emptyIntArray()
        private var nextDirty = 0
        private var upperPruning: Pruning? = null
        private var lowerPruning: Pruning? = null
        private var pinnedPremises: Premises? = null
        private var excludedPremises: Premises? = null

        val parked: Boolean get() = paused && ticket.value == lastTicket

        fun park() {
            if (parked) return
            // Undo invalidates a suspended fire without retaining its scratch in the undo log.
            ticket.set(++lastTicket)
            paused = true
        }

        fun discardRetractedFire() {
            if (paused && !parked) clearFire()
        }

        fun clearFire() {
            paused = false
            membershipReady = false
            nextInput = 0
            dirty = emptyIntArray()
            nextDirty = 0
            upperPruning = null
            lowerPruning = null
            pinnedPremises = null
            excludedPremises = null
        }

        fun synchronize(state: PropagationState, factorId: Int) {
            if (membershipReady) return
            if (initialized.value == 0) {
                while (nextInput < inputs.size) {
                    state.checkFiniteWork()
                    update(state, nextInput++)
                }
                initialized.set(1)
            }
            do {
                while (nextDirty < dirty.size) {
                    state.checkFiniteWork()
                    val i = indices.getOrDefault(dirty[nextDirty++], -1)
                    if (i >= 0) update(state, i)
                }
                dirty = state.drainIntEventDirtyVars(factorId)
                nextDirty = 0
            } while (dirty.isNotEmpty())
            membershipReady = true
        }

        fun pruning(pinned: Boolean, countBound: Long, slack: Long): Pruning? {
            val existing = if (pinned) upperPruning else lowerPruning
            if (existing != null || slack >= maxWeight) return existing
            val scan = Pruning(countBound, slack)
            if (pinned) upperPruning = scan else lowerPruning = scan
            return scan
        }

        fun premises(pinned: Boolean): Premises = if (pinned) {
            pinnedPremises ?: Premises().also { pinnedPremises = it }
        } else {
            excludedPremises ?: Premises().also { excludedPremises = it }
        }

        private fun update(state: PropagationState, i: Int) {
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
