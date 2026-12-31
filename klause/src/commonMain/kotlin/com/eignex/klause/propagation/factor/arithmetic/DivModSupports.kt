package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.DIV_MOD_MAX_PAIRS
import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.propagation.lazyReason
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

private val SEARCH_ROLE_ORDER = intArrayOf(3, 2, 0, 1)

// One filter of the columns against the operand pairs their live domains allow. When a work grant interrupts it, the
// propagator parks it as the factor's payload and resumes it while the domains it read are unchanged.
internal class DivModSupports(
    private val relation: DivMod,
    state: PropagationState,
    private val factorId: Int,
    private var reason: IntArray?,
) : Trailed {
    private val divisor = relation.divisor
    private val sourceDividend = state.intDomains[relation.dividend]
    private val sourceDivisor = divisor?.let { state.intDomains[it] }
    private val constant = relation.constantDivisor
    private val constantWord = constant?.takeIf { it.fitsLong() }?.toLongExact()
    private val roles = relation.intVars
    private val variables = roles.distinct().toIntArray()
    private val columns = IntArray(roles.size) { variables.indexOf(roles[it]) }
    private val supports = state.divModSupportScratch?.takeIf { it.size >= variables.size }
        ?.also { sets -> sets.forEach { it.clear() } } ?: Array(variables.size) { LongHashSet() }
    private val minima = LongArray(variables.size) { Long.MAX_VALUE }
    private val maxima = LongArray(variables.size) { Long.MIN_VALUE }
    private val roleScratch = LongArray(roles.size)

    // Searching each value's own support costs about the sum of the domains instead of their product. It takes operands
    // and outputs whose products stay within a word, outputs narrow enough to walk, and more pairs than values.
    private val searchable = sourceDivisor != null && sourceDivisor.min >= 1L &&
        roles.all { role ->
            val domain = state.intDomains[role]
            domain.min >= 0L && domain.max <= Int.MAX_VALUE && domain.valueCount <= DIV_MOD_MAX_PAIRS
        } &&
        sourceDividend.valueCount * sourceDivisor.valueCount > roles.sumOf { state.intDomains[it].valueCount }
    private var searchRole = 0
    private val valueCursor = DomainCursor()
    private val divisorCursor = DomainCursor()
    private val partnerCursor = DomainCursor()

    private var scanned = false
    private var nextDividend = sourceDividend.min
    private var nextDivisor = sourceDivisor?.min ?: 0L
    private var reasonReady = reason != null
    private var pruneColumn = 0
    private var pruneBoundsDone = false

    private var parked = false
    private var parkedUndoSize = 0
    private var parkedPropagations = 0L
    private var parkedLevel = 0
    private val parkedDomains = arrayOfNulls<IntDomain>(variables.size)

    init {
        // The filter owns the sets until it finishes, even across a nested propagation.
        state.divModSupportScratch = null
    }

    override fun restore() {
        parked = false
    }

    fun canResume(state: PropagationState): Boolean =
        parked &&
            state.undo.size == parkedUndoSize &&
            state.propagations == parkedPropagations &&
            state.currentLevel == parkedLevel &&
            variables.indices.all { state.intDomains[variables[it]] === parkedDomains[it] }

    fun filter(state: PropagationState, limit: Int): Boolean = try {
        if (!scanned) {
            if (searchable) searchValues(state) else scanPairs(state)
            scanned = true
        }
        pruneDomains(state, limit).also { state.divModSupportScratch = supports }
    } catch (stop: FinitePropagationInterrupted) {
        park(state)
        throw stop
    }

    private fun park(state: PropagationState) {
        if (!parked && state.undoLogging) state.logReversible(this)
        parked = true
        parkedUndoSize = state.undo.size
        parkedPropagations = state.propagations
        parkedLevel = state.currentLevel
        for (column in variables.indices) parkedDomains[column] = state.intDomains[variables[column]]
    }

    private fun scanPairs(state: PropagationState) {
        while (true) {
            if (sourceDivisor == null) {
                state.checkFiniteWork()
                addTuple(state, nextDividend, null)
            } else {
                scanDivisors(state, sourceDivisor)
            }
            if (nextDividend == sourceDividend.max) break
            nextDividend = sourceDividend.higher(nextDividend)
        }
    }

    private fun scanDivisors(state: PropagationState, divisors: IntDomain) {
        while (true) {
            state.checkFiniteWork()
            addTuple(state, nextDividend, nextDivisor)
            if (nextDivisor == divisors.max) break
            nextDivisor = divisors.higher(nextDivisor)
        }
        nextDivisor = divisors.min
    }

    private fun searchValues(state: PropagationState) {
        while (searchRole < SEARCH_ROLE_ORDER.size) {
            val role = SEARCH_ROLE_ORDER[searchRole]
            val found = supports[columns[role]]
            val domain = state.intDomains[roles[role]]
            if (found.size.toLong() < domain.valueCount) {
                valueCursor.findIn(domain, domain.min, domain.max) { value ->
                    if (value !in found) searchSupport(state, role, value, found)
                    false
                }
            }
            searchRole++
        }
    }

    // Tries only the pairs whose quotient and remainder ranges leave room for `value`, until one supports it.
    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun searchSupport(state: PropagationState, role: Int, value: Long, found: LongHashSet) {
        val a = sourceDividend
        val b = checkNotNull(sourceDivisor)
        val q = state.intDomains[relation.quotient]
        val r = state.intDomains[relation.remainder]
        fun supportedBy(dividend: Long, divisor: Long, charge: Boolean = true): Boolean {
            if (charge) state.checkFiniteWork()
            addTuple(state, dividend, divisor)
            return value in found
        }
        when (role) {
            0 -> {
                val highest = if (q.min == 0L) b.max else value / q.min
                divisorCursor.findIn(b, value / (q.max + 1L) + 1L, highest) { supportedBy(value, it) }
            }
            1 -> if (r.isFixed) {
                val r0 = r.min
                if (r0 >= value) return
                val qLo = if (a.min <= r0) q.min else maxOf(q.min, (a.min - r0 + value - 1L) / value)
                partnerCursor.findIn(q, qLo, minOf(q.max, (a.max - r0).floorDiv(value))) {
                    supportedBy(value * it + r0, value)
                }
            } else {
                partnerCursor.findIn(a, value * q.min + r.min, value * q.max + minOf(r.max, value - 1L)) {
                    supportedBy(it, value)
                }
            }
            2 -> {
                val highest = if (value == 0L) b.max else a.max / value
                divisorCursor.findIn(b, a.min / (value + 1L) + 1L, highest) { divisor ->
                    var outer = !partnerCursor.active
                    if (outer) state.checkFiniteWork()
                    val base = divisor * value
                    partnerCursor.findIn(r, a.min - base, minOf(a.max - base, divisor - 1L)) {
                        supportedBy(base + it, divisor, !outer).also { outer = false }
                    }
                }
            }
            else -> {
                if (!divisorCursor.active && 0L in q && value in a) {
                    b.ceilingOrNull(value + 1L)?.let { if (supportedBy(value, it)) return }
                }
                val qMinPos = maxOf(1L, q.min)
                if (qMinPos > q.max) return
                val bHi = minOf(b.max, (a.max - value).floorDiv(qMinPos))
                divisorCursor.findIn(b, value + 1L, bHi) { divisor ->
                    var outer = !partnerCursor.active
                    if (outer) state.checkFiniteWork()
                    val lowest = maxOf(qMinPos, -(value - a.min).floorDiv(divisor))
                    partnerCursor.findIn(q, lowest, (a.max - value).floorDiv(divisor)) {
                        supportedBy(divisor * it + value, divisor, !outer).also { outer = false }
                    }
                }
            }
        }
    }

    private fun append(state: PropagationState, av: Long, bv: Long?, quotient: Long, remainder: Long) {
        roleScratch[0] = av
        if (bv != null) roleScratch[1] = bv
        roleScratch[roles.size - 2] = quotient
        roleScratch[roles.size - 1] = remainder
        if (variables.size != roles.size) {
            for (role in roles.indices) {
                for (previous in 0 until role) {
                    if (roles[previous] == roles[role] && roleScratch[previous] != roleScratch[role]) return
                }
            }
        }
        for (role in roles.indices) {
            if (roleScratch[role] !in state.intDomains[roles[role]]) return
        }
        for (role in roles.indices) {
            val value = roleScratch[role]
            val column = columns[role]
            if (supports[column].add(value)) {
                if (value < minima[column]) minima[column] = value
                if (value > maxima[column]) maxima[column] = value
            }
        }
    }

    private fun addTuple(state: PropagationState, av: Long, bv: Long?) {
        val wordDivisor = bv ?: constantWord
        if (wordDivisor != null) {
            relation.withWordOutputs(av, wordDivisor) { q, r ->
                append(state, av, if (divisor != null) wordDivisor else null, q, r)
            }
        } else {
            val exact = relation.outputs(bigIntOf(av), checkNotNull(constant)) ?: return
            if (!exact.first.fitsLong() || !exact.second.fitsLong()) return
            append(state, av, null, exact.first.toLongExact(), exact.second.toLongExact())
        }
    }

    private fun pruneDomains(state: PropagationState, limit: Int): Boolean {
        while (pruneColumn < variables.size) {
            if (!pruneColumnValues(state, pruneColumn, limit)) return false
            pruneColumn++
            pruneBoundsDone = false
        }
        return true
    }

    private fun pruneColumnValues(state: PropagationState, column: Int, limit: Int): Boolean {
        val values = supports[column]
        if (values.isEmpty()) return false
        val variable = variables[column]
        if (!pruneBoundsDone) {
            // Supports are a subset of the live domain, so equal counts prove there is no edit.
            if (state.intDomains[variable].valueCount == values.size.toLong()) return true
            if (!reasonReady) {
                reason = when {
                    state.currentLevel == 0 || !state.trackExplanations -> null
                    state.undoLogging && factorId in 0 until state.totalFactorCount ->
                        state.lazyReason(emptyIntArray(), factorId)
                    else -> collectHoleAndBoundAntecedents(state, roles)
                }
                reasonReady = true
            }
            if (!state.tightenIntMin(variable, minima[column], reason) ||
                !state.tightenIntMax(variable, maxima[column], reason)
            ) {
                return false
            }
            pruneBoundsDone = true
        }
        val afterBounds = state.intDomains[variable]
        if (afterBounds.valueCount == values.size.toLong()) return true
        val span = afterBounds.spanOrNull(limit.toLong()) ?: return true
        if (span.size == values.size) return true
        val survivors = values.toLongArray()
        if (survivors.size > 1) survivors.sort()
        return state.restrictIntToSurvivors(variable, survivors, reason)
    }
}

// A walk over part of a domain that keeps its place when a work grant interrupts a visit.
private class DomainCursor {
    var active = false
        private set
    private var next = 0L

    inline fun findIn(domain: IntDomain, low: Long, high: Long, visit: (Long) -> Boolean): Boolean {
        if (!active) next = domain.ceilingOrNull(low) ?: return false
        while (next <= high) {
            active = true
            if (visit(next)) {
                active = false
                return true
            }
            if (next == domain.max) break
            next = domain.higher(next)
        }
        active = false
        return false
    }
}
