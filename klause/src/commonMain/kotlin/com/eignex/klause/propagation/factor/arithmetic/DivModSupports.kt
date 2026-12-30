package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.DivMod
import com.eignex.klause.ir.IntDomain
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

private const val FILTER_IDLE = 0
private const val FILTER_SCAN = 1
private const val FILTER_PRUNE = 2

private const val COVER_NONE = 0
private const val COVER_DIVIDEND = 1
private const val COVER_DIVISOR = 2

private val NO_SUPPORTS = emptyArray<LongHashSet>()

// Holds a retained support table and, when the cache budget is full, a transient table paused mid-grant.
internal class DivModSlot : Trailed {
    var cached: DivModSupports? = null
    var pending: DivModSupports? = null

    fun parkTransient(state: PropagationState, transient: DivModSupports) {
        if (pending == null && state.undoLogging) state.logReversible(this)
        pending = transient
    }

    fun clearTransient() {
        pending = null
    }

    override fun restore() {
        pending = null
    }
}

internal class DivModSupports(
    private val relation: DivMod,
    state: PropagationState,
    availableCells: Int,
) {
    private val dividend = relation.dividend
    private val divisor = relation.divisor
    private val sourceDividend = state.intDomains[dividend]
    private val sourceDivisor = divisor?.let { state.intDomains[it] }
    private val constant = relation.constantDivisor
    private val constantWord = constant?.takeIf { it.fitsLong() }?.toLongExact()
    private val roles = relation.intVars
    private val variables = roles.distinct().toIntArray()
    private val columns = IntArray(roles.size) { variables.indexOf(roles[it]) }
    private val maxPairs = sourceDividend.span().size * (sourceDivisor?.span()?.size ?: 1)
    val storageCells: Int = 64 + maxPairs * roles.size
    val retained: Boolean = storageCells <= availableCells
    private val compactTable = if (retained) DivModCompactTable(roles, variables, maxPairs) else null
    private var supports = NO_SUPPORTS
    private val minima = if (retained) LongArray(0) else LongArray(variables.size)
    private val maxima = if (retained) LongArray(0) else LongArray(variables.size)
    private val roleScratch = if (retained) LongArray(0) else LongArray(roles.size)

    private var built = false
    private var buildStarted = false
    private var buildDividend = 0L
    private var buildDivisorStarted = false
    private var buildDivisor = 0L

    private var verifiedDividend: IntDomain = sourceDividend
    private var verifiedDivisor: IntDomain? = sourceDivisor
    private var rootVerifiedDividend: IntDomain? = if (state.currentLevel == 0) sourceDividend else null
    private var rootVerifiedDivisor: IntDomain? = if (state.currentLevel == 0) sourceDivisor else null
    private var coverPhase = COVER_NONE
    private var coverDomain: IntDomain? = null
    private var coverNext = 0L

    private var filterPhase = FILTER_IDLE
    private var filterParked = false
    private var filterUndoSize = 0
    private var filterPropagations = 0L
    private var filterLevel = 0
    private val filterDomains = if (retained) emptyArray() else arrayOfNulls<IntDomain>(variables.size)
    private var filterReasonReady = false
    private var filterReason: IntArray? = null
    private var pruneColumn = 0
    private var pruneBoundsDone = false

    private val filterTrail = object : Trailed {
        override fun restore() {
            clearFilter()
        }
    }

    // Output domains never constrain construction: their restored values must recover all supports.
    // Operand coverage is rechecked because this advisory payload survives undo without a snapshot.
    fun covers(state: PropagationState): Boolean {
        val currentDividend = state.intDomains[dividend]
        if (!coversOperand(
                state,
                sourceDividend,
                currentDividend,
                verifiedDividend,
                rootVerifiedDividend,
                COVER_DIVIDEND,
            )
        ) {
            return false
        }
        verifiedDividend = currentDividend
        if (state.currentLevel == 0) rootVerifiedDividend = currentDividend
        val currentDivisor = divisor?.let { state.intDomains[it] } ?: return true
        val ok = coversOperand(
            state,
            checkNotNull(sourceDivisor),
            currentDivisor,
            verifiedDivisor,
            rootVerifiedDivisor,
            COVER_DIVISOR,
        )
        if (ok) {
            verifiedDivisor = currentDivisor
            if (state.currentLevel == 0) rootVerifiedDivisor = currentDivisor
        }
        return ok
    }

    private fun coversOperand(
        state: PropagationState,
        source: IntDomain,
        current: IntDomain,
        verified: IntDomain?,
        rootVerified: IntDomain?,
        phase: Int,
    ): Boolean = when {
        current === source || current === verified || current === rootVerified -> true
        current.min < source.min || current.max > source.max -> {
            clearCover()
            false
        }
        source.holeCount == 0L -> true
        // Above level 0 under undo logging, domains narrow monotonically from the verified level-0 root domain.
        state.currentLevel > 0 && state.undoLogging && rootVerified != null -> true
        else -> verifyHoledCoverage(state, source, current, phase)
    }

    private fun verifyHoledCoverage(
        state: PropagationState,
        source: IntDomain,
        current: IntDomain,
        phase: Int,
    ): Boolean {
        var value = if (coverPhase == phase && coverDomain === current) coverNext else current.min
        var covered = true
        try {
            while (true) {
                coverNext = value
                state.checkFiniteWork()
                if (value !in source) {
                    covered = false
                    break
                }
                if (value == current.max) break
                value = current.higher(value)
            }
        } catch (stop: FinitePropagationInterrupted) {
            coverPhase = phase
            coverDomain = current
            throw stop
        }
        clearCover()
        return covered
    }

    private fun clearCover() {
        coverPhase = COVER_NONE
        coverDomain = null
    }

    fun propagate(state: PropagationState, factorId: Int, priorReason: IntArray?, limit: Int): Boolean {
        val incremental = compactTable
        return if (incremental != null) {
            ensureBuilt(state)
            incremental.propagate(state, factorId, priorReason, limit)
        } else {
            filterTransient(state, factorId, priorReason, limit)
        }
    }

    private fun ensureBuilt(state: PropagationState) {
        if (built) return
        val divisors = sourceDivisor
        if (!buildStarted) {
            buildDividend = sourceDividend.min
            buildStarted = true
        }
        while (true) {
            val av = buildDividend
            if (divisors == null) {
                state.checkFiniteWork()
                addTuple(state, av, null)
            } else {
                buildDivisorBucket(state, av, divisors)
            }
            if (av == sourceDividend.max) break
            buildDividend = sourceDividend.higher(av)
        }
        built = true
    }

    private fun buildDivisorBucket(state: PropagationState, av: Long, divisors: IntDomain) {
        if (!buildDivisorStarted) {
            buildDivisor = divisors.min
            buildDivisorStarted = true
        }
        while (true) {
            val bv = buildDivisor
            state.checkFiniteWork()
            addTuple(state, av, bv)
            if (bv == divisors.max) break
            buildDivisor = divisors.higher(bv)
        }
        buildDivisorStarted = false
    }

    private fun append(state: PropagationState, av: Long, bv: Long?, quotient: Long, remainder: Long) {
        val incremental = compactTable
        if (incremental != null) {
            incremental.recordTuple(av, bv, quotient, remainder)
            return
        }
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

    private fun filterTransient(state: PropagationState, factorId: Int, priorReason: IntArray?, limit: Int): Boolean {
        // A paused filter owns its partial sets until pruning finishes, even across a nested propagation.
        if (supports.isEmpty()) {
            supports = state.divModSupportScratch?.takeIf { it.size >= variables.size }
                ?: Array(variables.size) { LongHashSet() }
            state.divModSupportScratch = null
        }
        if (!canResumeFilter(state)) resetFilter(priorReason)
        return try {
            if (filterPhase == FILTER_SCAN) {
                ensureBuilt(state)
                filterPhase = FILTER_PRUNE
                pruneColumn = 0
                pruneBoundsDone = false
            }
            val ok = pruneDomains(state, factorId, limit)
            clearFilter()
            state.divModSupportScratch = supports
            supports = NO_SUPPORTS
            ok
        } catch (stop: FinitePropagationInterrupted) {
            parkFilter(state)
            throw stop
        }
    }

    private fun canResumeFilter(state: PropagationState): Boolean =
        filterPhase != FILTER_IDLE &&
            state.undo.size == filterUndoSize &&
            state.propagations == filterPropagations &&
            state.currentLevel == filterLevel &&
            variables.indices.all { state.intDomains[variables[it]] === filterDomains[it] }

    private fun resetFilter(priorReason: IntArray?) {
        for (values in supports) values.clear()
        minima.fill(Long.MAX_VALUE)
        maxima.fill(Long.MIN_VALUE)
        built = false
        buildStarted = false
        buildDivisorStarted = false
        filterPhase = FILTER_SCAN
        filterReason = priorReason
        filterReasonReady = priorReason != null
    }

    private fun parkFilter(state: PropagationState) {
        if (!filterParked && state.undoLogging) state.logReversible(filterTrail)
        filterParked = true
        filterUndoSize = state.undo.size
        filterPropagations = state.propagations
        filterLevel = state.currentLevel
        for (column in variables.indices) filterDomains[column] = state.intDomains[variables[column]]
    }

    private fun clearFilter() {
        filterPhase = FILTER_IDLE
        filterParked = false
        filterReason = null
        filterReasonReady = false
    }

    private fun pruneDomains(state: PropagationState, factorId: Int, limit: Int): Boolean {
        while (pruneColumn < variables.size) {
            if (!pruneColumnValues(state, factorId, pruneColumn, limit)) return false
            pruneColumn++
            pruneBoundsDone = false
        }
        return true
    }

    private fun pruneColumnValues(state: PropagationState, factorId: Int, column: Int, limit: Int): Boolean {
        val values = supports[column]
        if (values.isEmpty()) return false
        val variable = variables[column]
        if (!pruneBoundsDone) {
            // Supports are a subset of the live domain, so equal counts prove there is no edit.
            if (state.intDomains[variable].valueCount == values.size.toLong()) return true
            if (!filterReasonReady) {
                filterReason = when {
                    state.currentLevel == 0 || !state.trackExplanations -> null
                    state.undoLogging && factorId in 0 until state.totalFactorCount ->
                        state.lazyReason(emptyIntArray(), factorId)
                    else -> collectHoleAndBoundAntecedents(state, roles)
                }
                filterReasonReady = true
            }
            if (!state.tightenIntMin(variable, minima[column], filterReason) ||
                !state.tightenIntMax(variable, maxima[column], filterReason)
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
        return state.restrictIntToSurvivors(variable, survivors, filterReason)
    }
}
