package com.eignex.klause.factor.arithmetic

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Trailed
import com.eignex.klause.propagation.lazyReason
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
    private val supports = if (retained) emptyArray() else Array(variables.size) { LongHashSet() }
    private val minima = if (retained) LongArray(0) else LongArray(variables.size)
    private val maxima = if (retained) LongArray(0) else LongArray(variables.size)
    private val tuples = if (retained) LongArray(0) else LongArray(maxPairs * roles.size)

    private var built = false
    private var buildStarted = false
    private var buildDividend = 0L
    private var buildDivisorStarted = false
    private var buildDivisor = 0L
    private var tupleEnd = 0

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
    private var scanRow = 0
    private var pruneColumn = 0
    private var pruneBoundsDone = false
    private var pruneExcludeStarted = false
    private var pruneExcludeNext = 0L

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
        ensureBuilt(state)
        val incremental = compactTable
        return if (incremental != null) {
            incremental.propagate(state, factorId, priorReason, limit)
        } else {
            filter(state, factorId, priorReason, limit)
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
                addTuple(av, null)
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
            addTuple(av, bv)
            if (bv == divisors.max) break
            buildDivisor = divisors.higher(bv)
        }
        buildDivisorStarted = false
    }

    // Each operand pair contributes at most one row. An inconsistent alias leaves its slot free.
    private fun append(av: Long, bv: Long?, quotient: Long, remainder: Long) {
        val incremental = compactTable
        if (incremental != null) {
            incremental.recordTuple(av, bv, quotient, remainder)
            return
        }
        tuples[tupleEnd] = av
        if (bv != null) tuples[tupleEnd + 1] = bv
        tuples[tupleEnd + roles.size - 2] = quotient
        tuples[tupleEnd + roles.size - 1] = remainder
        if (variables.size != roles.size) {
            for (role in roles.indices) {
                for (previous in 0 until role) {
                    if (roles[previous] == roles[role] &&
                        tuples[tupleEnd + previous] != tuples[tupleEnd + role]
                    ) {
                        return
                    }
                }
            }
        }
        tupleEnd += roles.size
    }

    private fun addTuple(av: Long, bv: Long?) {
        val wordDivisor = bv ?: constantWord
        if (wordDivisor != null) {
            relation.withWordOutputs(av, wordDivisor) { q, r ->
                append(av, if (divisor != null) wordDivisor else null, q, r)
            }
        } else {
            val exact = relation.outputs(bigIntOf(av), checkNotNull(constant)) ?: return
            if (!exact.first.fitsLong() || !exact.second.fitsLong()) return
            append(av, null, exact.first.toLongExact(), exact.second.toLongExact())
        }
    }

    private fun filter(state: PropagationState, factorId: Int, priorReason: IntArray?, limit: Int): Boolean {
        if (!canResumeFilter(state)) resetFilter(priorReason)
        return try {
            if (filterPhase == FILTER_SCAN) {
                scanSupports(state)
                filterPhase = FILTER_PRUNE
                pruneColumn = 0
                pruneBoundsDone = false
                pruneExcludeStarted = false
            }
            val ok = pruneDomains(state, factorId, limit)
            clearFilter()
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
        filterPhase = FILTER_SCAN
        filterReason = priorReason
        filterReasonReady = priorReason != null
        scanRow = 0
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

    private fun scanSupports(state: PropagationState) {
        while (scanRow < tupleEnd) {
            state.checkFiniteWork()
            inspectRow(state, scanRow)
            scanRow += roles.size
        }
    }

    private fun inspectRow(state: PropagationState, row: Int) {
        for (role in roles.indices) {
            if (tuples[row + role] !in state.intDomains[roles[role]]) return
        }
        for (role in roles.indices) {
            val value = tuples[row + role]
            val column = columns[role]
            supports[column].add(value)
            if (value < minima[column]) minima[column] = value
            if (value > maxima[column]) maxima[column] = value
        }
    }

    private fun pruneDomains(state: PropagationState, factorId: Int, limit: Int): Boolean {
        while (pruneColumn < variables.size) {
            if (!pruneColumnValues(state, factorId, pruneColumn, limit)) return false
            pruneColumn++
            pruneBoundsDone = false
            pruneExcludeStarted = false
        }
        return true
    }

    private fun pruneColumnValues(state: PropagationState, factorId: Int, column: Int, limit: Int): Boolean {
        val values = supports[column]
        if (values.isEmpty()) return false
        val variable = variables[column]
        if (!pruneBoundsDone) {
            // Supports are a subset of the live domain, so equal counts prove there is no edit.
            if (state.intDomains[variable].spanOrNull(limit.toLong())?.size == values.size) return true
            if (!filterReasonReady) {
                filterReason = when {
                    state.currentLevel == 0 -> null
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
            pruneExcludeStarted = false
        }
        return excludeUnsupported(state, variable, values, limit)
    }

    private fun excludeUnsupported(
        state: PropagationState,
        variable: Int,
        values: LongHashSet,
        limit: Int,
    ): Boolean {
        val domain = state.intDomains[variable]
        val span = domain.spanOrNull(limit.toLong()) ?: return true
        if (span.size == values.size) return true
        var value = if (pruneExcludeStarted) domain.ceilingOrNull(pruneExcludeNext) else domain.min
        pruneExcludeStarted = true
        while (value != null) {
            pruneExcludeNext = value
            state.checkFiniteWork()
            val next = if (value == domain.max) null else domain.higher(value)
            if (value !in values && !state.excludeIntValue(variable, value, filterReason)) return false
            value = next
        }
        return true
    }
}
