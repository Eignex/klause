package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.CardinalityPropagator
import com.eignex.klause.factor.bool.IndexedPseudoBooleanPropagator
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.LongConstList
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

internal fun isBasePbManaged(propagator: Propagator): Boolean =
    propagator === IndexedPseudoBooleanPropagator || propagator is CardinalityPropagator

// Immutable normalized base pseudo-Boolean rows and flat per-literal CSR postings, shared across sessions on a
// projection. Every row is in canonical `Σ weights(k)·literals(k) ≥ totalWeight − limit` form over distinct variables
// with positive descending weights and `limit < totalWeight`, or an empty `limit = -1` sentinel when root-infeasible.
internal class BasePbCatalog(
    val factorIds: IntArray,
    val limits: LongArray,
    val weights: Array<LongArray>,
    val literals: Array<IntArray>,
    val initialCheckRows: IntArray,
    val watchOffsets: IntArray,
    val watchPostings: LongArray,
) {
    val rowCount: Int get() = factorIds.size

    companion object {
        fun build(problem: Problem, propagators: Array<out Propagator>): BasePbCatalog? {
            if (problem.numBoolVars == 0 || !hasIndexedPb(propagators)) return null
            val builder = Builder(problem)
            for (fid in propagators.indices) {
                when (propagators[fid]) {
                    IndexedPseudoBooleanPropagator -> builder.addFactor(fid, problem.factors[fid] as PseudoBoolean)
                    is CardinalityPropagator -> builder.addCardinality(fid, problem.factors[fid] as Cardinality)
                }
            }
            return builder.finish()
        }

        fun preparation(problem: Problem, propagators: Array<out Propagator>): Sequence<BasePbCatalog?> = sequence {
            if (problem.numBoolVars == 0) {
                yield(null)
                return@sequence
            }
            var hasIndexed = false
            var visits = 0
            for (prop in propagators) {
                if (isBasePbManaged(prop)) {
                    hasIndexed = true
                    break
                }
                if (++visits >= PROPAGATION_PREPARATION_BATCH_SIZE) {
                    visits = 0
                    yield(null)
                }
            }
            if (!hasIndexed) {
                yield(null)
                return@sequence
            }
            val builder = Builder(problem)
            yield(null)
            for (fid in propagators.indices) {
                visits += when (propagators[fid]) {
                    IndexedPseudoBooleanPropagator -> builder.addFactor(fid, problem.factors[fid] as PseudoBoolean)
                    is CardinalityPropagator -> builder.addCardinality(fid, problem.factors[fid] as Cardinality)
                    else -> 1
                }
                if (visits >= PROPAGATION_PREPARATION_BATCH_SIZE) {
                    visits = 0
                    yield(null)
                }
            }
            if (builder.rowCount == 0) {
                yield(null)
                return@sequence
            }
            val literalCount = 2 * problem.numBoolVars
            val offsets = IntArray(literalCount + 1)
            val counts = builder.literalCounts
            var total = 0
            for (lit in 0 until literalCount) {
                offsets[lit] = total
                total += counts[lit]
                if (++visits >= PROPAGATION_PREPARATION_BATCH_SIZE) {
                    visits = 0
                    yield(null)
                }
            }
            offsets[literalCount] = total
            val postings = LongArray(total)
            yield(null)
            for (lit in 0 until literalCount) counts[lit] = offsets[lit]
            val literals = builder.literals
            for (rowId in literals.indices) {
                val rowLits = literals[rowId]
                for (term in rowLits.indices) {
                    val lit = rowLits[term]
                    postings[counts[lit]++] = packPosting(rowId, term)
                }
                visits += rowLits.size + 1
                if (visits >= PROPAGATION_PREPARATION_BATCH_SIZE) {
                    visits = 0
                    yield(null)
                }
            }
            yield(builder.complete(offsets, postings))
        }

        private fun hasIndexedPb(propagators: Array<out Propagator>): Boolean {
            for (prop in propagators) {
                if (isBasePbManaged(prop)) return true
            }
            return false
        }

        private fun packPosting(rowId: Int, termIndex: Int): Long =
            (termIndex.toLong() shl 32) or (rowId.toLong() and 0xFFFFFFFFL)

        private class Builder(problem: Problem) {
            private val seenStamp = IntArray(problem.numBoolVars)
            private val varSlot = IntArray(problem.numBoolVars)
            private val termVars = IntArrayList()
            private val termCoeffs = LongArrayList()
            private val factorIds = IntArrayList()
            private val limits = LongArrayList()
            private val weights = ArrayList<LongArray>()
            val literals = ArrayList<IntArray>()
            private val initialCheckRows = IntArrayList()
            val literalCounts = IntArray(2 * problem.numBoolVars)

            val rowCount: Int get() = factorIds.size

            // Normalizes a `permitsLongPseudoBoolean` row into 0, 1, or 2 canonical `>=` rows.
            // Every partial sum over a subset of variables equals a valid assignment's activity in [lo, hi],
            // with `hi - lo <= Long.MAX_VALUE` and non-MIN_VALUE `lo - bound` and `hi - bound`, avoiding overflow.
            fun addFactor(fid: Int, source: PseudoBoolean): Int {
                val words = checkNotNull(source.integerConstants)
                val constShift = collapseTerms(fid + 1, words.coefficients, source.literals)
                val nonZero = countNonZeroTerms()
                val bound = words.bound
                val op = source.op
                if (nonZero == 0) {
                    if ((op != PbOp.LE && constShift < bound) || (op != PbOp.GE && constShift > bound)) {
                        addRootInfeasible(fid)
                    }
                    return source.literals.size + 1
                }
                emitCanonicalBounds(
                    fid,
                    checkGe = op != PbOp.LE,
                    geBound = bound,
                    checkLe = op != PbOp.GE,
                    leBound = bound,
                    constShift = constShift,
                    nonZero = nonZero,
                )
                return source.literals.size + nonZero * 2 + 1
            }

            fun addCardinality(fid: Int, source: Cardinality): Int {
                val srcLits = source.literals
                if (source.min > source.max) {
                    addRootInfeasible(fid)
                    return srcLits.size + 1
                }
                val constShift = collapseUnitTerms(fid + 1, srcLits)
                val nonZero = countNonZeroTerms()
                if (nonZero == 0) {
                    if (constShift < source.min.toLong() || constShift > source.max.toLong()) {
                        addRootInfeasible(fid)
                    }
                    return srcLits.size + 1
                }
                emitCanonicalBounds(
                    fid,
                    checkGe = source.min > 0,
                    geBound = source.min.toLong(),
                    checkLe = source.max < srcLits.size,
                    leBound = source.max.toLong(),
                    constShift = constShift,
                    nonZero = nonZero,
                )
                return srcLits.size + nonZero * 2 + 1
            }

            private fun collapseUnitTerms(stamp: Int, srcLits: IntArray): Long {
                termVars.clear()
                termCoeffs.clear()
                var constShift = 0L
                for (k in srcLits.indices) {
                    val lit = srcLits[k]
                    val v = Lit.variable(lit)
                    val signed = if (Lit.isPositive(lit)) {
                        1L
                    } else {
                        constShift += 1L
                        -1L
                    }
                    if (seenStamp[v] != stamp) {
                        seenStamp[v] = stamp
                        varSlot[v] = termVars.size
                        termVars.add(v)
                        termCoeffs.add(signed)
                    } else {
                        val slot = varSlot[v]
                        termCoeffs[slot] = termCoeffs[slot] + signed
                    }
                }
                return constShift
            }

            private fun collapseTerms(
                stamp: Int,
                coeffs: LongConstList,
                srcLits: IntArray,
            ): Long {
                termVars.clear()
                termCoeffs.clear()
                var constShift = 0L
                for (k in srcLits.indices) {
                    val w = coeffs.at(k)
                    if (w == 0L) continue
                    val lit = srcLits[k]
                    val v = Lit.variable(lit)
                    val signed = if (Lit.isPositive(lit)) {
                        w
                    } else {
                        constShift += w
                        -w
                    }
                    if (seenStamp[v] != stamp) {
                        seenStamp[v] = stamp
                        varSlot[v] = termVars.size
                        termVars.add(v)
                        termCoeffs.add(signed)
                    } else {
                        val slot = varSlot[v]
                        termCoeffs[slot] = termCoeffs[slot] + signed
                    }
                }
                return constShift
            }

            private fun countNonZeroTerms(): Int {
                var nonZero = 0
                for (i in 0 until termCoeffs.size) {
                    if (termCoeffs[i] != 0L) nonZero++
                }
                return nonZero
            }

            @Suppress("LongParameterList")
            private fun emitCanonicalBounds(
                fid: Int,
                checkGe: Boolean,
                geBound: Long,
                checkLe: Boolean,
                leBound: Long,
                constShift: Long,
                nonZero: Int,
            ) {
                val rawWeights = LongArray(nonZero)
                val rawGeLits = IntArray(nonZero)
                var maxSum = constShift
                var minSum = constShift
                var totalWeight = 0L
                var out = 0
                for (i in 0 until termCoeffs.size) {
                    val c = termCoeffs[i]
                    if (c == 0L) continue
                    val v = termVars[i]
                    if (c > 0L) {
                        maxSum += c
                        rawWeights[out] = c
                        rawGeLits[out] = Lit.make(v, true)
                        totalWeight += c
                    } else {
                        minSum += c
                        val absC = -c
                        rawWeights[out] = absC
                        rawGeLits[out] = Lit.make(v, false)
                        totalWeight += absC
                    }
                    out++
                }
                val limitGe = if (checkGe) maxSum - geBound else Long.MAX_VALUE
                val limitLe = if (checkLe) leBound - minSum else Long.MAX_VALUE
                val needGe = checkGe && limitGe < totalWeight
                val needLe = checkLe && limitLe < totalWeight
                if (!needGe && !needLe) return
                if ((needGe && limitGe < 0L) || (needLe && limitLe < 0L)) {
                    addRootInfeasible(fid)
                    return
                }
                val (sortedW, sortedGe) = PbSlackRows.sortDescending(rawWeights, rawGeLits)
                if (needGe) addRow(fid, limitGe, sortedW, sortedGe)
                if (needLe) {
                    val sortedLe = IntArray(nonZero) { Lit.negate(sortedGe[it]) }
                    addRow(fid, limitLe, sortedW, sortedLe)
                }
            }

            private fun addRootInfeasible(fid: Int) {
                val rowId = factorIds.size
                factorIds.add(fid)
                limits.add(-1L)
                weights.add(emptyLongArray())
                literals.add(emptyIntArray())
                initialCheckRows.add(rowId)
            }

            private fun addRow(fid: Int, limit: Long, rowWeights: LongArray, rowLiterals: IntArray) {
                val rowId = factorIds.size
                factorIds.add(fid)
                limits.add(limit)
                weights.add(rowWeights)
                literals.add(rowLiterals)
                if (rowWeights.isNotEmpty() && rowWeights[0] > limit) initialCheckRows.add(rowId)
                for (lit in rowLiterals) literalCounts[lit]++
            }

            fun finish(): BasePbCatalog? {
                if (rowCount == 0) return null
                val literalCount = literalCounts.size
                val offsets = IntArray(literalCount + 1)
                var total = 0
                for (lit in 0 until literalCount) {
                    offsets[lit] = total
                    total += literalCounts[lit]
                }
                offsets[literalCount] = total
                val postings = LongArray(total)
                for (lit in 0 until literalCount) literalCounts[lit] = offsets[lit]
                for (rowId in literals.indices) {
                    val rowLits = literals[rowId]
                    for (term in rowLits.indices) {
                        val lit = rowLits[term]
                        postings[literalCounts[lit]++] = packPosting(rowId, term)
                    }
                }
                return complete(offsets, postings)
            }

            fun complete(offsets: IntArray, postings: LongArray): BasePbCatalog = BasePbCatalog(
                factorIds = factorIds.toIntArray(),
                limits = limits.toLongArray(),
                weights = weights.toTypedArray(),
                literals = literals.toTypedArray(),
                initialCheckRows = initialCheckRows.toIntArray(),
                watchOffsets = offsets,
                watchPostings = postings,
            )
        }
    }
}

// Per-session trailed-slack propagation over the model's immutable [BasePbCatalog].
// Static CSR postings never retire and rows never enter above level 0, so only per-row slack and prefix live on the
// reversible trail and lazy reasons defer explanation construction until conflict analysis resolves through a pin.
internal class BasePbRows(
    private val state: PropagationState,
    val catalog: BasePbCatalog,
) : Trailed {
    private val slack = catalog.limits.copyOf()
    private val prefix = IntArray(catalog.rowCount)

    // Reversible trail of `slack` (non-negative row id) and `prefix` (bitwise inverted row id) updates, batched per
    // propagation step.
    private val undoRowId = IntArrayList()
    private val undoOldValue = LongArrayList()
    private val undoFrameStart = IntArrayList()

    var bcpHead: Int = 0
    private var initialCheckCursor: Int = 0
    private var initialCheckedAtRoot: Boolean = catalog.initialCheckRows.isEmpty()
    private var postingCursor: Int = -1
    private var resumeRow: Int = -1
    private var lastConflictRow: Int = -1
    private var lastConflictExcess: Long = 0L
    private var stepBudget: Int = Int.MAX_VALUE

    val hasWork: Boolean
        get() = resumeRow >= 0 || postingCursor >= 0 || bcpHead < state.boolPinOrder.size ||
            initialCheckCursor < catalog.initialCheckRows.size

    fun propagate(
        cancellation: ExecutionControl,
        floor: Int,
        cancelIsPause: Boolean = false,
        maxSteps: Int = Int.MAX_VALUE,
    ): IntArray? {
        stepBudget = maxSteps
        if (resumeRow >= 0 && !finishResumedRow(cancellation, floor, cancelIsPause)) return null
        val trail = state.boolPinOrder
        val initialRows = catalog.initialCheckRows
        while (hasWork) {
            val trailConflict = sweepTrail(trail, cancellation, floor, cancelIsPause)
            if (trailConflict != null) return trailConflict
            if (postingCursor >= 0 || resumeRow >= 0 || state.runCancelled || budgetExhausted()) return null
            if (initialCheckCursor < initialRows.size) {
                val initialConflict = checkInitial(cancellation, floor, cancelIsPause)
                if (initialConflict != null || state.runCancelled) return initialConflict
                if (initialCheckCursor < initialRows.size) return null
            }
        }
        return null
    }

    private fun finishResumedRow(cancellation: ExecutionControl, floor: Int, cancelIsPause: Boolean): Boolean {
        val rowId = resumeRow
        val startUndo = undoRowId.size
        val completed = try {
            pinHeavierThan(rowId, slack[rowId], cancellation, floor, cancelIsPause)
        } finally {
            commitUndoFrame(startUndo)
        }
        if (completed) resumeRow = -1
        return completed
    }

    private fun sweepTrail(
        trail: IntArrayList,
        cancellation: ExecutionControl,
        floor: Int,
        cancelIsPause: Boolean,
    ): IntArray? {
        val assignments = state.assignments
        val numBools = state.problem.numBoolVars
        while (postingCursor >= 0 || bcpHead < trail.size) {
            if (budgetExhausted()) return null
            if (bcpHead >= trail.size) {
                postingCursor = -1
                return null
            }
            val v = trail[bcpHead]
            if (v >= numBools || !assignments.assignedAt(v)) {
                postingCursor = -1
                bcpHead++
                continue
            }
            val falseLit = Lit.make(v, !assignments.valueAt(v))
            val conflict = sweepFalseLit(falseLit, cancellation, floor, cancelIsPause)
            if (conflict != null) {
                postingCursor = -1
                resumeRow = -1
                bcpHead++
                return conflict
            }
            if (postingCursor >= 0 || resumeRow >= 0 || state.runCancelled) return null
            bcpHead++
        }
        return null
    }

    private fun checkInitial(
        cancellation: ExecutionControl,
        floor: Int,
        cancelIsPause: Boolean,
    ): IntArray? {
        val initialRows = catalog.initialCheckRows
        val allWeights = catalog.weights
        var visited = 0
        while (initialCheckCursor < initialRows.size) {
            if (budgetExhausted()) return null
            if (visited > 0 && stopRequested(cancellation, visited, floor)) {
                if (!cancelIsPause) state.runCancelled = true
                return null
            }
            visited++
            consumeStep()
            val rowId = initialRows[initialCheckCursor]
            val rowSlack = slack[rowId]
            if (rowSlack < 0L) return recordConflict(rowId, -rowSlack - 1L)
            val weights = allWeights[rowId]
            val p = prefix[rowId]
            if (p < weights.size && weights[p] > rowSlack) {
                val startUndo = undoRowId.size
                val completed = try {
                    pinHeavierThan(rowId, rowSlack, cancellation, floor, cancelIsPause)
                } finally {
                    commitUndoFrame(startUndo)
                }
                if (!completed) return null
            }
            initialCheckCursor++
        }
        if (state.levelToDecisionVar.size == 0) initialCheckedAtRoot = true
        return null
    }

    private fun sweepFalseLit(
        falseLit: Int,
        cancellation: ExecutionControl,
        floor: Int,
        cancelIsPause: Boolean,
    ): IntArray? {
        val offsets = catalog.watchOffsets
        val start = offsets[falseLit]
        val end = offsets[falseLit + 1]
        var i = if (postingCursor >= 0) postingCursor else start
        postingCursor = -1
        if (i >= end) return null
        val postings = catalog.watchPostings
        val allWeights = catalog.weights
        val startUndo = undoRowId.size
        var work = 0L
        var visited = 0
        try {
            while (i < end) {
                if (budgetExhausted()) {
                    postingCursor = i
                    state.work += work
                    return null
                }
                if (visited > 0 && stopRequested(cancellation, visited, floor)) {
                    postingCursor = i
                    state.work += work
                    if (!cancelIsPause) state.runCancelled = true
                    return null
                }
                visited++
                consumeStep()
                val posting = postings[i]
                val rowId = posting.toInt()
                val weights = allWeights[rowId]
                work++
                val oldSlack = slack[rowId]
                val newSlack = oldSlack - weights[(posting ushr 32).toInt()]
                logSlack(rowId, oldSlack)
                slack[rowId] = newSlack
                if (newSlack < 0L) {
                    state.work += work
                    return recordConflict(rowId, -newSlack - 1L)
                }
                i++
                val p = prefix[rowId]
                if (p < weights.size && weights[p] > newSlack) {
                    state.work += work
                    work = 0L
                    if (!pinHeavierThan(rowId, newSlack, cancellation, floor, cancelIsPause)) {
                        resumeRow = rowId
                        postingCursor = i
                        return null
                    }
                }
            }
            state.work += work
            return null
        } finally {
            commitUndoFrame(startUndo)
        }
    }

    private fun pinHeavierThan(
        rowId: Int,
        rowSlack: Long,
        cancellation: ExecutionControl,
        floor: Int,
        cancelIsPause: Boolean,
    ): Boolean {
        val weights = catalog.weights[rowId]
        val lits = catalog.literals[rowId]
        val fid = catalog.factorIds[rowId]
        val level = state.levelToDecisionVar.size
        val stores = state.booleanReasons.storesAntecedents
        val assignments = state.assignments
        val oldPrefix = prefix[rowId]
        var next = oldPrefix
        var visited = 0
        var completed = true
        while (next < weights.size) {
            val weight = weights[next]
            if (weight <= rowSlack) break
            if (budgetExhausted()) {
                completed = false
                break
            }
            if (visited > 0 && stopRequested(cancellation, visited, floor)) {
                if (!cancelIsPause) state.runCancelled = true
                completed = false
                break
            }
            visited++
            consumeStep()
            state.work++
            val lit = lits[next]
            val v = Lit.variable(lit)
            if (!assignments.assignedAt(v)) {
                state.currentFactor = fid
                state.currentLevel = level
                val reason = if (level == 0 || !stores) null else {
                    val excess = weight - rowSlack - 1L
                    val marker = state.lazyReasonSlots(4, fid)
                    marker[LAZY_PAYLOAD] = rowId
                    marker[LAZY_PAYLOAD + 1] = next
                    marker[LAZY_PAYLOAD + 2] = excess.toInt()
                    marker[LAZY_PAYLOAD + 3] = (excess ushr 32).toInt()
                    marker
                }
                check(state.pinBool(v, Lit.isPositive(lit), reason))
            }
            next++
        }
        if (next != oldPrefix) {
            logPrefix(rowId, oldPrefix)
            prefix[rowId] = next
        }
        return completed
    }

    private fun recordConflict(rowId: Int, excess: Long): IntArray {
        val fid = catalog.factorIds[rowId]
        lastConflictRow = rowId
        lastConflictExcess = excess
        state.currentFactor = fid
        state.seedConflictFactor(fid)
        val out = falseLevels(catalog.literals[rowId])
        state.conflictLevels = out
        return out
    }

    private fun falseLevels(literals: IntArray): IntArray {
        val reasons = state.booleanReasons
        val levels = state.levelScratch
        levels.clear()
        for (lit in literals) {
            state.work++
            if (state.litFalse(lit)) {
                val level = reasons.levelAt(Lit.variable(lit))
                if (level > 0) levels.add(level)
            }
        }
        return if (levels.size == 0) emptyIntArray() else levels.toIntArray()
    }

    fun explain(payload: IntArray, atTrail: Int, atLevel: Int): IntArray {
        val rowId = payload[0]
        val excludedTerm = payload[1]
        val excess = (payload[2].toLong() and 0xFFFFFFFFL) or (payload[3].toLong() shl 32)
        return explainRow(rowId, excludedTerm, excess, atTrail, atLevel)
    }

    fun conflictClause(factorId: Int): IntArray? {
        val rowId = lastConflictRow
        if (rowId < 0 || catalog.factorIds[rowId] != factorId) return null
        return explainRow(
            rowId,
            excludedTerm = -1,
            excess = lastConflictExcess,
            atTrail = -1,
            atLevel = state.levelToDecisionVar.size,
        )
    }

    private fun explainRow(
        rowId: Int,
        excludedTerm: Int,
        excess: Long,
        atTrail: Int,
        atLevel: Int,
    ): IntArray {
        val weights = catalog.weights[rowId]
        return explainPbRow(
            state,
            catalog.literals[rowId],
            excludedTerm,
            excess,
            atTrail,
            atLevel,
            isFalse = { state.litFalse(it) },
            weightAt = { weights[it] },
        )
    }

    fun onRetraction(newTrailSize: Int) {
        if (bcpHead > newTrailSize) bcpHead = newTrailSize
        resumeRow = -1
        postingCursor = -1
        lastConflictRow = -1
        if (!initialCheckedAtRoot) initialCheckCursor = 0
    }

    private fun budgetExhausted(): Boolean = stepBudget != Int.MAX_VALUE && stepBudget <= 0

    private fun consumeStep() {
        if (stepBudget != Int.MAX_VALUE) stepBudget--
    }

    private fun logSlack(rowId: Int, oldSlack: Long) {
        if (!state.undoLogging) return
        undoRowId.add(rowId)
        undoOldValue.add(oldSlack)
    }

    private fun logPrefix(rowId: Int, oldPrefix: Int) {
        if (!state.undoLogging) return
        undoRowId.add(rowId.inv())
        undoOldValue.add(oldPrefix.toLong())
    }

    private fun commitUndoFrame(startUndo: Int) {
        if (undoRowId.size > startUndo) {
            undoFrameStart.add(startUndo)
            state.logReversible(this)
        }
    }

    override fun restore() {
        val frameIdx = undoFrameStart.size - 1
        val target = undoFrameStart[frameIdx]
        undoFrameStart.truncateTo(frameIdx)
        var i = undoRowId.size - 1
        while (i >= target) {
            val encoded = undoRowId[i]
            val value = undoOldValue[i]
            if (encoded >= 0) {
                slack[encoded] = value
            } else {
                prefix[encoded.inv()] = value.toInt()
            }
            i--
        }
        undoRowId.truncateTo(target)
        undoOldValue.truncateTo(target)
    }

    private fun stopRequested(cancellation: ExecutionControl, count: Int, floor: Int): Boolean {
        if (cancellation === ExecutionControl.Never || count < floor) return false
        val due = cancellation.stopPolling?.due(1) ?: ((count and NATIVE_CANCEL_POLL_MASK) == 0)
        return due && cancellation()
    }
}
