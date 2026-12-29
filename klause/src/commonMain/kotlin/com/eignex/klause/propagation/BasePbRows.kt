package com.eignex.klause.propagation

import com.eignex.klause.factor.bool.Cardinality
import com.eignex.klause.factor.bool.CardinalityPropagator
import com.eignex.klause.factor.bool.IndexedPseudoBooleanPropagator
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList

internal inline fun basePbWatchOffsets(counts: IntArray, visit: () -> Unit): LongArray {
    val offsets = LongArray(counts.size + 1)
    for (lit in counts.indices) {
        offsets[lit + 1] = offsets[lit] + counts[lit]
        visit()
    }
    return offsets
}

// A row and its arity each fit a positive Int, so their product needs at most 62 bits.
// Each block covers 31 address bits, split between the page directory and the page itself.
internal class BasePbPostings(private val size: Long) {
    private val blocks = Array(((size + BLOCK_MASK) ushr BLOCK_BITS).toInt()) { block ->
        val length = minOf(BLOCK_SIZE, size - (block.toLong() shl BLOCK_BITS))
        arrayOfNulls<LongArray>(((length + PAGE_MASK) ushr PAGE_BITS).toInt())
    }

    operator fun set(index: Long, posting: Long) {
        val block = blocks[(index ushr BLOCK_BITS).toInt()]
        val page = (index.toInt() and Int.MAX_VALUE) ushr PAGE_BITS
        val data = block[page] ?: run {
            val remaining = size - (index and PAGE_MASK.toLong().inv())
            LongArray(minOf(PAGE_SIZE.toLong(), remaining).toInt()).also { block[page] = it }
        }
        data[index.toInt() and PAGE_MASK] = posting
    }

    inline fun forEachPosting(start: Long, end: Long, visit: (Long, Long) -> Unit) {
        var index = start
        while (index < end) {
            val block = blocks[(index ushr BLOCK_BITS).toInt()]
            val page = checkNotNull(block[(index.toInt() and Int.MAX_VALUE) ushr PAGE_BITS])
            var slot = index.toInt() and PAGE_MASK
            val limit = minOf(PAGE_SIZE.toLong(), end - index + slot).toInt()
            while (slot < limit) {
                visit(index, page[slot])
                index++
                slot++
            }
        }
    }

    companion object {
        const val BLOCK_BITS = Int.SIZE_BITS - 1
        const val BLOCK_SIZE = 1L shl BLOCK_BITS
        const val BLOCK_MASK = BLOCK_SIZE - 1
        const val PAGE_BITS = Int.SIZE_BITS / 2
        const val PAGE_SIZE = 1 shl PAGE_BITS
        const val PAGE_MASK = PAGE_SIZE - 1
    }
}

internal fun isBasePbManaged(propagator: Propagator): Boolean =
    propagator === IndexedPseudoBooleanPropagator || propagator is CardinalityPropagator

// Immutable normalized base pseudo-Boolean rows and paged per-literal CSR postings, shared across sessions on a
// projection. Every row is in canonical `Σ weights(k)·literals(k) ≥ totalWeight − limit` form over distinct variables
// with positive descending weights and `limit < totalWeight`, or an empty `limit = -1` sentinel when root-infeasible.
internal class BasePbCatalog(
    val factorIds: IntArray,
    val limits: LongArray,
    val weights: Array<LongArray>,
    val literals: Array<IntArray>,
    val initialCheckRows: IntArray,
    val watchOffsets: LongArray,
    val watchPostings: BasePbPostings,
    val firstWeights: LongArray,
) {
    val rowCount: Int get() = factorIds.size

    companion object {
        fun build(problem: Problem, propagators: Array<out Propagator>): BasePbCatalog? =
            preparation(problem, propagators).last()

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
            val counts = builder.literalCounts
            val offsets = basePbWatchOffsets(counts) {
                if (++visits >= PROPAGATION_PREPARATION_BATCH_SIZE) {
                    visits = 0
                    yield(null)
                }
            }
            val postings = BasePbPostings(offsets.last())
            val firstWeights = LongArray(builder.rowCount)
            yield(null)
            counts.fill(0)
            val literals = builder.literals
            for (rowId in literals.indices) {
                val rowLits = literals[rowId]
                val weights = builder.weights[rowId]
                if (weights.isNotEmpty()) firstWeights[rowId] = weights[0]
                for (term in rowLits.indices) {
                    val lit = rowLits[term]
                    // The high word holds a positive weight or the inverted term index for a wider weight.
                    val weight = weights[term]
                    val payload = if (weight <= Int.MAX_VALUE) weight.toInt() else term.inv()
                    postings[offsets[lit] + counts[lit]++] = PbSlackRows.packPosting(rowId, payload)
                }
                visits += rowLits.size + 1
                if (visits >= PROPAGATION_PREPARATION_BATCH_SIZE) {
                    visits = 0
                    yield(null)
                }
            }
            yield(builder.complete(offsets, postings, firstWeights))
        }

        private class Builder(problem: Problem) {
            private val seenStamp = IntArray(problem.numBoolVars)
            private val varSlot = IntArray(problem.numBoolVars)
            private val termVars = IntArrayList()
            private val termCoeffs = LongArrayList()
            private val factorIds = IntArrayList()
            private val limits = LongArrayList()
            val weights = ArrayList<LongArray>()
            val literals = ArrayList<IntArray>()
            private val initialCheckRows = IntArrayList()
            val literalCounts = IntArray(2 * problem.numBoolVars)

            val rowCount: Int get() = factorIds.size

            // Normalizes a `permitsLongPseudoBoolean` row into 0, 1, or 2 canonical `>=` rows.
            // Every partial sum over a subset of variables equals a valid assignment's activity in [lo, hi],
            // with `hi - lo <= Long.MAX_VALUE` and non-MIN_VALUE `lo - bound` and `hi - bound`, avoiding overflow.
            fun addFactor(fid: Int, source: PseudoBoolean): Int {
                val words = checkNotNull(source.integerConstants)
                val coefficients = words.coefficients
                val constShift = collapseTerms(fid + 1, source.literals) { coefficients.at(it) }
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
                val constShift = collapseTerms(fid + 1, srcLits) { 1L }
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

            private inline fun collapseTerms(stamp: Int, srcLits: IntArray, weightAt: (Int) -> Long): Long {
                termVars.clear()
                termCoeffs.clear()
                var constShift = 0L
                for (k in srcLits.indices) {
                    val w = weightAt(k)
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

            fun complete(
                offsets: LongArray,
                postings: BasePbPostings,
                firstWeights: LongArray,
            ): BasePbCatalog = BasePbCatalog(
                factorIds = factorIds.toIntArray(),
                limits = limits.toLongArray(),
                weights = weights.toTypedArray(),
                literals = literals.toTypedArray(),
                initialCheckRows = initialCheckRows.toIntArray(),
                watchOffsets = offsets,
                watchPostings = postings,
                firstWeights = firstWeights,
            )
        }
    }
}

// Per-session trailed-slack propagation over the model's immutable [BasePbCatalog].
// Static CSR postings never retire and rows never enter above level 0, so only per-row slack and prefix live on the
// reversible trail and lazy reasons defer explanation construction until conflict analysis resolves through a pin.
internal class BasePbRows(
    state: PropagationState,
    val catalog: BasePbCatalog,
) : TrailedSlackRows(state) {
    private val slack = catalog.limits.copyOf()
    private val prefix = IntArray(catalog.rowCount)
    private val nextWeight = catalog.firstWeights.copyOf()

    var bcpHead: Int = 0
    private var initialCheckCursor: Int = 0
    private var initialCheckedAtRoot: Boolean = catalog.initialCheckRows.isEmpty()
    private var postingCursor: Long = -1L
    private var resumeRow: Int = -1
    private var lastConflictRow: Int = -1
    private var lastConflictExcess: Long = 0L
    private var stepBudget: Int = Int.MAX_VALUE

    val hasWork: Boolean
        get() = resumeRow >= 0 || postingCursor >= 0L || bcpHead < state.boolPinOrder.size ||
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
            if (postingCursor >= 0L || resumeRow >= 0 || state.runCancelled || budgetExhausted()) return null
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
        undoFrame { if (!pinHeavierThan(rowId, slack[rowId], cancellation, floor, cancelIsPause)) return false }
        resumeRow = -1
        return true
    }

    private fun sweepTrail(
        trail: IntArrayList,
        cancellation: ExecutionControl,
        floor: Int,
        cancelIsPause: Boolean,
    ): IntArray? {
        val assignments = state.assignments
        val numBools = state.problem.numBoolVars
        while (postingCursor >= 0L || bcpHead < trail.size) {
            if (budgetExhausted()) return null
            if (bcpHead >= trail.size) {
                postingCursor = -1L
                return null
            }
            val v = trail[bcpHead]
            if (v >= numBools || !assignments.assignedAt(v)) {
                postingCursor = -1L
                bcpHead++
                continue
            }
            val falseLit = Lit.make(v, !assignments.valueAt(v))
            val conflict = sweepFalseLit(falseLit, cancellation, floor, cancelIsPause)
            if (conflict != null) {
                postingCursor = -1L
                resumeRow = -1
                bcpHead++
                return conflict
            }
            if (postingCursor >= 0L || resumeRow >= 0 || state.runCancelled) return null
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
            if (nextWeight[rowId] > rowSlack) {
                undoFrame { if (!pinHeavierThan(rowId, rowSlack, cancellation, floor, cancelIsPause)) return null }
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
        val first = if (postingCursor >= 0L) postingCursor else start
        postingCursor = -1L
        if (first >= end) return null
        val postings = catalog.watchPostings
        val allWeights = catalog.weights
        var work = 0L
        var visited = 0
        undoFrame {
            postings.forEachPosting(first, end) { i, posting ->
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
                val rowId = posting.toInt()
                val payload = (posting ushr 32).toInt()
                val weight = if (payload >= 0) payload.toLong() else allWeights[rowId][payload.inv()]
                work++
                val oldSlack = slack[rowId]
                val newSlack = oldSlack - weight
                logSlack(rowId, oldSlack)
                slack[rowId] = newSlack
                if (newSlack < 0L) {
                    state.work += work
                    return recordConflict(rowId, -newSlack - 1L)
                }
                if (nextWeight[rowId] > newSlack) {
                    state.work += work
                    work = 0L
                    if (!pinHeavierThan(rowId, newSlack, cancellation, floor, cancelIsPause)) {
                        resumeRow = rowId
                        postingCursor = i + 1
                        return null
                    }
                }
            }
        }
        state.work += work
        return null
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
                    putLong(marker, LAZY_PAYLOAD + 2, excess)
                    marker
                }
                check(state.pinBool(v, Lit.isPositive(lit), reason))
            }
            next++
        }
        if (next != oldPrefix) {
            logPrefix(rowId, oldPrefix)
            setPrefix(rowId, next)
        }
        return completed
    }

    private fun setPrefix(rowId: Int, position: Int) {
        prefix[rowId] = position
        val weights = catalog.weights[rowId]
        nextWeight[rowId] = if (position < weights.size) weights[position] else 0L
    }

    private fun recordConflict(rowId: Int, excess: Long): IntArray {
        val fid = catalog.factorIds[rowId]
        lastConflictRow = rowId
        lastConflictExcess = excess
        state.currentFactor = fid
        state.seedConflictFactor(fid)
        val literals = catalog.literals[rowId]
        val out = state.distinctLevels(literals.size) { term ->
            state.work++
            val lit = literals[term]
            if (state.litFalse(lit)) state.booleanReasons.levelAt(Lit.variable(lit)) else -1
        }
        state.conflictLevels = out
        return out
    }

    fun explain(payload: IntArray, atTrail: Int, atLevel: Int): IntArray {
        val rowId = payload[0]
        val excludedTerm = payload[1]
        val excess = longAt(payload, 2)
        return explainPbRow(
            state, catalog.literals[rowId], catalog.weights[rowId], excludedTerm, excess, atTrail, atLevel,
        )
    }

    fun conflictClause(factorId: Int): IntArray? {
        val rowId = lastConflictRow
        if (rowId < 0 || catalog.factorIds[rowId] != factorId) return null
        return explainPbRow(
            state, catalog.literals[rowId], catalog.weights[rowId], excludedTerm = -1, excess = lastConflictExcess,
            atTrail = -1, atLevel = state.levelToDecisionVar.size,
        )
    }

    fun onRetraction(newTrailSize: Int) {
        if (bcpHead > newTrailSize) bcpHead = newTrailSize
        resumeRow = -1
        postingCursor = -1L
        lastConflictRow = -1
        if (!initialCheckedAtRoot) initialCheckCursor = 0
    }

    private fun budgetExhausted(): Boolean = stepBudget != Int.MAX_VALUE && stepBudget <= 0

    private fun consumeStep() {
        if (stepBudget != Int.MAX_VALUE) stepBudget--
    }

    override fun restore() = restoreFrame(
        restoreSlack = { rowId, oldSlack -> slack[rowId] = oldSlack },
        restorePrefix = ::setPrefix,
    )
}
