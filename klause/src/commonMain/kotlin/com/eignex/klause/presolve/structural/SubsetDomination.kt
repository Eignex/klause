package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearForm
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.ir.linearRows
import com.eignex.klause.presolve.ColumnRanges
import com.eignex.klause.presolve.MatrixChangeCursor
import com.eignex.klause.presolve.MatrixRow
import com.eignex.klause.presolve.PresolveInvocation
import com.eignex.klause.presolve.PresolveMatrix
import com.eignex.klause.presolve.PresolveShared
import com.eignex.klause.presolve.observe
import com.eignex.klause.presolve.presolveBudget
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.result.PresolveSizeStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.klause.util.SparseLongRow
import com.eignex.klause.util.linearRowActivity
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact

internal class SubsetDomination(private val visitCap: Int = SUBSET_VISIT_CAP) {
    private class Normal(val signature: SparseLongRow, val droppable: Boolean)
    private class Row(val factor: Int, val normal: Normal) {
        val signature get() = normal.signature
        val droppable get() = normal.droppable
        val width get() = signature.size
        val anchor get() = signature.columnAt(0)
    }

    // A factor is immutable, so its rows normalize once and the same occurrence reuses them in every later call.
    private class Normalized(val rows: List<Normal>, var call: Long)
    private data class Activity(val row: SparseLongRow, val endpoints: List<Long?>)
    private class Progress {
        var version = -1L
        var variable = 0
        var row = 0
        var complete = false
        val tested = HashSet<SparseLongRow>()
    }

    private var previous = emptySet<SparseLongRow>()
    private val anchorVersions = HashMap<Int, MutableMap<Int, Long>>()
    private var version = 0L
    private val progress = HashMap<Activity, Progress>()
    private var rememberedPairs = 0
    private val normalized = HashMap<Factor, Normalized>()
    private var calls = 0L

    // Incremental per-slot normalization cache for PresolveMatrix sessions.
    private val slotNormals = MutableIntObjectMap<List<Normal>>()
    private val pendingNormalize = IntArrayList()
    private var allMatrixComplete = false

    fun resetMatrix() {
        slotNormals.clear()
        pendingNormalize.clear()
        previous = emptySet()
        anchorVersions.clear()
        version = 0L
        progress.clear()
        rememberedPairs = 0
        allMatrixComplete = false
    }

    // Matrix-native subset domination: reads live MatrixRows and non-linear Factors directly via
    // MatrixChangeCursor, preserves incremental completed-pair skipping, and tombstones dominated slots in place.
    fun removeDominatedOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        cancellation: ExecutionControl,
    ): Boolean {
        val budget = cancellation.presolveBudget()
        val lane = budget?.activeInvocation?.lane ?: PresolveLane.SOURCE
        var droppedAny = false
        return budget.observe("subsume-subset", lane, {
            PresolveSizeStats(
                matrix.liveSlotCount, matrix.numBoolVars, matrix.numIntVars, reals = matrix.numRealVars,
            )
        }, null) { invocation ->
            val scan = Scan(cancellation, visitCap)
            invocation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
            if (matrix.numIntVars == 0 || matrix.infeasible) {
                matrix.syncCursor(cursor)
                return@observe false
            }
            val hasSlotChanges = !cursor.hasVisitedSlots || matrix.changeLog.hasPendingSlots(cursor)
            val hasIntChanges = !cursor.hasVisitedIntCols || matrix.changeLog.hasPendingIntCols(cursor)
            if (!hasSlotChanges && !hasIntChanges && pendingNormalize.isEmpty() && allMatrixComplete) {
                return@observe false
            }
            try {
                if (scan.check()) {
                    droppedAny = analyzeOnMatrix(matrix, cursor, scan, invocation, cancellation)
                }
            } finally {
                scan.flush()
            }
            if (scan.stopped) invocation?.outcome = PresolveInvocationOutcome.INTERRUPTED
            droppedAny
        }
    }

    private fun analyzeOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        scan: Scan,
        invocation: PresolveInvocation?,
        cancellation: ExecutionControl,
    ): Boolean {
        // Drain newly changed slot IDs into the pending normalization queue.
        if (!cursor.hasVisitedSlots || matrix.changeLog.hasPendingSlots(cursor)) {
            val touched = matrix.changeLog.drainSlotIds(cursor, matrix.slotCount) { matrix.isLive(it) }
            for (slot in touched) pendingNormalize.add(slot)
        }
        // Normalize pending slots incrementally (resuming if capped).
        var processed = 0
        while (processed < pendingNormalize.size) {
            if (!scan.track()) {
                compactPending(processed)
                return false
            }
            val slot = pendingNormalize[processed]
            slotNormals.remove(slot)
            if (matrix.isLive(slot)) {
                val norms = normalizeMatrixSlot(matrix, slot, scan, cancellation)
                if (norms == null) {
                    compactPending(processed)
                    return false
                }
                if (norms.isNotEmpty()) slotNormals.put(slot, norms)
            }
            processed++
        }
        pendingNormalize.clear()
        // Advance int-col cursor now that we are about to read current column ranges.
        matrix.changeLog.drainIntCols(cursor)

        val rows = ArrayList<Row>()
        var minimum = Int.MAX_VALUE
        slotNormals.forEach { slot, list ->
            if (!matrix.isLive(slot)) return@forEach
            for (normal in list) {
                rows.add(Row(slot, normal))
                if (normal.signature.size < minimum) minimum = normal.signature.size
            }
        }
        if (rows.isEmpty()) {
            allMatrixComplete = true
            matrix.syncCursor(cursor)
            return false
        }
        val candidates = rows.filter { it.droppable && it.width > minimum }
        if (candidates.isEmpty()) {
            allMatrixComplete = true
            matrix.syncCursor(cursor)
            return false
        }

        val ranges = matrix.columns.asColumnRanges()
        val byAnchor = HashMap<Int, MutableList<Row>>()
        val current = rows.mapTo(HashSet()) { it.signature }
        val changed = (current - previous) + (previous - current)
        version++
        for (signature in changed) {
            if (!scan.track()) return false
            anchorVersions.getOrPut(signature.columnAt(0)) { HashMap() }[signature.size] = version
        }
        previous = current
        for (row in rows.sortedBy { it.width }) {
            if (!scan.track()) return false
            byAnchor.getOrPut(row.anchor) { ArrayList() }.add(row)
        }
        val active = HashSet<Activity>()
        val activities = ArrayList<Pair<Row, Activity>>(candidates.size)
        for (candidate in candidates) {
            if (!scan.track(candidate.width)) return false
            val signature = candidate.signature
            val activity = Activity(signature, List(signature.size) { index ->
                val v = signature.columnAt(index)
                if (!ranges.isClosed(v)) null else if (signature.coefficientAt(index) >= 0L) {
                    ranges.max(v)
                } else {
                    ranges.min(v)
                }
            })
            active.add(activity)
            activities.add(candidate to activity)
        }
        val iterator = progress.iterator()
        while (iterator.hasNext()) {
            if (!scan.track()) return false
            val entry = iterator.next()
            if (entry.key !in active) {
                rememberedPairs -= entry.value.tested.size
                iterator.remove()
            }
        }

        val dropped = IntHashSet()
        for ((candidate, activity) in activities) {
            if (!scan.track(candidate.width)) break
            var stamp = 0L
            for (index in 0 until candidate.width) {
                val v = candidate.signature.columnAt(index)
                for ((width, changedAt) in anchorVersions[v].orEmpty()) {
                    if (!scan.track()) break
                    if (width < candidate.width) stamp = maxOf(stamp, changedAt)
                }
            }
            if (scan.stopped) break
            val state = progress.getOrPut(activity) { Progress() }
            if (state.version != stamp) {
                state.version = stamp
                state.variable = 0
                state.row = 0
                state.complete = false
            }
            if (state.complete) continue
            compare(candidate, ranges, byAnchor, state, dropped, scan, invocation)
            if (scan.stopped) break
        }
        allMatrixComplete = !scan.stopped
        if (dropped.isEmpty()) {
            if (!scan.stopped) matrix.syncCursor(cursor)
            return false
        }
        dropped.forEach { slot ->
            slotNormals.remove(slot)
            matrix.tombstone(slot, ExecutionControl.Never)
        }
        if (!scan.stopped) matrix.syncCursor(cursor)
        invocation?.outcome = PresolveInvocationOutcome.CHANGED
        return true
    }

    private fun compactPending(processed: Int) {
        if (processed <= 0) return
        val remaining = pendingNormalize.size - processed
        for (i in 0 until remaining) {
            pendingNormalize[i] = pendingNormalize[i + processed]
        }
        pendingNormalize.truncateTo(remaining)
    }

    private fun normalizeMatrixSlot(
        matrix: PresolveMatrix,
        slot: Int,
        scan: Scan,
        cancellation: ExecutionControl,
    ): List<Normal>? {
        val mRow = matrix.rowOrNull(slot)
        if (mRow != null) {
            PresolveMatrix.recordRowVisit(cancellation, 1L)
            if (mRow !is MatrixRow.LongRow || !mRow.isUnconditional || !mRow.isIntOnly ||
                mRow.excluded || mRow.lowerStrict || mRow.upperStrict ||
                mRow.lowerDivisor != BIG_ONE || mRow.upperDivisor != BIG_ONE ||
                mRow.size == 0 || mRow.size > SUBSET_WIDTH_CAP
            ) {
                return emptyList()
            }
            val singleSide = mRow.hasLower xor mRow.hasUpper
            val out = ArrayList<Normal>(if (singleSide) 1 else 2)
            if (mRow.hasUpper) {
                if (!scan.visit(1 + 4 * mRow.size)) return null
                normalizedLongRowSide(mRow, isUpper = true, droppable = singleSide)?.let(out::add)
            }
            if (mRow.hasLower) {
                if (!scan.visit(1 + 4 * mRow.size)) return null
                normalizedLongRowSide(mRow, isUpper = false, droppable = singleSide)?.let(out::add)
            }
            return out
        }
        val factor = matrix.factorOrNull(slot) ?: return emptyList()
        if (factor is Clause) return emptyList()
        val droppable = factor.linearForm is LinearForm.Conjunction && factor.linearRows.size == 1
        val out = ArrayList<Normal>()
        for (row in factor.impliedLinearRows) {
            if (row.size > SUBSET_WIDTH_CAP) continue
            if (!scan.visit(1 + 4 * row.size)) return null
            normalized(row, droppable)?.let(out::add)
        }
        return out
    }

    private fun normalizedLongRowSide(row: MatrixRow.LongRow, isUpper: Boolean, droppable: Boolean): Normal? {
        val bound = if (isUpper) row.upper else row.lower
        if (bound == Long.MIN_VALUE) return null
        for (k in 0 until row.size) {
            if (row.coeffs[k] == Long.MIN_VALUE) return null
        }
        val gcd = maxOf(1L, PresolveShared.gcdOf(row.coeffs))
        val sign = if (isUpper) 1L else -1L
        val cols = IntArray(row.size) { Term.intVar(row.refs[it]) }
        val coeffs = LongArray(row.size) { sign * (row.coeffs[it] / gcd) }
        return Normal(SparseLongRow.takeSorted(cols, coeffs, upper = (sign * bound).floorDiv(gcd)), droppable)
    }

    // Standalone list-based entry point retained for direct unit tests.
    fun removeDominated(
        problem: Problem,
        ranges: ColumnRanges,
        factors: List<Factor>,
        cancellation: ExecutionControl,
    ): List<Factor> {
        val budget = cancellation.presolveBudget()
        val lane = budget?.activeInvocation?.lane ?: PresolveLane.SOURCE
        var output = factors
        return budget.observe("subsume-subset", lane, {
            PresolveSizeStats(output.size, problem.numBoolVars, problem.numIntVars, reals = problem.numRealVars)
        }, null) { invocation ->
            val scan = Scan(cancellation, visitCap)
            invocation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
            if (problem.numIntVars == 0) return@observe factors
            try {
                output = if (scan.check()) analyze(ranges, factors, scan, invocation) else factors
            } finally {
                scan.flush()
            }
            if (scan.stopped) invocation?.outcome = PresolveInvocationOutcome.INTERRUPTED
            output
        }
    }

    private fun analyze(
        ranges: ColumnRanges,
        factors: List<Factor>,
        scan: Scan,
        invocation: PresolveInvocation?,
    ): List<Factor> {
        val rows = rows(factors, scan) ?: return factors
        val minimum = rows.minOfOrNull { it.width } ?: return factors
        val candidates = rows.filter { it.droppable && it.width > minimum }
        if (candidates.isEmpty()) return factors

        val byAnchor = HashMap<Int, MutableList<Row>>()
        val current = rows.mapTo(HashSet()) { it.signature }
        val changed = (current - previous) + (previous - current)
        version++
        for (signature in changed) {
            if (!scan.track()) return factors
            anchorVersions.getOrPut(signature.columnAt(0)) { HashMap() }[signature.size] = version
        }
        previous = current
        for (row in rows.sortedBy { it.width }) {
            if (!scan.track()) return factors
            byAnchor.getOrPut(row.anchor) { ArrayList() }.add(row)
        }
        val active = HashSet<Activity>()
        val activities = ArrayList<Pair<Row, Activity>>(candidates.size)
        for (candidate in candidates) {
            if (!scan.track(candidate.width)) return factors
            val signature = candidate.signature
            val activity = Activity(signature, List(signature.size) { index ->
                val v = signature.columnAt(index)
                if (!ranges.isClosed(v)) null else if (signature.coefficientAt(index) >= 0L) {
                    ranges.max(v)
                } else {
                    ranges.min(v)
                }
            })
            active.add(activity)
            activities.add(candidate to activity)
        }
        val iterator = progress.iterator()
        while (iterator.hasNext()) {
            if (!scan.track()) return factors
            val entry = iterator.next()
            if (entry.key !in active) {
                rememberedPairs -= entry.value.tested.size
                iterator.remove()
            }
        }

        val dropped = IntHashSet()
        for ((candidate, activity) in activities) {
            if (!scan.track(candidate.width)) break
            var stamp = 0L
            for (index in 0 until candidate.width) {
                val v = candidate.signature.columnAt(index)
                for ((width, changedAt) in anchorVersions[v].orEmpty()) {
                    if (!scan.track()) break
                    if (width < candidate.width) stamp = maxOf(stamp, changedAt)
                }
            }
            if (scan.stopped) break
            val state = progress.getOrPut(activity) { Progress() }
            if (state.version != stamp) {
                state.version = stamp
                state.variable = 0
                state.row = 0
                state.complete = false
            }
            if (state.complete) continue
            compare(candidate, ranges, byAnchor, state, dropped, scan, invocation)
            if (scan.stopped) break
        }
        if (dropped.isEmpty()) return factors
        invocation?.outcome = PresolveInvocationOutcome.CHANGED
        return factors.filterIndexed { i, _ -> i !in dropped }
    }

    private fun compare(
        candidate: Row,
        ranges: ColumnRanges,
        byAnchor: Map<Int, List<Row>>,
        state: Progress,
        dropped: IntHashSet,
        scan: Scan,
        invocation: PresolveInvocation?,
    ) {
        while (state.variable < candidate.width) {
            val anchor = candidate.signature.columnAt(state.variable)
            val possible = byAnchor[anchor].orEmpty()
            while (state.row < possible.size) {
                val dominator = possible[state.row]
                if (!scan.visit()) return
                if (dominator.width >= candidate.width) break
                if (!scan.visit(dominator.width)) return
                if (dominator.factor == candidate.factor || dominator.signature in state.tested) {
                    state.row++
                    continue
                }
                if (rememberedPairs >= SUBSET_PAIR_CAP) {
                    scan.stop()
                    return
                }
                if (!scan.visit(candidate.width)) return
                invocation?.outcome = PresolveInvocationOutcome.COMPLETE_MISS
                if (dominates(ranges, dominator, candidate)) {
                    dropped.add(candidate.factor)
                    state.complete = true
                    return
                }
                state.tested.add(dominator.signature)
                rememberedPairs++
                state.row++
            }
            state.variable++
            state.row = 0
        }
        state.complete = true
    }

    private fun rows(factors: List<Factor>, scan: Scan): List<Row>? {
        val call = ++calls
        val rows = ArrayList<Row>()
        var live = 0
        for ((i, factor) in factors.withIndex()) {
            if (!scan.track()) return null
            if (factor is Clause) continue
            val entry = normalized[factor] ?: normalize(factor, scan) ?: return null
            if (entry.call != call) live++
            entry.call = call
            for (normal in entry.rows) rows.add(Row(i, normal))
        }
        if (normalized.size > live) normalized.values.removeAll { it.call != call }
        return rows
    }

    private fun normalize(factor: Factor, scan: Scan): Normalized? {
        val droppable = factor.linearForm is LinearForm.Conjunction && factor.linearRows.size == 1
        val rows = ArrayList<Normal>()
        for (row in factor.impliedLinearRows) {
            if (row.size > SUBSET_WIDTH_CAP) continue
            if (!scan.visit(1 + 4 * row.size)) return null
            normalized(row, droppable)?.let(rows::add)
        }
        return Normalized(rows, 0L).also { normalized[factor] = it }
    }

    private fun normalized(row: LinearRow, droppable: Boolean): Normal? {
        if (!row.isIntegerOnly || !row.isLongUnconditional || row.bound == Long.MIN_VALUE ||
            (row.relation != LinearOp.LE && row.relation != LinearOp.GE) ||
            (0 until row.size).any { row.coeff(it) == Long.MIN_VALUE }
        ) return null
        val coefficients = LongArray(row.size) { row.coeff(it) }
        val gcd = maxOf(1L, PresolveShared.gcdOf(coefficients))
        val sign = if (row.relation == LinearOp.LE) 1L else -1L
        val terms = MutableIntLongMap()
        for (index in coefficients.indices) {
            val coefficient = coefficients[index]
            if (coefficient == 0L) continue
            val variable = Term.intVar(row.ref(index))
            if (terms.containsKey(variable)) return null
            terms.put(variable, sign * (coefficient / gcd))
        }
        if (terms.isEmpty()) return null
        return Normal(SparseLongRow.of(terms, upper = (sign * row.bound).floorDiv(gcd)), droppable)
    }

    // Strictly smaller supports make implication chains acyclic, including dropped dominators.
    private fun dominates(ranges: ColumnRanges, a: Row, b: Row): Boolean = try {
        dominationWithinBound(ranges, a, b)
    } catch (_: CheckedLongOverflowException) {
        false
    }

    private fun dominationWithinBound(ranges: ColumnRanges, a: Row, b: Row): Boolean {
        val narrower = a.signature
        val wider = b.signature
        var scale = 0L
        var widerIndex = 0
        for (index in 0 until narrower.size) {
            val variable = narrower.columnAt(index)
            while (widerIndex < wider.size && wider.columnAt(widerIndex) < variable) widerIndex++
            if (widerIndex == wider.size || wider.columnAt(widerIndex) != variable) return false
            val ca = narrower.coefficientAt(index)
            val cb = wider.coefficientAt(widerIndex++)
            if (cb % ca != 0L) return false
            val ratio = cb / ca
            if (ratio <= 0L || (scale != 0L && scale != ratio)) return false
            scale = ratio
        }
        var narrowerIndex = 0
        val extra = linearRowActivity(
            wider.size, 0L, maximum = true,
            coefficient = { index ->
                if (narrowerIndex < narrower.size && narrower.columnAt(narrowerIndex) == wider.columnAt(index)) {
                    narrowerIndex++
                    0L
                } else {
                    wider.coefficientAt(index)
                }
            },
            bound = { index, upper ->
                val v = wider.columnAt(index)
                if (!ranges.isClosed(v)) return false
                if (upper) ranges.max(v) else ranges.min(v)
            },
        ) { total, coefficient, endpoint ->
            addExact(total, mulExact(coefficient, endpoint))
        }
        return addExact(mulExact(scale, checkNotNull(narrower.upper)), extra) <= checkNotNull(wider.upper)
    }

    private class Scan(cancellation: ExecutionControl, private val visitCap: Int) {
        private val meter = ScanMeter(cancellation)
        private var visits = 0
        private var capped = false
        val stopped get() = capped || meter.stopped

        fun visit(entries: Int = 1): Boolean {
            if (stopped) return false
            if (entries > visitCap - visits) {
                capped = true
                return false
            }
            visits += entries
            return meter.visit(SUBSET_WORK_WEIGHT * entries)
        }

        fun track(entries: Int = 1): Boolean = !stopped && meter.visit(SUBSET_WORK_WEIGHT * entries)

        fun check(): Boolean = !stopped && meter.check()

        fun stop() {
            capped = true
        }

        fun flush() = meter.flush()
    }
}

private const val SUBSET_WIDTH_CAP = 128
private const val SUBSET_VISIT_CAP = 65_536
private const val SUBSET_PAIR_CAP = 65_536
private const val SUBSET_WORK_WEIGHT = 10L
