package com.eignex.klause.presolve

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.IntegerConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.impliedLinearRows
import com.eignex.klause.lp.IntervalBounds
import com.eignex.klause.lp.propagateRow
import com.eignex.klause.lp.rowRefuted
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.baked
import com.eignex.klause.propagation.freeBooleanProbeCandidates
import com.eignex.klause.propagation.sweepBooleanProbes
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.PollStride
import com.eignex.util.collections.DynamicBits
import com.eignex.util.collections.IntArrayDeque
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.toDouble
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

internal class ProbeResult(
    val changed: Boolean,
    val infeasible: Boolean,
    val interrupted: Boolean,
)

internal object Probing {

    // Interval/open-range probing directly on PresolveMatrix across Bool, Int, and Real columns.
    // Reads live MatrixRows, Clauses, and non-linear impliedLinearRows, tightening matrix.columns in place.
    fun probeIntervalOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        maxCandidates: Int,
        control: ExecutionControl = ExecutionControl.Never,
    ): ProbeResult {
        if (matrix.infeasible) return ProbeResult(changed = false, infeasible = true, interrupted = false)
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingBoolCols(cursor) &&
            !matrix.changeLog.hasPendingIntCols(cursor) &&
            !matrix.changeLog.hasPendingRealCols(cursor)
        ) {
            return ProbeResult(changed = false, infeasible = false, interrupted = false)
        }
        if (control()) return ProbeResult(changed = false, infeasible = false, interrupted = true)
        val probe = MatrixIntervalProbe(matrix, control)
        if (!probe.hasRows) {
            if (!probe.stopped) matrix.syncCursor(cursor)
            return ProbeResult(changed = false, infeasible = false, interrupted = probe.stopped)
        }
        if (!probe.propagateRoot() || !probe.probeAll(maxCandidates)) {
            matrix.markInfeasible()
            matrix.syncCursor(cursor)
            return ProbeResult(changed = true, infeasible = true, interrupted = false)
        }
        val changed = probe.commitToMatrix(matrix, control)
        if (!probe.stopped && !control()) matrix.syncCursor(cursor)
        return ProbeResult(
            changed = changed,
            infeasible = matrix.infeasible,
            interrupted = probe.stopped || control(),
        )
    }

    // Finite probing on PresolveMatrix: reuses the base BakedProblem when the matrix is unmodified,
    // runs pure matrix interval probing when no non-linear CP globals or domain holes require
    // propagators, and otherwise builds a budget-admitted local probe-only BakedProblem.
    fun probeFiniteOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        problem: BakedProblem,
        maxCandidates: Int,
        control: ExecutionControl = ExecutionControl.Never,
    ): ProbeResult {
        if (matrix.infeasible) return ProbeResult(changed = false, infeasible = true, interrupted = false)
        if (cursor.hasVisitedSlots &&
            !matrix.changeLog.hasPendingSlots(cursor) &&
            !matrix.changeLog.hasPendingBoolCols(cursor) &&
            !matrix.changeLog.hasPendingIntCols(cursor) &&
            !matrix.changeLog.hasPendingRealCols(cursor)
        ) {
            return ProbeResult(changed = false, infeasible = false, interrupted = false)
        }
        if (control()) return ProbeResult(changed = false, infeasible = false, interrupted = true)

        if (matrix.modified && !hasNonLinearCpFactor(matrix) && !hasIntDomainHoles(matrix)) {
            return probeIntervalOnMatrix(matrix, cursor, maxCandidates, control)
        }

        var changed = false
        val budget = control.presolveBudget()
        if (hasLiveUnfixedBool(matrix) && !control()) {
            val probeProblem = when (val view = buildLocalProbeProblem(problem, matrix, control)) {
                is LocalProbeView.Ready -> view.problem
                LocalProbeView.Refuted -> {
                    matrix.syncCursor(cursor)
                    return ProbeResult(changed = true, infeasible = true, interrupted = false)
                }
                LocalProbeView.Interrupted -> {
                    return ProbeResult(changed = false, infeasible = false, interrupted = true)
                }
            }
            val candidates = probeProblem.freeBooleanProbeCandidates(maxCandidates, control)
            if (candidates.isNotEmpty() && !control()) {
                val admitted = budget == null || budget.admitsRootConstruction(probeProblem, control)
                if (!admitted) {
                    budget.activeInvocation?.interrupted = true
                    return ProbeResult(changed = false, infeasible = false, interrupted = true)
                }
                val domains = probeProblem.rootIntDomains()
                var domainsChanged = false
                probeProblem.sweepBooleanProbes(candidates, control, { v, tryTrue ->
                    val failed = tryTrue is PropagationResult.Unsat
                    if (failed) {
                        if (matrix.pinBool(v, false, control)) changed = true
                    }
                    !failed
                }) { v, tryTrue, tryFalse ->
                    if (tryFalse is PropagationResult.Unsat) {
                        if (matrix.pinBool(v, true, control)) changed = true
                    } else {
                        domainsChanged = harvestCommonBounds(
                            tryTrue as PropagationResult.Implied,
                            tryFalse as PropagationResult.Implied,
                            probeProblem,
                            domains,
                        ) || domainsChanged
                    }
                }
                if (matrix.infeasible) {
                    matrix.syncCursor(cursor)
                    return ProbeResult(changed = true, infeasible = true, interrupted = false)
                }
                if (domainsChanged) {
                    for (v in domains.indices) {
                        if (matrix.restrictIntDomain(v, domains[v], control)) changed = true
                        if (matrix.infeasible) {
                            matrix.syncCursor(cursor)
                            return ProbeResult(changed = true, infeasible = true, interrupted = false)
                        }
                    }
                }
            }
        }
        if (matrix.numRealVars > 0 && !matrix.infeasible && !control()) {
            val realRes = probeIntervalOnMatrix(matrix, matrix.newCursor(), maxCandidates, control)
            if (realRes.infeasible) {
                matrix.syncCursor(cursor)
                return ProbeResult(changed = true, infeasible = true, interrupted = false)
            }
            if (realRes.changed) changed = true
            if (realRes.interrupted) {
                return ProbeResult(changed = changed, infeasible = false, interrupted = true)
            }
        }
        val interrupted = control()
        if (!interrupted) matrix.syncCursor(cursor)
        return ProbeResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    // Pins each free Boolean both ways and keeps only deductions that hold in every solution: a failed
    // literal (propagation is sound, so its conflict is a proof) forces the other polarity, and a bound
    // implied under both polarities holds as their union. Taking the tighter of the pair would discard the
    // weaker case's solutions. Binary implications are not kept. Unused and root-fixed Booleans are not
    // probed and no bound is re-applied, so the round engine reaches a fixpoint.
    // Savelsbergh, "Preprocessing and probing techniques for mixed integer programming problems",
    // ORSA J. Computing 6(4), 1994, https://doi.org/10.1287/ijoc.6.4.445
    fun probe(problem: BakedProblem, maxCandidates: Int, cancellation: ExecutionControl): PassDelta {
        val candidates = problem.freeBooleanProbeCandidates(maxCandidates, cancellation)
        if (candidates.isEmpty()) return PassDelta()
        val units = ArrayList<Factor>()
        val domains = problem.rootIntDomains()
        var domainsChanged = false
        problem.sweepBooleanProbes(candidates, cancellation, { v, tryTrue ->
            val failed = tryTrue is PropagationResult.Unsat
            if (failed) units.add(Clause(intArrayOf(Lit.make(v, false))))
            !failed
        }) { v, tryTrue, tryFalse ->
            if (tryFalse is PropagationResult.Unsat) {
                units.add(Clause(intArrayOf(Lit.make(v, true))))
            } else {
                domainsChanged = harvestCommonBounds(
                    tryTrue as PropagationResult.Implied,
                    tryFalse as PropagationResult.Implied,
                    problem,
                    domains,
                ) || domainsChanged
            }
        }

        if (units.isEmpty() && !domainsChanged) return PassDelta()
        return PassDelta(addedFactors = units, domains = if (domainsChanged) domains else null)
    }

    // Propagates only the individually implied rows by interval reasoning over declared ranges, so an open
    // side never gains a value it lacks; a reified row propagates both ways, and a Boolean is a 0/1 column.
    // Ignoring factors that declare no rows weakens propagation but never invents a conflict. The root
    // fixpoint is kept, then each free Boolean is probed with the same harvest as [probe]. Stopping early
    // keeps whatever was proved.
    fun probeSource(problem: Problem, maxCandidates: Int, cancellation: ExecutionControl): SourceDelta {
        if (cancellation()) return SourceDelta()
        val probe = OpenRangeProbe(problem, cancellation)
        if (!probe.hasRows) return SourceDelta()
        if (!probe.propagateRoot() || !probe.probeAll(maxCandidates)) return SourceDelta(infeasible = true)
        return probe.delta()
    }

    // Every solution lies under `v = true` or `v = false`, so the union of the two ranges is valid.
    private fun harvestCommonBounds(
        whenTrue: PropagationResult.Implied,
        whenFalse: PropagationResult.Implied,
        problem: Problem,
        domains: Array<IntDomain>,
    ): Boolean {
        var changed = false
        for (i in 0 until problem.numIntVars) {
            val d = domains[i]
            val loTrue = impliedMin(whenTrue, i)
            val loFalse = impliedMin(whenFalse, i)
            if (loTrue != null && loFalse != null) {
                val common = minOf(loTrue, loFalse)
                if (common > d.min) {
                    domains[i] = domains[i].withMinAtLeast(common)
                    changed = true
                }
            }
            val hiTrue = impliedMax(whenTrue, i)
            val hiFalse = impliedMax(whenFalse, i)
            if (hiTrue != null && hiFalse != null) {
                val common = maxOf(hiTrue, hiFalse)
                if (common < domains[i].max) {
                    domains[i] = domains[i].withMaxAtMost(common)
                    changed = true
                }
            }
        }
        return changed
    }

    private fun impliedMin(implied: PropagationResult.Implied, i: Int): Long? =
        implied.intValueOrNull(i) ?: implied.intMinOrNullCompat(i)

    private fun impliedMax(implied: PropagationResult.Implied, i: Int): Long? =
        implied.intValueOrNull(i) ?: implied.intMaxOrNullCompat(i)
}

internal sealed interface LocalProbeView {
    class Ready(val problem: BakedProblem) : LocalProbeView
    data object Refuted : LocalProbeView
    data object Interrupted : LocalProbeView
}

internal fun hasLiveUnfixedBool(matrix: PresolveMatrix): Boolean {
    for (b in 0 until matrix.numBoolVars) {
        if (!matrix.columns.isBoolPinned(b) && matrix.occurrences.boolDegree(b) > 0) return true
    }
    return false
}

internal fun hasNonLinearCpFactor(matrix: PresolveMatrix): Boolean {
    for (slot in 0 until matrix.slotCount) {
        val f = matrix.factorOrNull(slot) ?: continue
        if (f !is Clause) return true
    }
    return false
}

internal fun hasIntDomainHoles(matrix: PresolveMatrix): Boolean {
    for (v in 0 until matrix.numIntVars) {
        if (matrix.columns.intDomainOrNull(v) != null) return true
    }
    return false
}

internal fun buildLocalProbeProblem(
    base: BakedProblem,
    matrix: PresolveMatrix,
    control: ExecutionControl,
): LocalProbeView {
    if (!matrix.modified) return LocalProbeView.Ready(base)
    val snapshot = PresolveMatrixCodec.materialize(matrix, control) ?: return LocalProbeView.Interrupted
    val budget = control.presolveBudget()
    if (budget != null && !budget.admitsRootConstruction(snapshot, control)) {
        budget.activeInvocation?.interrupted = true
        return LocalProbeView.Interrupted
    }
    val domains = Array(matrix.numIntVars) { v ->
        matrix.columns.closedIntDomainOrNull(v) ?: base.rootIntDomain(v)
    }
    val local = PresolveShared.rebuildProblem(
        problem = base,
        factors = snapshot.factors.asList(),
        intDomains = domains,
        bakeConfig = BakeConfig.NONE,
        numBoolVars = matrix.numBoolVars,
        seedDeductions = matrix.columns.boolFixings(),
        cancellation = control,
        realLower = snapshot.realLower,
        realUpper = snapshot.realUpper,
    )
    if (local.baked is PropagationResult.Unsat) {
        matrix.markInfeasible()
        return LocalProbeView.Refuted
    }
    return LocalProbeView.Ready(local)
}

// Columns are the model's integers followed by one 0/1 column per Boolean; a half-row is
// `Σ (sign·coeffs(k))·cols(k) ≤ sign·bound`, active unconditionally or only while its guard column holds
// `guardValue`.
@Suppress("TooManyFunctions")
private class OpenRangeProbe(private val problem: Problem,
    private val cancellation: ExecutionControl) : IntervalBounds {
    private val numInts = problem.numIntVars
    private val numCols = numInts + problem.numBoolVars
    private val lo = LongArray(numCols)
    private val hi = LongArray(numCols)
    private val loOpen = BooleanArray(numCols)
    private val hiOpen = BooleanArray(numCols)

    private val rowCoeffs = ArrayList<LongArray>()
    private val rowCols = ArrayList<IntArray>()
    private val rowBound = LongArrayList()
    private val rowSign = LongArrayList()
    private val rowGuard = IntArrayList()
    private val rowGuardValue = LongArrayList()
    private val rowClauses = ArrayList<Clause?>()
    private var incidenceStart = IntArray(0)
    private var incidence = IntArray(0)
    private var prepared = false

    // Each entry packs `(col shl 2) | (wasOpen shl 1) | side`, side 0 for the lower bound; the value is the
    // bound the entry replaced.
    private val trail = IntArrayList()
    private val trailValue = LongArrayList()
    private val queue = IntArrayDeque()
    private val queued = BooleanArray(numCols)
    private val poll = PollStride()
    private val meter = cancellation.accounting
    private var stopped = false

    private var conflict = false
    override val crossed: Boolean get() = conflict

    val hasRows: Boolean get() = prepared && rowCols.isNotEmpty()

    init {
        prepare()
    }

    private fun visit(): Boolean {
        if (stopped) return false
        meter?.charge(PROBE_SOURCE_WORK_WEIGHT)
        if (poll.due(PROBE_SOURCE_WORK_WEIGHT)) checkStop()
        return !stopped
    }

    private fun checkStop(): Boolean {
        if (!stopped && cancellation()) stopped = true
        return stopped
    }

    private fun prepare() {
        val bounds = problem.intBounds
        for (v in 0 until numInts) {
            if (!visit()) return
            loOpen[v] = bounds.isOpenLower(v)
            hiOpen[v] = bounds.isOpenUpper(v)
            if (!loOpen[v]) lo[v] = bounds.lower(v)
            if (!hiOpen[v]) hi[v] = bounds.upper(v)
        }
        for (v in numInts until numCols) {
            if (!visit()) return
            hi[v] = 1L
        }
        for (factor in problem.factors) {
            if (!visit()) return
            for (row in factor.impliedLinearRows) {
                if (!visit()) return
                compile(row)
            }
        }
        val counts = IntArray(numCols + 1)
        if (!forEachIncidence { col, _ -> counts[col + 1]++ }) return
        for (c in 0 until numCols) {
            if (!visit()) return
            counts[c + 1] += counts[c]
        }
        incidenceStart = counts.copyOf()
        incidence = IntArray(counts[numCols])
        prepared = forEachIncidence { col, row -> incidence[counts[col]++] = row }
    }

    private inline fun forEachIncidence(action: (col: Int, row: Int) -> Unit): Boolean {
        for (h in rowCols.indices) {
            if (!visit()) return false
            for (col in rowCols[h]) {
                if (!visit()) return false
                action(col, h)
            }
            val guard = rowGuard[h]
            if (guard >= 0) {
                if (!visit()) return false
                action(guard, h)
            }
        }
        return true
    }

    // Literal terms become 0/1 columns: a negative literal `c·¬b` is `c − c·b`, so its constant moves to
    // the right-hand side. A row past 64 bits, over reals, or with wide constants is left out.
    private fun compile(row: LinearRow) {
        val constants = row.constants as? IntegerConstants ?: return
        val cols = IntArray(row.size)
        val coeffs = LongArray(row.size)
        var shift = 0L
        try {
            for (k in 0 until row.size) {
                if (!visit()) return
                val ref = row.ref(k)
                val c = constants.coeff(k)
                when {
                    Term.isInt(ref) -> {
                        cols[k] = Term.intVar(ref)
                        coeffs[k] = c
                    }

                    Term.isBool(ref) -> {
                        val literal = Term.lit(ref)
                        cols[k] = numInts + Lit.variable(literal)
                        if (Lit.isPositive(literal)) {
                            coeffs[k] = c
                        } else {
                            coeffs[k] = subExact(0L, c)
                            shift = addExact(shift, c)
                        }
                    }

                    else -> return
                }
            }
            val bound = subExact(constants.bound, shift)
            val guard = if (row.activator == LinearRow.ALWAYS) -1 else numInts + row.activator
            addRow(coeffs, cols, row.relation, bound, guard, row as? Clause)
        } catch (_: CheckedLongOverflowException) {
            return
        }
    }

    private fun addRow(
        coeffs: LongArray,
        cols: IntArray,
        relation: LinearOp,
        bound: Long,
        guard: Int,
        clause: Clause?,
    ) {
        fun half(rhs: Long, sign: Long, guardValue: Long) {
            rowCoeffs.add(coeffs)
            rowCols.add(cols)
            rowBound.add(rhs)
            rowSign.add(sign)
            rowGuard.add(guard)
            rowGuardValue.add(guardValue)
            rowClauses.add(clause)
        }
        if (relation == LinearOp.LE || relation == LinearOp.EQ) half(bound, 1L, 1L)
        if (relation == LinearOp.GE || relation == LinearOp.EQ) half(bound, -1L, 1L)
        if (guard < 0) return
        // The complement of an integer `≤ b` is `≥ b + 1`, and of `≥ b` is `≤ b − 1`.
        when (relation) {
            LinearOp.LE -> half(addExact(bound, 1L), -1L, 0L)

            LinearOp.GE -> half(subExact(bound, 1L), 1L, 0L)

            LinearOp.NE -> {
                half(bound, 1L, 0L)
                half(bound, -1L, 0L)
            }

            LinearOp.EQ -> Unit
        }
    }

    override fun loOpen(i: Int) = loOpen[i]
    override fun hiOpen(i: Int) = hiOpen[i]
    override fun loVal(i: Int) = lo[i]
    override fun hiVal(i: Int) = hi[i]

    override fun setLo(i: Int, v: Long) {
        if (!loOpen[i] && v <= lo[i]) return
        if (!hiOpen[i] && v > hi[i]) {
            conflict = true
            return
        }
        trail.add((i shl 2) or (if (loOpen[i]) 2 else 0))
        trailValue.add(lo[i])
        lo[i] = v
        loOpen[i] = false
        enqueue(i)
    }

    override fun setHi(i: Int, v: Long) {
        if (!hiOpen[i] && v >= hi[i]) return
        if (!loOpen[i] && v < lo[i]) {
            conflict = true
            return
        }
        trail.add((i shl 2) or (if (hiOpen[i]) 2 else 0) or 1)
        trailValue.add(hi[i])
        hi[i] = v
        hiOpen[i] = false
        enqueue(i)
    }

    private fun enqueue(col: Int) {
        if (queued[col]) return
        queued[col] = true
        queue.addLast(col)
    }

    private fun fixed(col: Int): Boolean = !loOpen[col] && !hiOpen[col] && lo[col] == hi[col]

    // Retraction must finish even after cancellation so no hypothetical bound reaches the root delta.
    private fun undoTo(mark: Int) {
        while (trail.size > mark) {
            val last = trail.size - 1
            val entry = trail[last]
            val col = entry ushr 2
            val wasOpen = (entry and 2) != 0
            if ((entry and 1) == 0) {
                lo[col] = trailValue[last]
                loOpen[col] = wasOpen
            } else {
                hi[col] = trailValue[last]
                hiOpen[col] = wasOpen
            }
            trail.truncateTo(last)
            trailValue.truncateTo(last)
        }
        while (queue.isNotEmpty()) queued[queue.removeFirst()] = false
        conflict = false
    }

    private fun process(h: Int) {
        if (!visit()) return
        if (rowClauses[h] != null) {
            propagateClause(rowCoeffs[h], rowCols[h])
            return
        }
        val cols = rowCols[h]
        val guard = rowGuard[h]
        val coeffs = rowCoeffs[h]
        val bound = rowBound[h]
        val sign = rowSign[h]
        if (guard >= 0 && !fixed(guard)) {
            if (rowRefuted(coeffs, cols, bound, sign, this, ::visit)) {
                if (rowGuardValue[h] == 1L) setHi(guard, 0L) else setLo(guard, 1L)
            }
        } else if (guard < 0 || lo[guard] == rowGuardValue[h]) {
            // A row with no column left has nothing to narrow, so only the refutation can fire.
            if (cols.isEmpty()) {
                if (rowRefuted(coeffs, cols, bound, sign, this, ::visit)) conflict = true
            } else {
                propagateRow(coeffs, cols, bound, sign, this, ::visit)
            }
        }
    }

    private fun propagateClause(coefficients: LongArray, columns: IntArray) {
        var unassigned = -1
        for (index in columns.indices) {
            if (!visit()) return
            val column = columns[index]
            if (lo[column] == hi[column]) {
                if ((lo[column] == 1L) == (coefficients[index] > 0L)) return
            } else {
                if (unassigned >= 0) return
                unassigned = index
            }
        }
        if (unassigned < 0) {
            conflict = true
        } else if (coefficients[unassigned] > 0L) {
            setLo(columns[unassigned], 1L)
        } else {
            setHi(columns[unassigned], 0L)
        }
    }

    // Run queued columns to a fixpoint; false on a conflict. Interval reasoning over a cycle of rows can
    // creep a bound inward one unit per visit, so each fixpoint is capped at a few visits per row; stopping
    // there, or on a spent budget, leaves the bounds derived so far, every one of them implied.
    private fun propagate(): Boolean {
        var visits = 0L
        val cap = PROBE_SOURCE_VISITS_PER_ROW * (1L + rowCols.size)
        while (!crossed && !stopped && queue.isNotEmpty()) {
            val col = queue.removeFirst()
            queued[col] = false
            for (k in incidenceStart[col] until incidenceStart[col + 1]) {
                if (!visit()) break
                visits++
                if (visits > cap) {
                    stopped = true
                    break
                }
                process(incidence[k])
                if (crossed || stopped) break
            }
        }
        while (queue.isNotEmpty()) queued[queue.removeFirst()] = false
        return !crossed
    }

    fun propagateRoot(): Boolean {
        for (h in rowCols.indices) {
            if (checkStop()) break
            process(h)
            if (crossed) return false
        }
        return propagate()
    }

    // Per-probe scratch: the columns the `true` branch touched, stamped by probe, and their bounds there.
    private val stamp = IntArray(numCols)
    private val slot = IntArray(numCols)
    private var probeId = 0
    private val touchedLo = LongArrayList()
    private val touchedHi = LongArrayList()
    private val touchedLoOpen = DynamicBits()
    private val touchedHiOpen = DynamicBits()
    private val pending = IntArrayList()
    private val pendingValue = LongArrayList()

    // Probe up to `maxCandidates` free Booleans; false when the model is refuted.
    fun probeAll(maxCandidates: Int): Boolean {
        if (checkStop()) return true
        var probed = 0
        var b = 0
        while (b < problem.numBoolVars && probed < maxCandidates && !stopped) {
            if (checkStop() || !visit()) break
            val col = numInts + b++
            if (fixed(col) || incidenceStart[col] == incidenceStart[col + 1]) continue
            probed++
            if (!probe(col)) return false
            checkStop()
        }
        return true
    }

    @Suppress("ReturnCount")
    private fun probe(col: Int): Boolean {
        val mark = trail.size
        setLo(col, 1L)
        val trueHolds = propagate()
        if (trueHolds && !stopped) recordTouched(mark)
        undoTo(mark)
        if (checkStop()) return true
        setHi(col, 0L)
        val falseHolds = propagate()
        if (trueHolds && falseHolds && !stopped) collectCommon(mark)
        undoTo(mark)
        if (checkStop()) return true
        when {
            !trueHolds && !falseHolds -> return false
            !trueHolds -> setHi(col, 0L)
            !falseHolds -> setLo(col, 1L)
            else -> applyPending()
        }
        return !crossed && propagate()
    }

    private fun applyPending() {
        for (k in 0 until pending.size) {
            if (!visit()) return
            val entry = pending[k]
            if ((entry and 1) == 0) setLo(entry ushr 1, pendingValue[k]) else setHi(entry ushr 1, pendingValue[k])
        }
    }

    private fun recordTouched(mark: Int) {
        probeId++
        touchedLo.clear()
        touchedHi.clear()
        touchedLoOpen.reset()
        touchedHiOpen.reset()
        for (k in mark until trail.size) {
            if (!visit()) return
            val col = trail[k] ushr 2
            if (stamp[col] == probeId) continue
            stamp[col] = probeId
            slot[col] = touchedLo.size
            touchedLo.add(lo[col])
            touchedHi.add(hi[col])
            touchedLoOpen.add(loOpen[col])
            touchedHiOpen.add(hiOpen[col])
        }
    }

    // A column narrowed under both polarities is narrowed in every solution, to the union of the two.
    // Read off the `false` branch's trail before it is undone; applied once the root is restored.
    private fun collectCommon(mark: Int) {
        pending.clear()
        pendingValue.clear()
        for (k in mark until trail.size) {
            if (!visit()) return
            val entry = trail[k]
            val col = entry ushr 2
            if (stamp[col] != probeId) continue
            val s = slot[col]
            if ((entry and 1) == 0) {
                if (!touchedLoOpen[s] && !loOpen[col]) {
                    pending.add(col shl 1)
                    pendingValue.add(minOf(touchedLo[s], lo[col]))
                }
            } else if (!touchedHiOpen[s] && !hiOpen[col]) {
                pending.add((col shl 1) or 1)
                pendingValue.add(maxOf(touchedHi[s], hi[col]))
            }
        }
    }

    fun delta(): SourceDelta {
        val present = IntHashSet()
        for (f in problem.factors) if (f is Clause && f.literals.size == 1) present.add(f.literals[0])
        val units = ArrayList<Factor>()
        for (b in 0 until problem.numBoolVars) {
            val col = numInts + b
            if (!fixed(col)) continue
            val literal = Lit.make(b, lo[col] == 1L)
            if (literal !in present) units.add(Clause(intArrayOf(literal)))
        }
        val tightening = problem.intBounds.tightening()
        for (v in 0 until numInts) {
            if (!loOpen[v]) tightening.atLeast(v, lo[v])
            if (!hiOpen[v]) tightening.atMost(v, hi[v])
        }
        return SourceDelta(addedFactors = units, bounds = tightening.build())
    }
}

// Work units per row term visited, scaled like the other source passes.
private const val PROBE_SOURCE_WORK_WEIGHT = 10L

// Row visits one fixpoint may spend, per row of the model.
private const val PROBE_SOURCE_VISITS_PER_ROW = 8L

private const val PROBE_SAFE_INT_DOUBLE = 4.5e15
private const val PROBE_HIGHAM_U = 1.2e-16
private const val PROBE_REAL_MIN_ABS = 1e-9
private const val PROBE_REAL_MIN_REL = 1e-6

// Matrix-backed interval probe covering Bool, Int (open or closed), and Real columns in one trail.
// Discrete exact rows use Long interval arithmetic; real or tolerance-relaxed rows use pure outward
// binary64 arithmetic under the matrix's tolerance without ever reverting to exact arithmetic.
@Suppress("TooManyFunctions")
private class MatrixIntervalProbe(
    private val matrix: PresolveMatrix,
    private val cancellation: ExecutionControl,
) : IntervalBounds {
    private val cols = matrix.columns
    private val numInts = matrix.numIntVars
    private val numBools = matrix.numBoolVars
    private val numReals = matrix.numRealVars
    private val numDiscrete = numInts + numBools
    private val numAllCols = numDiscrete + numReals

    private val lo = LongArray(numDiscrete)
    private val hi = LongArray(numDiscrete)
    private val loOpen = BooleanArray(numDiscrete)
    private val hiOpen = BooleanArray(numDiscrete)
    private val realLo = DoubleArray(numReals)
    private val realHi = DoubleArray(numReals)

    // Entry kind: 0 = exact Long half-row, 1 = clause, 2 = float Double half-row.
    private val entryKind = IntArrayList()
    private val entryIdx = IntArrayList()

    // Exact Long half-rows.
    private val rowCoeffs = ArrayList<LongArray>()
    private val rowCols = ArrayList<IntArray>()
    private val rowBound = LongArrayList()
    private val rowSign = LongArrayList()
    private val rowGuard = IntArrayList()
    private val rowGuardValue = LongArrayList()

    // Clause entries (using discrete col indices numInts + b, and sign +1/-1).
    private val clauseCols = ArrayList<IntArray>()
    private val clausePos = ArrayList<BooleanArray>()

    // Float Double half-rows: sum_k (fSign * fCoeffs[k]) * x[fCols[k]] <= fSign * fBound.
    // Column index in fCols: 0 until numInts -> Int, numInts until numDiscrete -> Bool,
    // numDiscrete until numAllCols -> Real (offset by numDiscrete).
    private val floatCoeffs = ArrayList<DoubleArray>()
    private val floatCols = ArrayList<IntArray>()
    private val floatBound = ArrayList<Double>()
    private val floatSign = ArrayList<Double>()
    private val floatScale = ArrayList<Double>()
    private val floatGuard = IntArrayList()
    private val floatGuardValue = LongArrayList()
    private val floatRelaxed = DynamicBits()

    private var incidenceStart = IntArray(0)
    private var incidence = IntArray(0)
    private var prepared = false

    private val trail = IntArrayList()
    private val trailValue = LongArrayList()
    private val realTrail = IntArrayList()
    private val realTrailValue = ArrayList<Double>()
    private val queue = IntArrayDeque()
    private val queued = BooleanArray(numAllCols)
    private val poll = PollStride()
    private val meter = cancellation.accounting
    var stopped = false
        private set

    private var conflict = false
    override val crossed: Boolean get() = conflict

    val hasRows: Boolean get() = prepared && entryKind.size > 0

    init {
        prepare()
    }

    private fun visit(): Boolean {
        if (stopped) return false
        meter?.charge(PROBE_SOURCE_WORK_WEIGHT)
        if (poll.due(PROBE_SOURCE_WORK_WEIGHT)) checkStop()
        return !stopped
    }

    private fun checkStop(): Boolean {
        if (!stopped && cancellation()) stopped = true
        return stopped
    }

    private fun prepare() {
        for (v in 0 until numInts) {
            if (!visit()) return
            loOpen[v] = !cols.hasIntLower(v)
            hiOpen[v] = !cols.hasIntUpper(v)
            if (!loOpen[v]) lo[v] = cols.intLower(v)
            if (!hiOpen[v]) hi[v] = cols.intUpper(v)
        }
        for (b in 0 until numBools) {
            if (!visit()) return
            val c = numInts + b
            when (cols.boolValueOrNull(b)) {
                true -> {
                    lo[c] = 1L
                    hi[c] = 1L
                }
                false -> {
                    lo[c] = 0L
                    hi[c] = 0L
                }
                null -> {
                    lo[c] = 0L
                    hi[c] = 1L
                }
            }
        }
        for (r in 0 until numReals) {
            if (!visit()) return
            realLo[r] = cols.realLower(r)
            realHi[r] = cols.realUpper(r)
        }

        for (slot in 0 until matrix.slotCount) {
            if (!visit()) return
            if (!matrix.isLive(slot)) continue
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                PresolveMatrix.recordRowVisit(cancellation, 1L)
                compileMatrixRow(row)
                continue
            }
            val factor = matrix.factorOrNull(slot) ?: continue
            if (factor is Clause) {
                compileClause(factor)
            } else {
                for (implied in factor.impliedLinearRows) {
                    if (!visit()) return
                    compileImpliedLinearRow(implied)
                }
            }
        }

        val counts = IntArray(numAllCols + 1)
        if (!forEachIncidence { col, _ -> counts[col + 1]++ }) return
        for (c in 0 until numAllCols) {
            if (!visit()) return
            counts[c + 1] += counts[c]
        }
        incidenceStart = counts.copyOf()
        incidence = IntArray(counts[numAllCols])
        prepared = forEachIncidence { col, entry -> incidence[counts[col]++] = entry }
    }

    private inline fun forEachIncidence(action: (col: Int, entry: Int) -> Unit): Boolean {
        for (e in 0 until entryKind.size) {
            if (!visit()) return false
            val idx = entryIdx[e]
            when (entryKind[e]) {
                0 -> {
                    for (col in rowCols[idx]) {
                        if (!visit()) return false
                        action(col, e)
                    }
                    val g = rowGuard[idx]
                    if (g >= 0) {
                        if (!visit()) return false
                        action(g, e)
                    }
                }
                1 -> {
                    for (col in clauseCols[idx]) {
                        if (!visit()) return false
                        action(col, e)
                    }
                }
                else -> {
                    for (col in floatCols[idx]) {
                        if (!visit()) return false
                        action(col, e)
                    }
                    val g = floatGuard[idx]
                    if (g >= 0) {
                        if (!visit()) return false
                        action(g, e)
                    }
                }
            }
        }
        return true
    }

    private fun compileClause(clause: Clause) {
        if (clause.tautological) return
        val lits = clause.literals
        val cCols = IntArray(lits.size)
        val cPos = BooleanArray(lits.size)
        for (k in lits.indices) {
            if (!visit()) return
            val v = Lit.variable(lits[k])
            if (v >= numBools) return
            cCols[k] = numInts + v
            cPos[k] = Lit.isPositive(lits[k])
        }
        val idx = clauseCols.size
        clauseCols.add(cCols)
        clausePos.add(cPos)
        entryKind.add(1)
        entryIdx.add(idx)
    }

    private fun compileMatrixRow(row: MatrixRow) {
        val relaxed = cols.semantics.relaxesRows(row.realCount)
        if (!relaxed && row is MatrixRow.LongRow && !row.hasReals &&
            !row.lowerStrict && !row.upperStrict && row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE
        ) {
            val rCols = IntArray(row.size) { k ->
                val ref = row.refs[k]
                if (Term.isBool(ref)) numInts + Lit.variable(Term.lit(ref)) else Term.intVar(ref)
            }
            val guard = if (row.isUnconditional) -1 else numInts + row.activator
            if (row.excluded) {
                if (guard >= 0) {
                    addLongHalf(row.coeffs, rCols, row.lower, 1L, guard, 0L)
                    addLongHalf(row.coeffs, rCols, row.lower, -1L, guard, 0L)
                }
                return
            }
            if (row.hasUpper) addLongHalf(row.coeffs, rCols, row.upper, 1L, guard, 1L)
            if (row.hasLower) addLongHalf(row.coeffs, rCols, row.lower, -1L, guard, 1L)
            if (guard >= 0) {
                try {
                    if (row.hasUpper && !row.hasLower) {
                        addLongHalf(row.coeffs, rCols, addExact(row.upper, 1L), -1L, guard, 0L)
                    } else if (row.hasLower && !row.hasUpper) {
                        addLongHalf(row.coeffs, rCols, subExact(row.lower, 1L), 1L, guard, 0L)
                    }
                } catch (_: CheckedLongOverflowException) {
                    // Complement side overflows Long; keep active side only.
                }
            }
            return
        }
        if (row.excluded) return
        if (!row.hasReals && !relaxed) return
        val fCols = IntArray(row.size)
        val fCoeffs = DoubleArray(row.size)
        val loBound: Double
        val hiBound: Double
        val lowerDivScale: Double
        val upperDivScale: Double
        when (row) {
            is MatrixRow.DoubleRow -> {
                for (k in 0 until row.size) {
                    fCols[k] = taggedToAllCol(row.refs[k])
                    fCoeffs[k] = row.coeffs[k]
                }
                loBound = row.lower
                hiBound = row.upper
                lowerDivScale = 1.0
                upperDivScale = 1.0
            }
            is MatrixRow.LongRow -> {
                for (k in 0 until row.size) {
                    fCols[k] = taggedToAllCol(row.refs[k])
                    val d = row.coeffs[k].toDouble()
                    if (!d.isFinite()) return
                    fCoeffs[k] = d
                }
                loBound = if (row.hasLower) row.lower.toDouble() else Double.NEGATIVE_INFINITY
                hiBound = if (row.hasUpper) row.upper.toDouble() else Double.POSITIVE_INFINITY
                lowerDivScale = row.lowerDivisor.toDouble()
                upperDivScale = row.upperDivisor.toDouble()
            }
            is MatrixRow.WideRow -> {
                for (k in 0 until row.size) {
                    fCols[k] = taggedToAllCol(row.refs[k])
                    val d = row.coeffs[k].toDouble()
                    if (!d.isFinite()) return
                    fCoeffs[k] = d
                }
                loBound = row.lower?.toDouble() ?: Double.NEGATIVE_INFINITY
                hiBound = row.upper?.toDouble() ?: Double.POSITIVE_INFINITY
                lowerDivScale = row.lowerDivisor.toDouble()
                upperDivScale = row.upperDivisor.toDouble()
            }
        }
        if (!lowerDivScale.isFinite() || lowerDivScale <= 0.0 || !upperDivScale.isFinite() || upperDivScale <= 0.0) {
            return
        }
        var maxAbsCoeff = 0.0
        for (k in fCoeffs.indices) {
            val ac = abs(fCoeffs[k])
            if (!ac.isFinite() || ac == 0.0) return
            if (ac > maxAbsCoeff) maxAbsCoeff = ac
        }
        val equilScale = maxOf(1.0, 2.0 * maxAbsCoeff)
        val effLowerScale = maxOf(lowerDivScale, equilScale)
        val effUpperScale = maxOf(upperDivScale, equilScale)
        if (!effLowerScale.isFinite() || !effUpperScale.isFinite()) return
        val guard = if (row.isUnconditional) -1 else numInts + row.activator
        if (hiBound.isFinite()) addFloatHalf(fCoeffs, fCols, hiBound, 1.0, effUpperScale, guard, 1L, relaxed)
        if (loBound.isFinite()) addFloatHalf(fCoeffs, fCols, loBound, -1.0, effLowerScale, guard, 1L, relaxed)
        if (guard >= 0 && !row.lowerStrict && !row.upperStrict) {
            if (hiBound.isFinite() && !loBound.isFinite()) {
                addFloatHalf(fCoeffs, fCols, hiBound, -1.0, effUpperScale, guard, 0L, relaxed)
            } else if (loBound.isFinite() && !hiBound.isFinite()) {
                addFloatHalf(fCoeffs, fCols, loBound, 1.0, effLowerScale, guard, 0L, relaxed)
            }
        }
    }

    private fun taggedToAllCol(ref: Int): Int = when {
        Term.isInt(ref) -> Term.intVar(ref)
        Term.isBool(ref) -> numInts + Lit.variable(Term.lit(ref))
        else -> numDiscrete + Term.realVar(ref)
    }

    private fun compileImpliedLinearRow(row: LinearRow) {
        if (cols.semantics.relaxesRows(0)) return
        val constants = row.constants as? IntegerConstants ?: return
        val rCols = IntArray(row.size)
        val rCoeffs = LongArray(row.size)
        var shift = 0L
        try {
            for (k in 0 until row.size) {
                if (!visit()) return
                val ref = row.ref(k)
                val c = constants.coeff(k)
                when {
                    Term.isInt(ref) -> {
                        rCols[k] = Term.intVar(ref)
                        rCoeffs[k] = c
                    }
                    Term.isBool(ref) -> {
                        val lit = Term.lit(ref)
                        rCols[k] = numInts + Lit.variable(lit)
                        if (Lit.isPositive(lit)) {
                            rCoeffs[k] = c
                        } else {
                            rCoeffs[k] = subExact(0L, c)
                            shift = addExact(shift, c)
                        }
                    }
                    else -> return
                }
            }
            val bound = subExact(constants.bound, shift)
            val guard = if (row.activator == LinearRow.ALWAYS) -1 else numInts + row.activator
            if (row.relation == LinearOp.LE || row.relation == LinearOp.EQ) {
                addLongHalf(rCoeffs, rCols, bound, 1L, guard, 1L)
            }
            if (row.relation == LinearOp.GE || row.relation == LinearOp.EQ) {
                addLongHalf(rCoeffs, rCols, bound, -1L, guard, 1L)
            }
            if (guard >= 0) {
                when (row.relation) {
                    LinearOp.LE -> addLongHalf(rCoeffs, rCols, addExact(bound, 1L), -1L, guard, 0L)
                    LinearOp.GE -> addLongHalf(rCoeffs, rCols, subExact(bound, 1L), 1L, guard, 0L)
                    LinearOp.NE -> {
                        addLongHalf(rCoeffs, rCols, bound, 1L, guard, 0L)
                        addLongHalf(rCoeffs, rCols, bound, -1L, guard, 0L)
                    }
                    LinearOp.EQ -> Unit
                }
            }
        } catch (_: CheckedLongOverflowException) {
            return
        }
    }

    private fun addLongHalf(
        coeffs: LongArray,
        cols: IntArray,
        rhs: Long,
        sign: Long,
        guard: Int,
        guardValue: Long,
    ) {
        val idx = rowCols.size
        rowCoeffs.add(coeffs)
        rowCols.add(cols)
        rowBound.add(rhs)
        rowSign.add(sign)
        rowGuard.add(guard)
        rowGuardValue.add(guardValue)
        entryKind.add(0)
        entryIdx.add(idx)
    }

    private fun addFloatHalf(
        coeffs: DoubleArray,
        cols: IntArray,
        rhs: Double,
        sign: Double,
        scale: Double,
        guard: Int,
        guardValue: Long,
        relaxed: Boolean,
    ) {
        val idx = floatCols.size
        floatCoeffs.add(coeffs)
        floatCols.add(cols)
        floatBound.add(rhs)
        floatSign.add(sign)
        floatScale.add(scale)
        floatGuard.add(guard)
        floatGuardValue.add(guardValue)
        floatRelaxed.add(relaxed)
        entryKind.add(2)
        entryIdx.add(idx)
    }

    override fun loOpen(i: Int) = loOpen[i]
    override fun hiOpen(i: Int) = hiOpen[i]
    override fun loVal(i: Int) = lo[i]
    override fun hiVal(i: Int) = hi[i]

    override fun setLo(i: Int, v: Long) {
        if (!loOpen[i] && v <= lo[i]) return
        if (!hiOpen[i] && v > hi[i]) {
            conflict = true
            return
        }
        trail.add((i shl 2) or (if (loOpen[i]) 2 else 0))
        trailValue.add(lo[i])
        lo[i] = v
        loOpen[i] = false
        enqueue(i)
    }

    override fun setHi(i: Int, v: Long) {
        if (!hiOpen[i] && v >= hi[i]) return
        if (!loOpen[i] && v < lo[i]) {
            conflict = true
            return
        }
        trail.add((i shl 2) or (if (hiOpen[i]) 2 else 0) or 1)
        trailValue.add(hi[i])
        hi[i] = v
        hiOpen[i] = false
        enqueue(i)
    }

    private fun setRealLo(r: Int, value: Double) {
        if (value.isNaN() || value == Double.NEGATIVE_INFINITY) return
        val curLo = realLo[r]
        if (value <= curLo) return
        if (curLo.isFinite() && value - curLo < maxOf(PROBE_REAL_MIN_ABS, PROBE_REAL_MIN_REL * abs(curLo))) return
        val curHi = realHi[r]
        if (value > curHi) {
            if (cols.relaxesRows) {
                val feasLo = value - cols.boundSlack(value)
                val feasHi = curHi + cols.boundSlack(curHi)
                if (feasLo <= feasHi) return
            }
            conflict = true
            return
        }
        realTrail.add(r shl 1)
        realTrailValue.add(curLo)
        realLo[r] = value
        enqueue(numDiscrete + r)
    }

    private fun setRealHi(r: Int, value: Double) {
        if (value.isNaN() || value == Double.POSITIVE_INFINITY) return
        val curHi = realHi[r]
        if (value >= curHi) return
        if (curHi.isFinite() && curHi - value < maxOf(PROBE_REAL_MIN_ABS, PROBE_REAL_MIN_REL * abs(curHi))) return
        val curLo = realLo[r]
        if (value < curLo) {
            if (cols.relaxesRows) {
                val feasLo = curLo - cols.boundSlack(curLo)
                val feasHi = value + cols.boundSlack(value)
                if (feasLo <= feasHi) return
            }
            conflict = true
            return
        }
        realTrail.add((r shl 1) or 1)
        realTrailValue.add(curHi)
        realHi[r] = value
        enqueue(numDiscrete + r)
    }

    private fun enqueue(col: Int) {
        if (queued[col]) return
        queued[col] = true
        queue.addLast(col)
    }

    private fun fixed(col: Int): Boolean = !loOpen[col] && !hiOpen[col] && lo[col] == hi[col]

    private fun undoTo(discreteMark: Int, realMark: Int) {
        while (trail.size > discreteMark) {
            val last = trail.size - 1
            val entry = trail[last]
            val col = entry ushr 2
            val wasOpen = (entry and 2) != 0
            if ((entry and 1) == 0) {
                lo[col] = trailValue[last]
                loOpen[col] = wasOpen
            } else {
                hi[col] = trailValue[last]
                hiOpen[col] = wasOpen
            }
            trail.truncateTo(last)
            trailValue.truncateTo(last)
        }
        while (realTrail.size > realMark) {
            val last = realTrail.size - 1
            val entry = realTrail[last]
            val r = entry ushr 1
            if ((entry and 1) == 0) realLo[r] = realTrailValue[last] else realHi[r] = realTrailValue[last]
            realTrail.truncateTo(last)
            realTrailValue.removeAt(last)
        }
        while (queue.isNotEmpty()) queued[queue.removeFirst()] = false
        conflict = false
    }

    private fun process(entry: Int) {
        if (!visit()) return
        val idx = entryIdx[entry]
        when (entryKind[entry]) {
            0 -> processLongHalf(idx)
            1 -> processClause(clauseCols[idx], clausePos[idx])
            else -> processFloatHalf(idx)
        }
    }

    private fun processLongHalf(h: Int) {
        val cCols = rowCols[h]
        val guard = rowGuard[h]
        val coeffs = rowCoeffs[h]
        val bound = rowBound[h]
        val sign = rowSign[h]
        if (guard >= 0 && !fixed(guard)) {
            if (rowRefuted(coeffs, cCols, bound, sign, this, ::visit)) {
                if (rowGuardValue[h] == 1L) setHi(guard, 0L) else setLo(guard, 1L)
            }
        } else if (guard < 0 || lo[guard] == rowGuardValue[h]) {
            if (cCols.isEmpty()) {
                if (rowRefuted(coeffs, cCols, bound, sign, this, ::visit)) conflict = true
            } else {
                propagateRow(coeffs, cCols, bound, sign, this, ::visit)
            }
        }
    }

    private fun processClause(columns: IntArray, positive: BooleanArray) {
        var unassigned = -1
        for (i in columns.indices) {
            if (!visit()) return
            val c = columns[i]
            if (lo[c] == hi[c]) {
                if ((lo[c] == 1L) == positive[i]) return
            } else {
                if (unassigned >= 0) return
                unassigned = i
            }
        }
        if (unassigned < 0) {
            conflict = true
        } else if (positive[unassigned]) {
            setLo(columns[unassigned], 1L)
        } else {
            setHi(columns[unassigned], 0L)
        }
    }

    private fun processFloatHalf(h: Int) {
        val fCols = floatCols[h]
        val fCoeffs = floatCoeffs[h]
        val sign = floatSign[h]
        val rhs = sign * floatBound[h]
        val effScale = floatScale[h]
        val guard = floatGuard[h]
        val relaxed = floatRelaxed[h]
        val absTol = if (relaxed) cols.absTolerance else 0.0
        val relTol = if (relaxed) cols.relTolerance else 0.0
        if (relaxed && relTol >= 0.5) return
        val guardActive = guard < 0 || (fixed(guard) && lo[guard] == floatGuardValue[h])
        val guardFree = guard >= 0 && !fixed(guard)
        if (!guardActive && !guardFree) return

        val n = fCols.size
        val gamma = (n + 2).toDouble() * PROBE_HIGHAM_U
        if (gamma >= 0.01) return
        var minSum = 0.0
        var magSum = 0.0
        var infCount = 0
        var infIdx = -1
        val termMin = DoubleArray(n)
        val termAbs = DoubleArray(n)
        for (k in 0 until n) {
            if (!visit()) return
            val a = sign * fCoeffs[k]
            val c = fCols[k]
            val cLo: Double
            val cHi: Double
            if (c < numDiscrete) {
                cLo = if (loOpen[c]) Double.NEGATIVE_INFINITY else lo[c].toDouble()
                cHi = if (hiOpen[c]) Double.POSITIVE_INFINITY else hi[c].toDouble()
            } else {
                val r = c - numDiscrete
                cLo = realLo[r]
                cHi = realHi[r]
            }
            val contrib = if (a > 0.0) {
                if (!cLo.isFinite()) Double.NEGATIVE_INFINITY else a * cLo
            } else {
                if (!cHi.isFinite()) Double.NEGATIVE_INFINITY else a * cHi
            }
            if (!contrib.isFinite()) {
                infCount++
                infIdx = k
                if (infCount > 1) return
            } else {
                termMin[k] = contrib
                val ap = abs(contrib)
                termAbs[k] = ap
                minSum += contrib
                magSum += ap
            }
        }
        if (!minSum.isFinite() || !magSum.isFinite()) return
        val minErr = if (infCount == 0) gamma * magSum + 1e-300 else 0.0
        val baseSlack = if (relaxed) maxOf(absTol * effScale, relTol * abs(rhs)) else 0.0
        val totalSlack = if (relaxed) baseSlack + relTol * magSum else 0.0
        if (infCount == 0 && minSum - minErr > rhs + totalSlack) {
            if (guardFree) {
                if (floatGuardValue[h] == 1L) setHi(guard, 0L) else setLo(guard, 1L)
            } else {
                conflict = true
            }
            return
        }
        if (!guardActive) return
        val start = if (infCount == 1) infIdx else 0
        val end = if (infCount == 1) infIdx + 1 else n
        for (k in start until end) {
            if (conflict) return
            val a = sign * fCoeffs[k]
            if (a == 0.0) continue
            val otherMin = if (infCount == 1) minSum else minSum - termMin[k]
            if (!otherMin.isFinite()) continue
            val otherAbs = if (infCount == 1) magSum else (magSum - termAbs[k]).coerceAtLeast(0.0)
            val remErr = gamma * (otherAbs + abs(rhs)) + 1e-300
            val rhsRaw = ((rhs + baseSlack) - otherMin + relTol * otherAbs + remErr).nextUp()
            if (!rhsRaw.isFinite()) continue
            val rem = if (relTol == 0.0) {
                rhsRaw
            } else {
                val denom = if (rhsRaw >= 0.0) (1.0 - relTol) else (1.0 + relTol)
                (rhsRaw / denom).nextUp()
            }
            if (!rem.isFinite()) continue
            val c = fCols[k]
            if (c < numDiscrete) {
                if (c >= numInts) {
                    val ok0 = 0.0 <= rem
                    val ok1 = a <= rem
                    if (!ok0 && !ok1) {
                        conflict = true
                        return
                    }
                    if (!ok0) setLo(c, 1L) else if (!ok1) setHi(c, 0L)
                } else {
                    val q = rem / a
                    if (!q.isFinite() || abs(q) > PROBE_SAFE_INT_DOUBLE) continue
                    if (a > 0.0) {
                        setHi(c, floor(q.nextUp()).toLong())
                    } else {
                        setLo(c, ceil(q.nextDown()).toLong())
                    }
                }
            } else {
                val r = c - numDiscrete
                val q = rem / a
                if (!q.isFinite()) continue
                if (a > 0.0) setRealHi(r, q.nextUp()) else setRealLo(r, q.nextDown())
            }
        }
    }

    private fun propagate(): Boolean {
        var visits = 0L
        val cap = PROBE_SOURCE_VISITS_PER_ROW * (1L + entryKind.size)
        while (!crossed && !stopped && queue.isNotEmpty()) {
            val col = queue.removeFirst()
            queued[col] = false
            for (k in incidenceStart[col] until incidenceStart[col + 1]) {
                if (!visit()) break
                visits++
                if (visits > cap) {
                    stopped = true
                    break
                }
                process(incidence[k])
                if (crossed || stopped) break
            }
        }
        while (queue.isNotEmpty()) queued[queue.removeFirst()] = false
        return !crossed
    }

    fun propagateRoot(): Boolean {
        for (e in 0 until entryKind.size) {
            if (checkStop()) break
            process(e)
            if (crossed) return false
        }
        return propagate()
    }

    private val stamp = IntArray(numDiscrete)
    private val slot = IntArray(numDiscrete)
    private val realStamp = IntArray(numReals)
    private val realSlot = IntArray(numReals)
    private var probeId = 0
    private val touchedLo = LongArrayList()
    private val touchedHi = LongArrayList()
    private val touchedLoOpen = DynamicBits()
    private val touchedHiOpen = DynamicBits()
    private val touchedRealLo = ArrayList<Double>()
    private val touchedRealHi = ArrayList<Double>()
    private val pending = IntArrayList()
    private val pendingValue = LongArrayList()
    private val pendingReal = IntArrayList()
    private val pendingRealValue = ArrayList<Double>()

    fun probeAll(maxCandidates: Int): Boolean {
        if (checkStop()) return true
        var probed = 0
        var b = 0
        while (b < numBools && probed < maxCandidates && !stopped) {
            if (checkStop() || !visit()) break
            val col = numInts + b++
            if (fixed(col) || incidenceStart[col] == incidenceStart[col + 1]) continue
            probed++
            if (!probe(col)) return false
            checkStop()
        }
        return true
    }

    @Suppress("ReturnCount")
    private fun probe(col: Int): Boolean {
        val dMark = trail.size
        val rMark = realTrail.size
        setLo(col, 1L)
        val trueHolds = propagate()
        if (trueHolds && !stopped) recordTouched(dMark, rMark)
        undoTo(dMark, rMark)
        if (checkStop()) return true
        setHi(col, 0L)
        val falseHolds = propagate()
        if (trueHolds && falseHolds && !stopped) collectCommon(dMark, rMark)
        undoTo(dMark, rMark)
        if (checkStop()) return true
        when {
            !trueHolds && !falseHolds -> return false
            !trueHolds -> setHi(col, 0L)
            !falseHolds -> setLo(col, 1L)
            else -> applyPending()
        }
        return !crossed && propagate()
    }

    private fun applyPending() {
        for (k in 0 until pending.size) {
            if (!visit()) return
            val entry = pending[k]
            if ((entry and 1) == 0) setLo(entry ushr 1, pendingValue[k]) else setHi(entry ushr 1, pendingValue[k])
        }
        for (k in 0 until pendingReal.size) {
            if (!visit()) return
            val entry = pendingReal[k]
            if ((entry and 1) == 0) setRealLo(entry ushr 1, pendingRealValue[k])
            else setRealHi(entry ushr 1, pendingRealValue[k])
        }
    }

    private fun recordTouched(dMark: Int, rMark: Int) {
        probeId++
        touchedLo.clear()
        touchedHi.clear()
        touchedLoOpen.reset()
        touchedHiOpen.reset()
        touchedRealLo.clear()
        touchedRealHi.clear()
        for (k in dMark until trail.size) {
            if (!visit()) return
            val col = trail[k] ushr 2
            if (stamp[col] == probeId) continue
            stamp[col] = probeId
            slot[col] = touchedLo.size
            touchedLo.add(lo[col])
            touchedHi.add(hi[col])
            touchedLoOpen.add(loOpen[col])
            touchedHiOpen.add(hiOpen[col])
        }
        for (k in rMark until realTrail.size) {
            if (!visit()) return
            val r = realTrail[k] ushr 1
            if (realStamp[r] == probeId) continue
            realStamp[r] = probeId
            realSlot[r] = touchedRealLo.size
            touchedRealLo.add(realLo[r])
            touchedRealHi.add(realHi[r])
        }
    }

    private fun collectCommon(dMark: Int, rMark: Int) {
        pending.clear()
        pendingValue.clear()
        pendingReal.clear()
        pendingRealValue.clear()
        for (k in dMark until trail.size) {
            if (!visit()) return
            val entry = trail[k]
            val col = entry ushr 2
            if (stamp[col] != probeId) continue
            val s = slot[col]
            if ((entry and 1) == 0) {
                if (!touchedLoOpen[s] && !loOpen[col]) {
                    pending.add(col shl 1)
                    pendingValue.add(minOf(touchedLo[s], lo[col]))
                }
            } else if (!touchedHiOpen[s] && !hiOpen[col]) {
                pending.add((col shl 1) or 1)
                pendingValue.add(maxOf(touchedHi[s], hi[col]))
            }
        }
        for (k in rMark until realTrail.size) {
            if (!visit()) return
            val entry = realTrail[k]
            val r = entry ushr 1
            if (realStamp[r] != probeId) continue
            val s = realSlot[r]
            if ((entry and 1) == 0) {
                val common = minOf(touchedRealLo[s], realLo[r])
                if (common.isFinite()) {
                    pendingReal.add(r shl 1)
                    pendingRealValue.add(common)
                }
            } else {
                val common = maxOf(touchedRealHi[s], realHi[r])
                if (common.isFinite()) {
                    pendingReal.add((r shl 1) or 1)
                    pendingRealValue.add(common)
                }
            }
        }
    }

    fun commitToMatrix(target: PresolveMatrix, control: ExecutionControl): Boolean {
        var changed = false
        for (b in 0 until numBools) {
            val col = numInts + b
            if (fixed(col)) {
                if (target.pinBool(b, lo[col] == 1L, control)) changed = true
                if (target.infeasible) return true
            }
        }
        for (v in 0 until numInts) {
            if (!loOpen[v]) {
                if (target.tightenIntLower(v, lo[v], control)) changed = true
                if (target.infeasible) return true
            }
            if (!hiOpen[v]) {
                if (target.tightenIntUpper(v, hi[v], control)) changed = true
                if (target.infeasible) return true
            }
        }
        if (!cols.relaxesRows) {
            for (r in 0 until numReals) {
                if (realLo[r] > cols.realLower(r)) {
                    if (target.tightenRealLower(r, realLo[r], control)) changed = true
                    if (target.infeasible) return true
                }
                if (realHi[r] < cols.realUpper(r)) {
                    if (target.tightenRealUpper(r, realHi[r], control)) changed = true
                    if (target.infeasible) return true
                }
            }
        }
        return changed
    }
}
