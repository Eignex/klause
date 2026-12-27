package com.eignex.klause.presolve

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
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
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.subExact
import com.eignex.util.numbers.subExactOrNull
import com.eignex.util.numbers.toDouble
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

// Resumable candidate offset carried across interrupted probing rounds on one PresolveMatrix.
internal class ProbeResumeState {
    var nextCandidate: Int = 0
    var slotLogAtStop: Int = -1
    var boolLogAtStop: Int = -1
    var intLogAtStop: Int = -1
    var realLogAtStop: Int = -1

    fun unchangedSinceStop(matrix: PresolveMatrix): Boolean =
        slotLogAtStop == matrix.changeLog.slotLogSize &&
            boolLogAtStop == matrix.changeLog.boolColLogSize &&
            intLogAtStop == matrix.changeLog.intColLogSize &&
            realLogAtStop == matrix.changeLog.realColLogSize

    fun recordStop(matrix: PresolveMatrix, nextVar: Int, limit: Int) {
        nextCandidate = if (limit > 0) nextVar.coerceIn(0, limit) else 0
        slotLogAtStop = matrix.changeLog.slotLogSize
        boolLogAtStop = matrix.changeLog.boolColLogSize
        intLogAtStop = matrix.changeLog.intColLogSize
        realLogAtStop = matrix.changeLog.realColLogSize
    }

    fun clear() {
        nextCandidate = 0
        slotLogAtStop = -1
        boolLogAtStop = -1
        intLogAtStop = -1
        realLogAtStop = -1
    }
}

internal object Probing {

    // The result when there is nothing to probe or no budget to do it with, null when probing should run.
    private fun withoutProbing(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        resume: ProbeResumeState,
        control: ExecutionControl,
        secondaryResume: ProbeResumeState? = null,
    ): MatrixPassResult? {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (resume.nextCandidate == 0 &&
            (secondaryResume == null || secondaryResume.nextCandidate == 0) &&
            matrix.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true)
        ) {
            return MatrixPassResult.UNCHANGED
        }
        return if (control()) MatrixPassResult.INTERRUPTED else null
    }

    // Interval/open-range probing directly on PresolveMatrix across Bool, binary Int, Int, and Real columns.
    // Reads live MatrixRows, Clauses, and non-linear impliedLinearRows, tightening matrix.columns in place
    // and lifting non-redundant single-branch implications into implied binary conflicts and variable-bound rows.
    fun probeIntervalOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
        resume: ProbeResumeState = ProbeResumeState(),
    ): MatrixPassResult {
        withoutProbing(matrix, cursor, resume, control)?.let { return it }
        val probe = MatrixIntervalProbe(matrix, control)
        if (!probe.hasRows) {
            if (!probe.stopped) {
                resume.clear()
                matrix.syncCursor(cursor)
            }
            return MatrixPassResult(changed = false, interrupted = probe.stopped)
        }
        if (!probe.propagateRoot()) {
            matrix.markInfeasible()
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.REFUTED
        }
        val totalCandidates = matrix.numBoolVars + matrix.numIntVars
        val startVar = resume.nextCandidate.coerceIn(0, totalCandidates)
        val wrap = startVar > 0 && !resume.unchangedSinceStop(matrix)
        val nextVar = probe.probeAll(startVar, wrap)
        if (nextVar < 0) {
            matrix.markInfeasible()
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.REFUTED
        }
        val commit = probe.commitToMatrix(matrix, control, startVar)
        val interrupted = probe.stopped || probe.firstSkippedLiftCand >= 0 || commit.earliestUncommitted >= 0 ||
            control()
        if (!interrupted) {
            resume.clear()
            matrix.syncCursor(cursor)
        } else {
            val resumeAt = earliestResumeCandidate(
                nextVar, probe.firstSkippedLiftCand, commit.earliestUncommitted, startVar, totalCandidates,
            )
            resume.recordStop(matrix, if (resumeAt >= totalCandidates) 0 else resumeAt, totalCandidates)
        }
        return MatrixPassResult(
            changed = commit.changed,
            infeasible = matrix.infeasible,
            interrupted = interrupted,
        )
    }

    // Finite probing on PresolveMatrix: reuses the base BakedProblem when the matrix is unmodified,
    // runs pure matrix interval probing when no non-linear CP globals or domain holes require
    // propagators, and otherwise builds a budget-admitted local probe-only BakedProblem.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    fun probeFiniteOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        problem: BakedProblem,
        control: ExecutionControl = ExecutionControl.Never,
        resume: ProbeResumeState = ProbeResumeState(),
        realResume: ProbeResumeState = ProbeResumeState(),
    ): MatrixPassResult {
        withoutProbing(matrix, cursor, resume, control, realResume)?.let { return it }

        if (matrix.modified && !hasNonLinearCpFactor(matrix) && !hasIntDomainHoles(matrix)) {
            return probeIntervalOnMatrix(matrix, cursor, control, resume)
        }

        var changed = false
        var stoppedNextVar: Int? = null
        val budget = control.presolveBudget()
        if (hasLiveUnfixedBool(matrix) && !control()) {
            val probeProblem = when (val view = buildLocalProbeProblem(problem, matrix, control)) {
                is LocalProbeView.Ready -> view.problem
                LocalProbeView.Refuted -> {
                    resume.clear()
                    matrix.syncCursor(cursor)
                    return MatrixPassResult.REFUTED
                }
                LocalProbeView.Interrupted -> {
                    return MatrixPassResult.INTERRUPTED
                }
            }
            val startVar = resume.nextCandidate.coerceIn(0, matrix.numBoolVars)
            val wrap = startVar > 0 && !resume.unchangedSinceStop(matrix)
            val candidates = probeProblem.freeBooleanProbeCandidates(
                cancellation = control, startVar = startVar, wrap = wrap,
            )
            if (control()) return MatrixPassResult.INTERRUPTED
            if (candidates.isNotEmpty()) {
                val admitted = budget == null || budget.admitsRootConstruction(probeProblem, control)
                if (!admitted) {
                    budget.activeInvocation?.interrupted = true
                    return MatrixPassResult.INTERRUPTED
                }
                val domains = probeProblem.rootIntDomains()
                val lifter = FiniteProbeLifter.build(matrix, control) ?: return MatrixPassResult.INTERRUPTED
                if (control()) return MatrixPassResult.INTERRUPTED
                var domainsChanged = false
                val completed = probeProblem.sweepBooleanProbes(candidates, control, { v, tryTrue ->
                    val failed = tryTrue is PropagationResult.Unsat
                    if (failed) {
                        if (matrix.pinBool(v, false, control)) changed = true
                    }
                    !failed
                }) { v, tryTrue, tryFalse ->
                    if (tryFalse is PropagationResult.Unsat) {
                        if (matrix.pinBool(v, true, control)) changed = true
                    } else {
                        val whenTrue = tryTrue as PropagationResult.Implied
                        val whenFalse = tryFalse as PropagationResult.Implied
                        domainsChanged = harvestCommonBounds(
                            whenTrue,
                            whenFalse,
                            probeProblem,
                            domains,
                        ) || domainsChanged
                        if (harvestCommonBoolPins(whenTrue, whenFalse, matrix, control)) changed = true
                        lifter.liftCandidate(v, whenTrue, whenFalse, domains, matrix, control)
                    }
                }
                if (completed < candidates.size) {
                    stoppedNextVar = candidates[completed]
                }
                if (matrix.infeasible) {
                    resume.clear()
                    matrix.syncCursor(cursor)
                    return MatrixPassResult.REFUTED
                }
                if (domainsChanged) {
                    for (v in domains.indices) {
                        if (matrix.restrictIntDomain(v, domains[v], control)) changed = true
                        if (matrix.infeasible) {
                            resume.clear()
                            matrix.syncCursor(cursor)
                            return MatrixPassResult.REFUTED
                        }
                    }
                }
                if (!matrix.infeasible) {
                    val commit = lifter.commit(matrix, control, startVar, matrix.numBoolVars)
                    if (commit.changed) changed = true
                    val total = matrix.numBoolVars
                    var resumeAt = stoppedNextVar ?: total
                    if (lifter.firstInterruptedVar >= 0) {
                        resumeAt = earlierInSweep(resumeAt, lifter.firstInterruptedVar, startVar, total)
                    }
                    if (commit.earliestUncommitted >= 0) {
                        resumeAt = earlierInSweep(resumeAt, commit.earliestUncommitted, startVar, total)
                    }
                    if (resumeAt < total) stoppedNextVar = resumeAt
                }
            }
        }
        if (stoppedNextVar == null &&
            (matrix.numRealVars > 0 || hasLiveUnfixedBinaryInt(matrix)) &&
            !matrix.infeasible && !control()
        ) {
            val realRes = probeIntervalOnMatrix(matrix, matrix.newCursor(), control, realResume)
            if (realRes.infeasible) {
                resume.clear()
                realResume.clear()
                matrix.syncCursor(cursor)
                return MatrixPassResult.REFUTED
            }
            if (realRes.changed) changed = true
            if (realRes.interrupted) {
                resume.clear()
                return MatrixPassResult(changed = changed, interrupted = true)
            }
        }
        val interrupted = stoppedNextVar != null || control()
        if (!interrupted) {
            resume.clear()
            matrix.syncCursor(cursor)
        } else {
            resume.recordStop(matrix, stoppedNextVar ?: resume.nextCandidate, matrix.numBoolVars)
        }
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
    }

    private fun harvestCommonBoolPins(
        whenTrue: PropagationResult.Implied,
        whenFalse: PropagationResult.Implied,
        matrix: PresolveMatrix,
        control: ExecutionControl,
    ): Boolean {
        var changed = false
        whenTrue.forEachBool { z, valTrue ->
            if (whenFalse.boolValueOrNull(z) == valTrue && !matrix.columns.isBoolPinned(z)) {
                if (matrix.pinBool(z, valTrue, control)) changed = true
            }
        }
        return changed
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
        implied.intValueOrNull(i) ?: implied.deductions.intMinOrNull(i)

    private fun impliedMax(implied: PropagationResult.Implied, i: Int): Long? =
        implied.intValueOrNull(i) ?: implied.deductions.intMaxOrNull(i)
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

internal fun hasLiveUnfixedBinaryInt(matrix: PresolveMatrix): Boolean {
    val cols = matrix.columns
    for (v in 0 until matrix.numIntVars) {
        if (cols.isIntClosed(v) && cols.intLower(v) == 0L && cols.intUpper(v) == 1L &&
            matrix.occurrences.intDegree(v) > 0
        ) {
            return true
        }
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

// Matrix-backed interval probe covering Bool, Int (open or closed), and Real columns in one trail.
// Discrete exact rows use Long interval arithmetic; real or tolerance-relaxed rows use pure outward
// binary64 arithmetic under the matrix's tolerance without ever reverting to exact arithmetic.
@Suppress("TooManyFunctions")
private class MatrixIntervalProbe(
    private val matrix: PresolveMatrix,
    private val cancellation: ExecutionControl,
) : IntervalBounds {
    private val cols = matrix.columns
    private val probeSourceVisitsPerRow = matrix.tuning.probeSourceVisitsPerRow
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
    private val rowIsAmoClique = DynamicBits()

    // Deduplication and lifting state for single-branch implications, funded by the pass work budget
    // and bounded per invocation by a resumable slice.
    private val existingBinaryImplications = LongHashSet()
    private val existingDirectPairs = LongHashSet()
    private val liftedVBounds = LongHashSet()
    private val liftedClauses = ArrayList<Clause>()
    private val liftedClauseCand = IntArrayList()
    private val liftedRowCol = IntArrayList()
    private val liftedRowOther = IntArrayList()
    private val liftedRowCand = IntArrayList()
    private val liftedRows = ArrayList<MatrixRow>()
    private val liftSlice = matrix.tuning.probeLiftSlice(matrix.liveSlotCount)
    private var liftedCount = 0
    private var currentCandIdx = 0
    var firstSkippedLiftCand: Int = -1
        private set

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
        meter?.charge(DEFAULT_PASS_WORK_WEIGHT)
        if (poll.due(DEFAULT_PASS_WORK_WEIGHT)) checkStop()
        return !stopped
    }

    private fun chargeLift(): Boolean {
        if (stopped) return false
        meter?.charge(PROBE_LIFT_WORK_WEIGHT)
        if (poll.due(PROBE_LIFT_WORK_WEIGHT)) checkStop()
        return !stopped
    }

    private fun canLiftMore(): Boolean {
        if (liftedCount < liftSlice) return true
        if (firstSkippedLiftCand < 0) firstSkippedLiftCand = currentCandIdx
        return false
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
            val rawLo = cols.realLower(r)
            val rawHi = cols.realUpper(r)
            // Under positive feasibility tolerance, widen contributing real endpoints by their source-bound
            // slack so propagated and lifted bounds remain valid for every tolerance-feasible point.
            realLo[r] = if (cols.relaxesRows && rawLo.isFinite()) (rawLo - cols.boundSlack(rawLo)).nextDown() else rawLo
            realHi[r] = if (cols.relaxesRows && rawHi.isFinite()) (rawHi + cols.boundSlack(rawHi)).nextUp() else rawHi
        }

        for (slot in 0 until matrix.slotCount) {
            if (!visit()) return
            if (!matrix.isLive(slot)) continue
            val row = matrix.rowOrNull(slot)
            if (row != null) {
                PresolveMatrix.recordRowVisit(cancellation, 1L)
                compileMatrixRow(row, matrix.isImplied(slot))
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
        if (lits.size == 2) {
            existingBinaryImplications.add(
                packUnorderedPair(binaryLitCode(cCols[0], cPos[0]), binaryLitCode(cCols[1], cPos[1])),
            )
        }
        val idx = clauseCols.size
        clauseCols.add(cCols)
        clausePos.add(cPos)
        entryKind.add(1)
        entryIdx.add(idx)
    }

    private fun recordDirectPairFromRow(rCols: IntArray, guard: Int) {
        if (guard < 0 && rCols.size == 2) {
            existingDirectPairs.add(packUnorderedPair(rCols[0], rCols[1]))
        } else if (guard >= 0) {
            for (c in rCols) {
                if (!visit()) return
                existingDirectPairs.add(packUnorderedPair(guard, c))
            }
        }
    }

    private fun recordImpliedTwoVarLong(c0: Int, c1: Int, row: MatrixRow.LongRow) {
        val b0 = isBinaryCandidateCol(c0)
        val b1 = isBinaryCandidateCol(c1)
        when {
            b0 && b1 -> {
                if (row.hasUpper) {
                    recordLongBinaryPairHalf(
                        c0, c1, row.coeffs[0], row.coeffs[1], row.upper, 1L, existingBinaryImplications,
                    )
                }
                if (row.hasLower) {
                    recordLongBinaryPairHalf(
                        c0, c1, row.coeffs[0], row.coeffs[1], row.lower, -1L, existingBinaryImplications,
                    )
                }
            }
            b0 != b1 -> {
                val pCol = if (b0) c0 else c1
                val yCol = if (b0) c1 else c0
                val aP = if (b0) row.coeffs[0].toDouble() else row.coeffs[1].toDouble()
                val aY = if (b0) row.coeffs[1].toDouble() else row.coeffs[0].toDouble()
                if (row.hasUpper) recordVBoundHalf(pCol, yCol, aP, aY, 1.0, liftedVBounds)
                if (row.hasLower) recordVBoundHalf(pCol, yCol, aP, aY, -1.0, liftedVBounds)
            }
            else -> existingDirectPairs.add(packUnorderedPair(c0, c1))
        }
    }

    @Suppress("LongParameterList")
    private fun recordImpliedTwoVarFloat(
        c0: Int,
        c1: Int,
        a0: Double,
        a1: Double,
        loBound: Double,
        hiBound: Double,
    ) {
        val b0 = c0 < numDiscrete && isBinaryCandidateCol(c0)
        val b1 = c1 < numDiscrete && isBinaryCandidateCol(c1)
        when {
            b0 && b1 -> {
                if (hiBound.isFinite()) recordBinaryPairHalf(c0, c1, a0, a1, hiBound, existingBinaryImplications)
                if (loBound.isFinite()) recordBinaryPairHalf(c0, c1, -a0, -a1, -loBound, existingBinaryImplications)
            }
            b0 != b1 -> {
                val pCol = if (b0) c0 else c1
                val yCol = if (b0) c1 else c0
                val aP = if (b0) a0 else a1
                val aY = if (b0) a1 else a0
                if (hiBound.isFinite()) recordVBoundHalf(pCol, yCol, aP, aY, 1.0, liftedVBounds)
                if (loBound.isFinite()) recordVBoundHalf(pCol, yCol, aP, aY, -1.0, liftedVBounds)
            }
            else -> existingDirectPairs.add(packUnorderedPair(c0, c1))
        }
    }

    private fun recordLongRowPairs(rCols: IntArray, guard: Int, implied: Boolean, row: MatrixRow.LongRow) {
        if (implied && guard < 0 && rCols.size == 2 && !row.excluded) {
            recordImpliedTwoVarLong(rCols[0], rCols[1], row)
        } else {
            recordDirectPairFromRow(rCols, guard)
        }
    }

    @Suppress("LongParameterList")
    private fun recordFloatRowPairs(
        fCols: IntArray,
        fCoeffs: DoubleArray,
        loBound: Double,
        hiBound: Double,
        guard: Int,
        implied: Boolean,
    ) {
        if (implied && guard < 0 && fCols.size == 2) {
            recordImpliedTwoVarFloat(fCols[0], fCols[1], fCoeffs[0], fCoeffs[1], loBound, hiBound)
        } else {
            recordDirectPairFromRow(fCols, guard)
        }
    }

    private fun compileMatrixRow(row: MatrixRow, implied: Boolean) {
        val relaxed = cols.semantics.relaxesRows(row.realCount)
        if (!relaxed && row is MatrixRow.LongRow && !row.hasReals &&
            !row.lowerStrict && !row.upperStrict && row.lowerDivisor == BIG_ONE && row.upperDivisor == BIG_ONE
        ) {
            val rCols = IntArray(row.size) { k ->
                val ref = row.refs[k]
                if (Term.isBool(ref)) numInts + Lit.variable(Term.lit(ref)) else Term.intVar(ref)
            }
            val guard = if (row.isUnconditional) -1 else numInts + row.activator
            recordLongRowPairs(rCols, guard, implied, row)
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
        val source = row.inDoubles()
        val fCols = IntArray(row.size) { taggedToAllCol(row.refs[it]) }
        val fCoeffs = source.coeffs
        val loBound = source.lower
        val hiBound = source.upper
        val lowerDivScale = source.lowerDivisor
        val upperDivScale = source.upperDivisor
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
        recordFloatRowPairs(fCols, fCoeffs, loBound, hiBound, guard, implied)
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
            recordDirectPairFromRow(rCols, guard)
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

    private fun isAmoCliqueHalf(coeffs: LongArray, rCols: IntArray, rhs: Long, sign: Long): Boolean {
        if (rCols.size < 3) return false
        var minAct = 0L
        for (k in rCols.indices) {
            val c = rCols[k]
            if (loOpen[c] || hiOpen[c] || lo[c] != 0L || hi[c] != 1L) return false
            val a = coeffs[k]
            if (a != 1L && a != -1L) return false
            if (a * sign < 0L) minAct--
        }
        val signedRhs = if (sign > 0L) rhs else if (rhs == Long.MIN_VALUE) return false else -rhs
        return signedRhs == minAct + 1L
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
        rowIsAmoClique.add(guard < 0 && isAmoCliqueHalf(coeffs, cols, rhs, sign))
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
        if (currentProbeCol >= 0 && i != currentProbeCol) {
            if (branchStamp[i] != branchId) {
                branchStamp[i] = branchId
                branchLoTag[i] = currentTag
                branchHiTag[i] = ENTRY_UNTOUCHED
            } else {
                branchLoTag[i] = currentTag
            }
        }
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
        if (currentProbeCol >= 0 && i != currentProbeCol) {
            if (branchStamp[i] != branchId) {
                branchStamp[i] = branchId
                branchLoTag[i] = ENTRY_UNTOUCHED
                branchHiTag[i] = currentTag
            } else {
                branchHiTag[i] = currentTag
            }
        }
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
        if (currentProbeCol >= 0) {
            if (realBranchStamp[r] != branchId) {
                realBranchStamp[r] = branchId
                realBranchLoTag[r] = currentTag
                realBranchHiTag[r] = ENTRY_UNTOUCHED
            } else {
                realBranchLoTag[r] = currentTag
            }
        }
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
        if (currentProbeCol >= 0) {
            if (realBranchStamp[r] != branchId) {
                realBranchStamp[r] = branchId
                realBranchLoTag[r] = ENTRY_UNTOUCHED
                realBranchHiTag[r] = currentTag
            } else {
                realBranchHiTag[r] = currentTag
            }
        }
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
        val kind = entryKind[entry]
        if (currentProbeCol >= 0) currentTag = computeEntryTag(entry, kind, idx)
        when (kind) {
            0 -> processLongHalf(idx)
            1 -> processClause(clauseCols[idx], clausePos[idx])
            else -> processFloatHalf(idx)
        }
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private fun computeEntryTag(entry: Int, kind: Int, idx: Int): Int {
        when (kind) {
            1 -> {
                val cCols = clauseCols[idx]
                if (cCols.size != 2) return ENTRY_INDIRECT
                val c0 = cCols[0]
                val c1 = cCols[1]
                val src = when {
                    c0 != currentProbeCol && branchStamp[c0] == branchId -> c0
                    c1 != currentProbeCol && branchStamp[c1] == branchId -> c1
                    else -> return ENTRY_PURE_2CLAUSE
                }
                val fromNon2 = (branchLoTag[src] != ENTRY_UNTOUCHED && branchLoTag[src] != ENTRY_PURE_2CLAUSE) ||
                    (branchHiTag[src] != ENTRY_UNTOUCHED && branchHiTag[src] != ENTRY_PURE_2CLAUSE)
                return if (fromNon2) ENTRY_INDIRECT else ENTRY_PURE_2CLAUSE
            }
            0 -> {
                val guard = rowGuard[idx]
                val rCols = rowCols[idx]
                if (guard >= 0) {
                    if (rCols.size == 1 && isPure2ClauseCol(guard) && branchStamp[rCols[0]] != branchId) {
                        return ENTRY_PURE_2CLAUSE
                    }
                    return ENTRY_INDIRECT
                }
                for (c in rCols) {
                    if (c != currentProbeCol && branchStamp[c] == branchId) return ENTRY_INDIRECT
                }
                return entry
            }
            else -> {
                val guard = floatGuard[idx]
                val fCols = floatCols[idx]
                if (guard >= 0) {
                    if (fCols.size == 1 && isPure2ClauseCol(guard)) {
                        val target = fCols[0]
                        val untouched = if (target < numDiscrete) {
                            branchStamp[target] != branchId
                        } else {
                            realBranchStamp[target - numDiscrete] != branchId
                        }
                        if (untouched) return ENTRY_PURE_2CLAUSE
                    }
                    return ENTRY_INDIRECT
                }
                for (c in fCols) {
                    val touched = if (c < numDiscrete) {
                        c != currentProbeCol && branchStamp[c] == branchId
                    } else {
                        realBranchStamp[c - numDiscrete] == branchId
                    }
                    if (touched) return ENTRY_INDIRECT
                }
                return entry
            }
        }
    }

    private fun isPure2ClauseCol(col: Int): Boolean {
        if (col == currentProbeCol || branchStamp[col] != branchId) return false
        val l = branchLoTag[col]
        val h = branchHiTag[col]
        val has2 = l == ENTRY_PURE_2CLAUSE || h == ENTRY_PURE_2CLAUSE
        val hasNon2 = (l != ENTRY_UNTOUCHED && l != ENTRY_PURE_2CLAUSE) ||
            (h != ENTRY_UNTOUCHED && h != ENTRY_PURE_2CLAUSE)
        return has2 && !hasNon2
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
        val gamma = (n + 2).toDouble() * HIGHAM_U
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
            val rem = adjustForRelTol(rhsRaw, relTol)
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
                    if (!q.isFinite() || abs(q) > SAFE_INT_DOUBLE_LIMIT) continue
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
        val cap = probeSourceVisitsPerRow * (1L + entryKind.size)
        var fixpointCapped = false
        while (!crossed && !stopped && !fixpointCapped && queue.isNotEmpty()) {
            val col = queue.removeFirst()
            queued[col] = false
            for (k in incidenceStart[col] until incidenceStart[col + 1]) {
                if (!visit()) break
                visits++
                if (visits > cap) {
                    fixpointCapped = true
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
    private val touchedCols = IntArrayList()
    private val touchedLo = LongArrayList()
    private val touchedHi = LongArrayList()
    private val touchedLoOpen = DynamicBits()
    private val touchedHiOpen = DynamicBits()
    private val touchedLoTag = IntArrayList()
    private val touchedHiTag = IntArrayList()
    private val touchedRealCols = IntArrayList()
    private val touchedRealLo = ArrayList<Double>()
    private val touchedRealHi = ArrayList<Double>()
    private val touchedRealLoTag = IntArrayList()
    private val touchedRealHiTag = IntArrayList()

    private val falseStamp = IntArray(numDiscrete)
    private val falseRealStamp = IntArray(numReals)
    private val falseTouchedCols = IntArrayList()
    private val falseTouchedLo = LongArrayList()
    private val falseTouchedHi = LongArrayList()
    private val falseTouchedLoOpen = DynamicBits()
    private val falseTouchedHiOpen = DynamicBits()
    private val falseTouchedLoTag = IntArrayList()
    private val falseTouchedHiTag = IntArrayList()
    private val falseTouchedRealCols = IntArrayList()
    private val falseTouchedRealLo = ArrayList<Double>()
    private val falseTouchedRealHi = ArrayList<Double>()
    private val falseTouchedRealLoTag = IntArrayList()
    private val falseTouchedRealHiTag = IntArrayList()

    private val branchStamp = IntArray(numDiscrete)
    private val branchLoTag = IntArray(numDiscrete)
    private val branchHiTag = IntArray(numDiscrete)
    private val realBranchStamp = IntArray(numReals)
    private val realBranchLoTag = IntArray(numReals)
    private val realBranchHiTag = IntArray(numReals)
    private var branchId = 0
    private var currentProbeCol = -1
    private var currentTag = ENTRY_INDIRECT

    private val pending = IntArrayList()
    private val pendingValue = LongArrayList()
    private val pendingReal = IntArrayList()
    private val pendingRealValue = ArrayList<Double>()

    private fun isBinaryCandidateCol(col: Int): Boolean =
        if (col >= numInts) {
            !fixed(col)
        } else {
            !loOpen[col] && !hiOpen[col] && lo[col] == 0L && hi[col] == 1L
        }

    private fun candidateToCol(idx: Int): Int =
        if (idx < numBools) numInts + idx else idx - numBools

    private fun startBranch(col: Int) {
        if (branchId == Int.MAX_VALUE) {
            branchStamp.fill(0)
            realBranchStamp.fill(0)
            branchId = 0
        }
        branchId++
        currentProbeCol = col
        currentTag = ENTRY_INDIRECT
    }

    // Returns -1 on refutation, `numDiscrete` when all candidates complete, or the next unprobed index on stop.
    fun probeAll(startVar: Int, wrap: Boolean): Int {
        if (checkStop()) return startVar
        val total = numDiscrete
        val start = startVar.coerceIn(0, total)
        var idx = start
        while (idx < total && !stopped) {
            if (checkStop() || !visit()) return idx
            val col = candidateToCol(idx)
            if (isBinaryCandidateCol(col) && incidenceStart[col] != incidenceStart[col + 1]) {
                currentCandIdx = idx
                when (probe(col)) {
                    PROBE_INFEASIBLE -> return -1
                    PROBE_INTERRUPTED -> return idx
                }
            }
            idx++
            if (checkStop() || stopped) return idx
        }
        if (stopped) return idx
        if (wrap && start > 0) {
            var w = 0
            while (w < start && !stopped) {
                if (checkStop() || !visit()) return w
                val col = candidateToCol(w)
                if (isBinaryCandidateCol(col) && incidenceStart[col] != incidenceStart[col + 1]) {
                    currentCandIdx = w
                    when (probe(col)) {
                        PROBE_INFEASIBLE -> return -1
                        PROBE_INTERRUPTED -> return w
                    }
                }
                w++
                if (checkStop() || stopped) return w
            }
            if (stopped) return w
        }
        return total
    }

    @Suppress("ReturnCount")
    private fun probe(col: Int): Int {
        val dMark = trail.size
        val rMark = realTrail.size
        startBranch(col)
        setLo(col, 1L)
        val trueHolds = propagate()
        if (trueHolds && !stopped) recordTouched(dMark, rMark)
        currentProbeCol = -1
        undoTo(dMark, rMark)
        if (stopped || checkStop()) return PROBE_INTERRUPTED
        startBranch(col)
        setHi(col, 0L)
        val falseHolds = propagate()
        if (trueHolds && falseHolds && !stopped) {
            collectCommon(dMark, rMark)
            if (!stopped && firstSkippedLiftCand < 0) recordFalseTouched(dMark, rMark)
        }
        currentProbeCol = -1
        undoTo(dMark, rMark)
        if (stopped || checkStop()) return PROBE_INTERRUPTED
        when {
            !trueHolds && !falseHolds -> return PROBE_INFEASIBLE
            !trueHolds -> setHi(col, 0L)
            !falseHolds -> setLo(col, 1L)
            else -> applyPending()
        }
        if (crossed) return PROBE_INFEASIBLE
        if (!propagate()) return PROBE_INFEASIBLE
        if (stopped || checkStop()) return PROBE_INTERRUPTED
        if (trueHolds && falseHolds && !fixed(col) && firstSkippedLiftCand < 0) {
            liftImplicationsForCandidate(col)
            if (stopped || checkStop()) return PROBE_INTERRUPTED
        }
        return PROBE_COMPLETE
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
        touchedCols.clear()
        touchedLo.clear()
        touchedHi.clear()
        touchedLoOpen.reset()
        touchedHiOpen.reset()
        touchedLoTag.clear()
        touchedHiTag.clear()
        touchedRealCols.clear()
        touchedRealLo.clear()
        touchedRealHi.clear()
        touchedRealLoTag.clear()
        touchedRealHiTag.clear()
        for (k in dMark until trail.size) {
            if (!visit()) return
            val col = trail[k] ushr 2
            if (stamp[col] == probeId) continue
            stamp[col] = probeId
            slot[col] = touchedLo.size
            touchedCols.add(col)
            touchedLo.add(lo[col])
            touchedHi.add(hi[col])
            touchedLoOpen.add(loOpen[col])
            touchedHiOpen.add(hiOpen[col])
            touchedLoTag.add(if (branchStamp[col] == branchId) branchLoTag[col] else ENTRY_UNTOUCHED)
            touchedHiTag.add(if (branchStamp[col] == branchId) branchHiTag[col] else ENTRY_UNTOUCHED)
        }
        for (k in rMark until realTrail.size) {
            if (!visit()) return
            val r = realTrail[k] ushr 1
            if (realStamp[r] == probeId) continue
            realStamp[r] = probeId
            realSlot[r] = touchedRealLo.size
            touchedRealCols.add(r)
            touchedRealLo.add(realLo[r])
            touchedRealHi.add(realHi[r])
            touchedRealLoTag.add(if (realBranchStamp[r] == branchId) realBranchLoTag[r] else ENTRY_UNTOUCHED)
            touchedRealHiTag.add(if (realBranchStamp[r] == branchId) realBranchHiTag[r] else ENTRY_UNTOUCHED)
        }
    }

    private fun recordFalseTouched(dMark: Int, rMark: Int) {
        falseTouchedCols.clear()
        falseTouchedLo.clear()
        falseTouchedHi.clear()
        falseTouchedLoOpen.reset()
        falseTouchedHiOpen.reset()
        falseTouchedLoTag.clear()
        falseTouchedHiTag.clear()
        falseTouchedRealCols.clear()
        falseTouchedRealLo.clear()
        falseTouchedRealHi.clear()
        falseTouchedRealLoTag.clear()
        falseTouchedRealHiTag.clear()
        for (k in dMark until trail.size) {
            val col = trail[k] ushr 2
            if (col == currentProbeCol || falseStamp[col] == probeId) continue
            val lTag = if (branchStamp[col] == branchId) branchLoTag[col] else ENTRY_UNTOUCHED
            val hTag = if (branchStamp[col] == branchId) branchHiTag[col] else ENTRY_UNTOUCHED
            if ((lTag == ENTRY_UNTOUCHED || lTag == ENTRY_PURE_2CLAUSE) &&
                (hTag == ENTRY_UNTOUCHED || hTag == ENTRY_PURE_2CLAUSE)
            ) {
                continue
            }
            if (!visit()) return
            falseStamp[col] = probeId
            falseTouchedCols.add(col)
            falseTouchedLo.add(lo[col])
            falseTouchedHi.add(hi[col])
            falseTouchedLoOpen.add(loOpen[col])
            falseTouchedHiOpen.add(hiOpen[col])
            falseTouchedLoTag.add(lTag)
            falseTouchedHiTag.add(hTag)
        }
        for (k in rMark until realTrail.size) {
            val r = realTrail[k] ushr 1
            if (falseRealStamp[r] == probeId) continue
            val lTag = if (realBranchStamp[r] == branchId) realBranchLoTag[r] else ENTRY_UNTOUCHED
            val hTag = if (realBranchStamp[r] == branchId) realBranchHiTag[r] else ENTRY_UNTOUCHED
            if (lTag == ENTRY_UNTOUCHED && hTag == ENTRY_UNTOUCHED) continue
            if (!visit()) return
            falseRealStamp[r] = probeId
            falseTouchedRealCols.add(r)
            falseTouchedRealLo.add(realLo[r])
            falseTouchedRealHi.add(realHi[r])
            falseTouchedRealLoTag.add(lTag)
            falseTouchedRealHiTag.add(hTag)
        }
    }

    private fun liftImplicationsForCandidate(col: Int) {
        if (firstSkippedLiftCand >= 0) return
        liftDiscreteBranch(
            col = col,
            branchVal = 1,
            tCols = touchedCols,
            tLo = touchedLo,
            tHi = touchedHi,
            tLoOpen = touchedLoOpen,
            tHiOpen = touchedHiOpen,
            tLoTag = touchedLoTag,
            tHiTag = touchedHiTag,
        )
        if (stopped || firstSkippedLiftCand >= 0) return
        liftRealBranch(
            col = col,
            branchVal = 1,
            tReals = touchedRealCols,
            tLo = touchedRealLo,
            tHi = touchedRealHi,
            tLoTag = touchedRealLoTag,
            tHiTag = touchedRealHiTag,
        )
        if (stopped || firstSkippedLiftCand >= 0) return
        liftDiscreteBranch(
            col = col,
            branchVal = 0,
            tCols = falseTouchedCols,
            tLo = falseTouchedLo,
            tHi = falseTouchedHi,
            tLoOpen = falseTouchedLoOpen,
            tHiOpen = falseTouchedHiOpen,
            tLoTag = falseTouchedLoTag,
            tHiTag = falseTouchedHiTag,
        )
        if (stopped || firstSkippedLiftCand >= 0) return
        liftRealBranch(
            col = col,
            branchVal = 0,
            tReals = falseTouchedRealCols,
            tLo = falseTouchedRealLo,
            tHi = falseTouchedRealHi,
            tLoTag = falseTouchedRealLoTag,
            tHiTag = falseTouchedRealHiTag,
        )
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
    private fun liftDiscreteBranch(
        col: Int,
        branchVal: Int,
        tCols: IntArrayList,
        tLo: LongArrayList,
        tHi: LongArrayList,
        tLoOpen: DynamicBits,
        tHiOpen: DynamicBits,
        tLoTag: IntArrayList,
        tHiTag: IntArrayList,
    ) {
        val colRef = discreteColRef(col)
        for (s in 0 until tCols.size) {
            val other = tCols[s]
            if (other == col || fixed(other)) continue
            val lTag = tLoTag[s]
            val hTag = tHiTag[s]
            if ((lTag == ENTRY_UNTOUCHED || lTag == ENTRY_PURE_2CLAUSE) &&
                (hTag == ENTRY_UNTOUCHED || hTag == ENTRY_PURE_2CLAUSE)
            ) {
                continue
            }
            if (!visit()) return
            if (existingDirectPairs.contains(packUnorderedPair(col, other))) continue
            if (isBinaryCandidateCol(other)) {
                val bLoOpen = tLoOpen[s]
                val bHiOpen = tHiOpen[s]
                val bLo = tLo[s]
                val bHi = tHi[s]
                if (!bLoOpen && !bHiOpen && bLo == bHi && (bLo == 0L || bLo == 1L)) {
                    val otherVal = bLo.toInt()
                    val tag = if (otherVal == 1) lTag else hTag
                    if (isBinaryTagUseful(tag)) {
                        tryEmitBinaryImplication(col, branchVal, other, otherVal)
                        if (stopped || firstSkippedLiftCand >= 0) return
                    }
                }
                continue
            }
            if (other >= numInts) continue
            if (!hiOpen[other] && !tHiOpen[s] && tHi[s] < hi[other] &&
                isDiscreteVBoundTagUseful(hTag, col, other, isUpper = true, branchBound = tHi[s])
            ) {
                val d = subExactOrNull(hi[other], tHi[s])
                if (d != null && d > 0L) {
                    val key = vBoundKey(col, branchVal, other, isUpper = true)
                    if (!liftedVBounds.contains(key)) {
                        if (!canLiftMore()) return
                        if (!chargeLift()) return
                        liftedVBounds.add(key)
                        liftedCount++
                        val row = intVBoundRow(
                            colRef, branchVal, other, isUpper = true,
                            rootBound = hi[other], branchBound = tHi[s], d = d,
                        )
                        liftedRowCol.add(col)
                        liftedRowOther.add(other)
                        liftedRowCand.add(currentCandIdx)
                        liftedRows.add(row)
                    }
                }
            }
            if (stopped || firstSkippedLiftCand >= 0) return
            if (!loOpen[other] && !tLoOpen[s] && tLo[s] > lo[other] &&
                isDiscreteVBoundTagUseful(lTag, col, other, isUpper = false, branchBound = tLo[s])
            ) {
                val d = subExactOrNull(tLo[s], lo[other])
                if (d != null && d > 0L) {
                    val key = vBoundKey(col, branchVal, other, isUpper = false)
                    if (!liftedVBounds.contains(key)) {
                        if (!canLiftMore()) return
                        if (!chargeLift()) return
                        liftedVBounds.add(key)
                        liftedCount++
                        val row = intVBoundRow(
                            colRef, branchVal, other, isUpper = false,
                            rootBound = lo[other], branchBound = tLo[s], d = d,
                        )
                        liftedRowCol.add(col)
                        liftedRowOther.add(other)
                        liftedRowCand.add(currentCandIdx)
                        liftedRows.add(row)
                    }
                }
            }
            if (stopped || firstSkippedLiftCand >= 0) return
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth")
    private fun liftRealBranch(
        col: Int,
        branchVal: Int,
        tReals: IntArrayList,
        tLo: ArrayList<Double>,
        tHi: ArrayList<Double>,
        tLoTag: IntArrayList,
        tHiTag: IntArrayList,
    ) {
        if (!cols.relaxesRows || cols.relTolerance > 0.0) return
        val colRef = discreteColRef(col)
        for (s in 0 until tReals.size) {
            val r = tReals[s]
            val allCol = numDiscrete + r
            val rootLo = realLo[r]
            val rootHi = realHi[r]
            if (!rootLo.isFinite() || !rootHi.isFinite()) continue
            val span = rootHi - rootLo
            if (!span.isFinite() || span <= 0.0) continue
            if (!visit()) return
            if (existingDirectPairs.contains(packUnorderedPair(col, allCol))) continue
            val bHi = tHi[s]
            if (bHi.isFinite() && bHi < rootHi &&
                isRealVBoundTagUseful(tHiTag[s], col, allCol, rootHi - bHi)
            ) {
                val uEff = rootHi.nextUp()
                val d = if (uEff.isFinite() && uEff > bHi) (uEff - bHi).nextDown() else Double.NaN
                if (d.isFinite() && d > 0.0) {
                    val key = vBoundKey(col, branchVal, allCol, isUpper = true)
                    if (!liftedVBounds.contains(key)) {
                        val row = buildRealVBoundRow(
                            colRef, branchVal, r, isUpper = true, boundEff = uEff, branchBound = bHi, d = d,
                        )
                        if (row != null) {
                            if (!canLiftMore()) return
                            if (!chargeLift()) return
                            liftedVBounds.add(key)
                            liftedCount++
                            liftedRowCol.add(col)
                            liftedRowOther.add(allCol)
                            liftedRowCand.add(currentCandIdx)
                            liftedRows.add(row)
                        }
                    }
                }
            }
            if (stopped || firstSkippedLiftCand >= 0) return
            val bLo = tLo[s]
            if (bLo.isFinite() && bLo > rootLo &&
                isRealVBoundTagUseful(tLoTag[s], col, allCol, bLo - rootLo)
            ) {
                val lEff = rootLo.nextDown()
                val d = if (lEff.isFinite() && bLo > lEff) (bLo - lEff).nextDown() else Double.NaN
                if (d.isFinite() && d > 0.0) {
                    val key = vBoundKey(col, branchVal, allCol, isUpper = false)
                    if (!liftedVBounds.contains(key)) {
                        val row = buildRealVBoundRow(
                            colRef, branchVal, r, isUpper = false, boundEff = lEff, branchBound = bLo, d = d,
                        )
                        if (row != null) {
                            if (!canLiftMore()) return
                            if (!chargeLift()) return
                            liftedVBounds.add(key)
                            liftedCount++
                            liftedRowCol.add(col)
                            liftedRowOther.add(allCol)
                            liftedRowCand.add(currentCandIdx)
                            liftedRows.add(row)
                        }
                    }
                }
            }
            if (stopped || firstSkippedLiftCand >= 0) return
        }
    }

    private fun discreteColRef(col: Int): Int =
        if (col >= numInts) Term.ofLit(Lit.make(col - numInts, true)) else Term.ofIntVar(col)

    private fun isBinaryTagUseful(tag: Int): Boolean = when {
        tag == ENTRY_UNTOUCHED || tag == ENTRY_PURE_2CLAUSE -> false
        tag == ENTRY_INDIRECT -> true
        entryKind[tag] == 0 -> !rowIsAmoClique[entryIdx[tag]]
        else -> true
    }

    @Suppress("ReturnCount")
    private fun isDiscreteVBoundTagUseful(
        tag: Int,
        pCol: Int,
        yCol: Int,
        isUpper: Boolean,
        branchBound: Long,
    ): Boolean {
        if (tag == ENTRY_UNTOUCHED || tag == ENTRY_PURE_2CLAUSE) return false
        if (tag == ENTRY_INDIRECT) return true
        val delta = if (isUpper) subExactOrNull(hi[yCol], branchBound) else subExactOrNull(branchBound, lo[yCol])
        if (delta == null || delta <= 0L) return false
        val idx = entryIdx[tag]
        return when (entryKind[tag]) {
            0 -> {
                val rCols = rowCols[idx]
                val coeffs = rowCoeffs[idx]
                var aP = 0L
                var aY = 0L
                for (k in rCols.indices) {
                    if (rCols[k] == pCol) aP = coeffs[k]
                    else if (rCols[k] == yCol) aY = coeffs[k]
                }
                if (aP == 0L || aY == 0L || aP == Long.MIN_VALUE || aY == Long.MIN_VALUE) return false
                delta <= (abs(aP) - 1L) / abs(aY)
            }
            2 -> isFloatDirectCutUseful(idx, pCol, yCol, delta.toDouble())
            else -> true
        }
    }

    private fun isRealVBoundTagUseful(tag: Int, pCol: Int, yAllCol: Int, delta: Double): Boolean {
        if (tag == ENTRY_UNTOUCHED || tag == ENTRY_PURE_2CLAUSE) return false
        if (tag == ENTRY_INDIRECT) return true
        if (entryKind[tag] != 2) return true
        return isFloatDirectCutUseful(entryIdx[tag], pCol, yAllCol, delta)
    }

    private fun isFloatDirectCutUseful(h: Int, pCol: Int, yAllCol: Int, delta: Double): Boolean {
        val fCols = floatCols[h]
        val fCoeffs = floatCoeffs[h]
        var aP = 0.0
        var aY = 0.0
        for (k in fCols.indices) {
            if (fCols[k] == pCol) aP = fCoeffs[k]
            else if (fCols[k] == yAllCol) aY = fCoeffs[k]
        }
        val absAp = abs(aP)
        val absAy = abs(aY)
        if (absAp == 0.0 || absAy == 0.0) return false
        return absAy * delta < absAp * (1.0 - PROBE_REAL_MIN_REL)
    }

    private fun tryEmitBinaryImplication(col: Int, branchVal: Int, other: Int, otherVal: Int) {
        val key = binaryImplicationKey(col, branchVal, other, otherVal)
        if (existingBinaryImplications.contains(key)) return
        if (!canLiftMore()) return
        if (!chargeLift()) return
        existingBinaryImplications.add(key)
        liftedCount++
        if (col >= numInts && other >= numInts) {
            val litP = Lit.make(col - numInts, branchVal == 0)
            val litQ = Lit.make(other - numInts, otherVal == 1)
            liftedClauses.add(Clause(intArrayOf(litP, litQ)))
            liftedClauseCand.add(currentCandIdx)
        } else {
            val row = binaryImplicationRow(discreteColRef(col), branchVal, discreteColRef(other), otherVal)
            liftedRowCol.add(col)
            liftedRowOther.add(other)
            liftedRowCand.add(currentCandIdx)
            liftedRows.add(row)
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

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    fun commitToMatrix(target: PresolveMatrix, control: ExecutionControl, startVar: Int): CommitOutcome {
        var changed = false
        for (b in 0 until numBools) {
            val col = numInts + b
            if (fixed(col)) {
                if (target.pinBool(b, lo[col] == 1L, control)) changed = true
                if (target.infeasible) return CommitOutcome(changed = true, earliestUncommitted = -1)
            }
        }
        for (v in 0 until numInts) {
            if (!loOpen[v]) {
                if (target.tightenIntLower(v, lo[v], control)) changed = true
                if (target.infeasible) return CommitOutcome(changed = true, earliestUncommitted = -1)
            }
            if (!hiOpen[v]) {
                if (target.tightenIntUpper(v, hi[v], control)) changed = true
                if (target.infeasible) return CommitOutcome(changed = true, earliestUncommitted = -1)
            }
        }
        val targetCols = target.columns
        var earliestUncommitted = -1
        for (i in liftedClauses.indices) {
            if (target.infeasible) return CommitOutcome(changed = true, earliestUncommitted = -1)
            if (control()) {
                earliestUncommitted = liftedClauseCand[i]
                break
            }
            val clause = liftedClauses[i]
            val b0 = Lit.variable(clause.literals[0])
            val b1 = Lit.variable(clause.literals[1])
            if (targetCols.isBoolPinned(b0) || targetCols.isBoolPinned(b1) ||
                targetCols.isBoolEliminated(b0) || targetCols.isBoolEliminated(b1)
            ) {
                continue
            }
            target.addFactor(clause, implied = true, control = control)
            changed = true
        }
        for (i in liftedRows.indices) {
            if (target.infeasible) return CommitOutcome(changed = true, earliestUncommitted = -1)
            if (control()) {
                val cand = liftedRowCand[i]
                earliestUncommitted = if (earliestUncommitted < 0) {
                    cand
                } else {
                    earlierInSweep(earliestUncommitted, cand, startVar, numDiscrete)
                }
                break
            }
            val pCol = liftedRowCol[i]
            val oCol = liftedRowOther[i]
            if (isTargetColFixedOrEliminated(targetCols, pCol) || isTargetColFixedOrEliminated(targetCols, oCol)) {
                continue
            }
            target.addRow(liftedRows[i], implied = true, foldSingleVar = false, control = control)
            changed = true
        }
        // Real intervals stay private to the probe workspace for refutation and Boolean/integer
        // tightening: outward-rounded binary64 endpoints inject 53-bit denominators into exact
        // models and disrupt LP scaling on epigraph real columns without shrinking the relaxation.
        return CommitOutcome(changed, earliestUncommitted)
    }

    private fun isTargetColFixedOrEliminated(targetCols: MatrixColumns, allCol: Int): Boolean = when {
        allCol < numInts -> targetCols.isIntFixed(allCol)
        allCol < numDiscrete -> {
            val b = allCol - numInts
            targetCols.isBoolPinned(b) || targetCols.isBoolEliminated(b)
        }
        else -> targetCols.isRealEliminated(allCol - numDiscrete)
    }

    private companion object {
        const val PROBE_INFEASIBLE = -1
        const val PROBE_INTERRUPTED = 0
        const val PROBE_COMPLETE = 1
        const val ENTRY_UNTOUCHED = -3
        const val ENTRY_PURE_2CLAUSE = -2
        const val ENTRY_INDIRECT = -1
    }
}

// Single-branch implication lifter for finite BakedProblem probing (`sweepBooleanProbes`), funded by the pass budget
// and bounded per invocation by a resumable slice.
@Suppress("LongParameterList")
private class FiniteProbeLifter private constructor(
    private val numInts: Int,
    private val hasNonBinaryFactor: Boolean,
    private val existingBinaryImplications: LongHashSet,
    private val existingDirectPairs: LongHashSet,
    private val singleTermGuardedPairs: LongHashSet,
    private val liftedVBounds: LongHashSet,
    private val liftSlice: Int,
) {
    private val liftedClauses = ArrayList<Clause>()
    private val liftedClauseCand = IntArrayList()
    private val liftedRowBool = IntArrayList()
    private val liftedRowInt = IntArrayList()
    private val liftedRows = ArrayList<MatrixRow>()
    private var liftedCount = 0
    var firstInterruptedVar: Int = -1
        private set

    private fun canLiftMore(v: Int): Boolean {
        if (liftedCount < liftSlice) return true
        if (firstInterruptedVar < 0) firstInterruptedVar = v
        return false
    }

    fun liftCandidate(
        v: Int,
        whenTrue: PropagationResult.Implied,
        whenFalse: PropagationResult.Implied,
        domains: Array<IntDomain>,
        matrix: PresolveMatrix,
        control: ExecutionControl,
    ) {
        if (firstInterruptedVar >= 0 || matrix.columns.isBoolPinned(v)) return
        liftBranch(v, branchVal = 1, implied = whenTrue, domains = domains, matrix = matrix, control = control)
        if (firstInterruptedVar >= 0) return
        liftBranch(v, branchVal = 0, implied = whenFalse, domains = domains, matrix = matrix, control = control)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun liftBranch(
        v: Int,
        branchVal: Int,
        implied: PropagationResult.Implied,
        domains: Array<IntDomain>,
        matrix: PresolveMatrix,
        control: ExecutionControl,
    ) {
        val pCol = numInts + v
        val pRef = Term.ofLit(Lit.make(v, true))
        val cols = matrix.columns
        if (hasNonBinaryFactor) {
            for (i in implied.boolKeys.indices) {
                control.charge(DEFAULT_PASS_WORK_WEIGHT)
                if (control()) {
                    firstInterruptedVar = v
                    return
                }
                val z = implied.boolKeys[i]
                val zVal = implied.boolValues[i]
                if (z == v || cols.isBoolPinned(z)) continue
                val oCol = numInts + z
                if (existingDirectPairs.contains(packUnorderedPair(pCol, oCol))) continue
                val key = binaryImplicationKey(pCol, branchVal, oCol, if (zVal) 1 else 0)
                if (!existingBinaryImplications.contains(key)) {
                    if (!canLiftMore(v)) return
                    control.charge(PROBE_LIFT_WORK_WEIGHT)
                    if (control()) {
                        firstInterruptedVar = v
                        return
                    }
                    existingBinaryImplications.add(key)
                    liftedCount++
                    liftedClauses.add(Clause(intArrayOf(Lit.make(v, branchVal == 0), Lit.make(z, zVal))))
                    liftedClauseCand.add(v)
                }
            }
        }
        for (i in implied.intKeys.indices) {
            control.charge(DEFAULT_PASS_WORK_WEIGHT)
            if (control()) {
                firstInterruptedVar = v
                return
            }
            val y = implied.intKeys[i]
            val value = implied.intValues[i]
            if (!tryLiftIntBounds(pCol, pRef, branchVal, y, value, value, domains[y], implied, matrix, control)) {
                firstInterruptedVar = v
                return
            }
        }
        val maxKeys = implied.deductions.intMaxKeys
        val maxVals = implied.deductions.intMaxValues
        for (i in maxKeys.indices) {
            control.charge(DEFAULT_PASS_WORK_WEIGHT)
            if (control()) {
                firstInterruptedVar = v
                return
            }
            val y = maxKeys[i]
            if (!tryLiftIntBounds(pCol, pRef, branchVal, y, null, maxVals[i], domains[y], implied, matrix, control)) {
                firstInterruptedVar = v
                return
            }
        }
        val minKeys = implied.deductions.intMinKeys
        val minVals = implied.deductions.intMinValues
        for (i in minKeys.indices) {
            control.charge(DEFAULT_PASS_WORK_WEIGHT)
            if (control()) {
                firstInterruptedVar = v
                return
            }
            val y = minKeys[i]
            if (!tryLiftIntBounds(pCol, pRef, branchVal, y, minVals[i], null, domains[y], implied, matrix, control)) {
                firstInterruptedVar = v
                return
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun tryLiftIntBounds(
        pCol: Int,
        pRef: Int,
        branchVal: Int,
        y: Int,
        newMin: Long?,
        newMax: Long?,
        domain: IntDomain,
        implied: PropagationResult.Implied,
        matrix: PresolveMatrix,
        control: ExecutionControl,
    ): Boolean {
        if (domain.isFixed) return true
        if (existingDirectPairs.contains(packUnorderedPair(pCol, y))) return true
        if (matrix.occurrences.intDegree(y) == 1 && isDominatedSingleGuardedInt(y, implied)) return true
        val v = pCol - numInts
        val isBinary = domain.min == 0L && domain.max == 1L
        if (isBinary && newMin != null && newMax != null && newMin == newMax && (newMin == 0L || newMin == 1L)) {
            val key = binaryImplicationKey(pCol, branchVal, y, newMin.toInt())
            if (!existingBinaryImplications.contains(key)) {
                if (!canLiftMore(v)) return false
                control.charge(PROBE_LIFT_WORK_WEIGHT)
                if (control()) return false
                existingBinaryImplications.add(key)
                liftedCount++
                val row = binaryImplicationRow(pRef, branchVal, Term.ofIntVar(y), newMin.toInt())
                liftedRowBool.add(v)
                liftedRowInt.add(y)
                liftedRows.add(row)
            }
            return true
        }
        if (newMax != null && newMax < domain.max) {
            val d = subExactOrNull(domain.max, newMax)
            if (d != null && d > 0L) {
                val key = vBoundKey(pCol, branchVal, y, isUpper = true)
                if (!liftedVBounds.contains(key)) {
                    if (!canLiftMore(v)) return false
                    control.charge(PROBE_LIFT_WORK_WEIGHT)
                    if (control()) return false
                    liftedVBounds.add(key)
                    liftedCount++
                    liftedRowBool.add(v)
                    liftedRowInt.add(y)
                    liftedRows.add(
                        intVBoundRow(
                            pRef, branchVal, y, isUpper = true,
                            rootBound = domain.max, branchBound = newMax, d = d,
                        ),
                    )
                }
            }
        }
        if (newMin != null && newMin > domain.min) {
            val d = subExactOrNull(newMin, domain.min)
            if (d != null && d > 0L) {
                val key = vBoundKey(pCol, branchVal, y, isUpper = false)
                if (!liftedVBounds.contains(key)) {
                    if (!canLiftMore(v)) return false
                    control.charge(PROBE_LIFT_WORK_WEIGHT)
                    if (control()) return false
                    liftedVBounds.add(key)
                    liftedCount++
                    liftedRowBool.add(v)
                    liftedRowInt.add(y)
                    liftedRows.add(
                        intVBoundRow(
                            pRef, branchVal, y, isUpper = false,
                            rootBound = domain.min, branchBound = newMin, d = d,
                        ),
                    )
                }
            }
        }
        return true
    }

    private fun isDominatedSingleGuardedInt(y: Int, implied: PropagationResult.Implied): Boolean {
        for (i in implied.boolKeys.indices) {
            if (singleTermGuardedPairs.contains(packOrderedPair(implied.boolKeys[i], y))) return true
        }
        return false
    }

    @Suppress("ReturnCount")
    fun commit(matrix: PresolveMatrix, control: ExecutionControl, startVar: Int, numBools: Int): CommitOutcome {
        var changed = false
        val cols = matrix.columns
        var earliestUncommitted = -1
        for (i in liftedClauses.indices) {
            if (matrix.infeasible) return CommitOutcome(changed = true, earliestUncommitted = -1)
            if (control()) {
                earliestUncommitted = liftedClauseCand[i]
                break
            }
            val clause = liftedClauses[i]
            val b0 = Lit.variable(clause.literals[0])
            val b1 = Lit.variable(clause.literals[1])
            if (cols.isBoolPinned(b0) || cols.isBoolPinned(b1) ||
                cols.isBoolEliminated(b0) || cols.isBoolEliminated(b1)
            ) {
                continue
            }
            matrix.addFactor(clause, implied = true, control = control)
            changed = true
        }
        for (i in liftedRows.indices) {
            if (matrix.infeasible) return CommitOutcome(changed = true, earliestUncommitted = -1)
            if (control()) {
                val cand = liftedRowBool[i]
                earliestUncommitted = if (earliestUncommitted < 0) {
                    cand
                } else {
                    earlierInSweep(earliestUncommitted, cand, startVar, numBools)
                }
                break
            }
            val b = liftedRowBool[i]
            val y = liftedRowInt[i]
            if (cols.isBoolPinned(b) || cols.isBoolEliminated(b) || cols.isIntFixed(y)) continue
            matrix.addRow(liftedRows[i], implied = true, foldSingleVar = false, control = control)
            changed = true
        }
        return CommitOutcome(changed, earliestUncommitted)
    }

    companion object {
        @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
        fun build(matrix: PresolveMatrix, control: ExecutionControl): FiniteProbeLifter? {
            val numInts = matrix.numIntVars
            val maxAmoPairSize = matrix.tuning.probeMaxAmoPairSize
            val existingBinary = LongHashSet()
            val existingDirect = LongHashSet()
            val existingVBounds = LongHashSet()
            val singleTermGuarded = LongHashSet()
            var hasNonBinary = false
            PresolveScan(control).use { scan ->
                for (slot in 0 until matrix.slotCount) {
                    scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                    if (scan.poll()) return null
                    if (!matrix.isLive(slot)) continue
                    val row = matrix.rowOrNull(slot)
                    if (row != null) {
                        hasNonBinary = true
                        if (row.isUnconditional && row.size == 2) {
                            val c0 = termToDiscreteOrNeg(row.refs[0], numInts)
                            val c1 = termToDiscreteOrNeg(row.refs[1], numInts)
                            if (c0 >= 0 && c1 >= 0) {
                                if (matrix.isImplied(slot) && row is MatrixRow.LongRow && !row.excluded) {
                                    recordImpliedTwoVar(
                                        c0, c1, row, matrix.columns, numInts,
                                        existingBinary, existingVBounds, existingDirect,
                                    )
                                } else {
                                    existingDirect.add(packUnorderedPair(c0, c1))
                                }
                            }
                        } else if (!row.isUnconditional) {
                            val gCol = numInts + row.activator
                            for (k in 0 until row.size) {
                                scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                                if (scan.poll()) return null
                                val c = termToDiscreteOrNeg(row.refs[k], numInts)
                                if (c >= 0) existingDirect.add(packUnorderedPair(gCol, c))
                            }
                            if (row.size == 1 && Term.isInt(row.refs[0])) {
                                singleTermGuarded.add(packOrderedPair(row.activator, Term.intVar(row.refs[0])))
                            }
                        } else if (row.isUnconditional && row is MatrixRow.LongRow &&
                            row.size in 3..maxAmoPairSize && !row.hasReals
                        ) {
                            if (!recordSmallAmoPairs(row, matrix.columns, numInts, existingDirect, scan)) return null
                        }
                        continue
                    }
                    val factor = matrix.factorOrNull(slot) ?: continue
                    if (factor is Clause) {
                        if (factor.literals.size == 2) {
                            val l0 = factor.literals[0]
                            val l1 = factor.literals[1]
                            val c0 = binaryLitCode(numInts + Lit.variable(l0), Lit.isPositive(l0))
                            val c1 = binaryLitCode(numInts + Lit.variable(l1), Lit.isPositive(l1))
                            existingBinary.add(packUnorderedPair(c0, c1))
                        } else {
                            hasNonBinary = true
                        }
                    } else {
                        hasNonBinary = true
                        if (factor is Linear && factor.isImplied && factor.activatorLit != Lit.NONE) {
                            val gVar = Lit.variable(factor.activatorLit)
                            val gCol = numInts + gVar
                            for (v in factor.intVars) {
                                scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                                if (scan.poll()) return null
                                existingDirect.add(packUnorderedPair(gCol, v))
                            }
                            for (b in factor.boolVars) {
                                if (b == gVar) continue
                                scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                                if (scan.poll()) return null
                                existingDirect.add(packUnorderedPair(gCol, numInts + b))
                            }
                            if (factor.intVars.size == 1 && factor.boolVars.size == 1) {
                                singleTermGuarded.add(packOrderedPair(gVar, factor.intVars[0]))
                            }
                        }
                        for (imp in factor.impliedLinearRows) {
                            scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                            if (scan.poll()) return null
                            if (imp.activator == LinearRow.ALWAYS && imp.size == 2) {
                                val c0 = termToDiscreteOrNeg(imp.ref(0), numInts)
                                val c1 = termToDiscreteOrNeg(imp.ref(1), numInts)
                                if (c0 >= 0 && c1 >= 0) existingDirect.add(packUnorderedPair(c0, c1))
                            } else if (imp.activator != LinearRow.ALWAYS) {
                                val gCol = numInts + imp.activator
                                for (k in 0 until imp.size) {
                                    scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                                    if (scan.poll()) return null
                                    val c = termToDiscreteOrNeg(imp.ref(k), numInts)
                                    if (c >= 0) existingDirect.add(packUnorderedPair(gCol, c))
                                }
                                if (imp.size == 1 && Term.isInt(imp.ref(0))) {
                                    singleTermGuarded.add(packOrderedPair(imp.activator, Term.intVar(imp.ref(0))))
                                }
                            }
                        }
                    }
                }
                if (scan.stopped) return null
            }
            return FiniteProbeLifter(
                numInts = numInts,
                hasNonBinaryFactor = hasNonBinary,
                existingBinaryImplications = existingBinary,
                existingDirectPairs = existingDirect,
                singleTermGuardedPairs = singleTermGuarded,
                liftedVBounds = existingVBounds,
                liftSlice = matrix.tuning.probeLiftSlice(matrix.liveSlotCount),
            )
        }

        @Suppress("LongParameterList")
        private fun recordImpliedTwoVar(
            c0: Int,
            c1: Int,
            row: MatrixRow.LongRow,
            cols: MatrixColumns,
            numInts: Int,
            existingBinary: LongHashSet,
            existingVBounds: LongHashSet,
            existingDirect: LongHashSet,
        ) {
            val b0 = isBinaryDiscreteCol(c0, cols, numInts)
            val b1 = isBinaryDiscreteCol(c1, cols, numInts)
            when {
                b0 && b1 -> {
                    if (row.hasUpper) {
                        recordLongBinaryPairHalf(c0, c1, row.coeffs[0], row.coeffs[1], row.upper, 1L, existingBinary)
                    }
                    if (row.hasLower) {
                        recordLongBinaryPairHalf(c0, c1, row.coeffs[0], row.coeffs[1], row.lower, -1L, existingBinary)
                    }
                }
                b0 != b1 -> {
                    val pCol = if (b0) c0 else c1
                    val yCol = if (b0) c1 else c0
                    val aP = if (b0) row.coeffs[0].toDouble() else row.coeffs[1].toDouble()
                    val aY = if (b0) row.coeffs[1].toDouble() else row.coeffs[0].toDouble()
                    if (row.hasUpper) recordVBoundHalf(pCol, yCol, aP, aY, 1.0, existingVBounds)
                    if (row.hasLower) recordVBoundHalf(pCol, yCol, aP, aY, -1.0, existingVBounds)
                }
                else -> existingDirect.add(packUnorderedPair(c0, c1))
            }
        }

        private fun isBinaryDiscreteCol(col: Int, cols: MatrixColumns, numInts: Int): Boolean =
            if (col >= numInts) {
                !cols.isBoolPinned(col - numInts)
            } else {
                cols.isIntClosed(col) && cols.intLower(col) == 0L && cols.intUpper(col) == 1L
            }

        @Suppress("ReturnCount")
        private fun recordSmallAmoPairs(
            row: MatrixRow.LongRow,
            cols: MatrixColumns,
            numInts: Int,
            existingDirect: LongHashSet,
            scan: PresolveScan,
        ): Boolean {
            val rCols = IntArray(row.size) { k ->
                val c = termToDiscreteOrNeg(row.refs[k], numInts)
                if (c < 0) return true
                if (c < numInts && (!cols.isIntClosed(c) || cols.intLower(c) != 0L || cols.intUpper(c) != 1L)) {
                    return true
                }
                if (row.coeffs[k] != 1L && row.coeffs[k] != -1L) return true
                c
            }
            val upperAmo = row.hasUpper && isUnitAmoSide(row.coeffs, row.upper, 1L)
            val lowerAmo = row.hasLower && isUnitAmoSide(row.coeffs, row.lower, -1L)
            if (!upperAmo && !lowerAmo) return true
            for (i in rCols.indices) {
                for (j in i + 1 until rCols.size) {
                    scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                    if (scan.poll()) return false
                    existingDirect.add(packUnorderedPair(rCols[i], rCols[j]))
                }
            }
            return true
        }

        private fun isUnitAmoSide(coeffs: LongArray, rhs: Long, sign: Long): Boolean {
            var minAct = 0L
            for (a in coeffs) {
                if (a * sign < 0L) minAct--
            }
            val signedRhs = if (sign > 0L) rhs else if (rhs == Long.MIN_VALUE) return false else -rhs
            return signedRhs == minAct + 1L
        }

        private fun termToDiscreteOrNeg(ref: Int, numInts: Int): Int = when {
            Term.isInt(ref) -> Term.intVar(ref)
            Term.isBool(ref) -> numInts + Lit.variable(Term.lit(ref))
            else -> -1
        }
    }
}

private class CommitOutcome(
    val changed: Boolean,
    val earliestUncommitted: Int,
)

private fun earlierInSweep(a: Int, b: Int, start: Int, total: Int): Int {
    if (total <= 0) return minOf(a, b)
    val offA = if (a >= total) total else (a - start + total) % total
    val offB = if (b >= total) total else (b - start + total) % total
    return if (offA <= offB) a else b
}

private fun earliestResumeCandidate(
    nextVar: Int,
    firstSkipped: Int,
    earliestUncommitted: Int,
    start: Int,
    total: Int,
): Int {
    var best = nextVar
    if (firstSkipped >= 0) best = earlierInSweep(best, firstSkipped, start, total)
    if (earliestUncommitted >= 0) best = earlierInSweep(best, earliestUncommitted, start, total)
    return best
}

private fun packOrderedPair(a: Int, b: Int): Long =
    (a.toLong() shl 32) or (b.toLong() and 0xFFFF_FFFFL)

private fun packUnorderedPair(a: Int, b: Int): Long =
    if (a <= b) packOrderedPair(a, b) else packOrderedPair(b, a)

private fun binaryLitCode(col: Int, positive: Boolean): Int =
    (col shl 1) or (if (positive) 1 else 0)

// Contrapositive-invariant key for `col = branchVal => other = otherVal`, matching 2-clause `(litP v litQ)`.
private fun binaryImplicationKey(col: Int, branchVal: Int, other: Int, otherVal: Int): Long =
    packUnorderedPair(
        binaryLitCode(col, positive = branchVal == 0),
        binaryLitCode(other, positive = otherVal == 1),
    )

private fun vBoundKey(pCol: Int, branchVal: Int, targetAllCol: Int, isUpper: Boolean): Long =
    packOrderedPair((pCol shl 1) or branchVal, (targetAllCol shl 1) or (if (isUpper) 1 else 0))

@Suppress("LongParameterList")
private fun recordLongBinaryPairHalf(
    c0: Int,
    c1: Int,
    a0: Long,
    a1: Long,
    rhs: Long,
    sign: Long,
    existingBinary: LongHashSet,
) {
    val s0: Long
    val s1: Long
    val b: Long
    if (sign > 0L) {
        s0 = a0
        s1 = a1
        b = rhs
    } else {
        if (a0 == Long.MIN_VALUE || a1 == Long.MIN_VALUE || rhs == Long.MIN_VALUE) return
        s0 = -a0
        s1 = -a1
        b = -rhs
    }
    val forbids11 = try {
        addExact(s0, s1) > b
    } catch (_: CheckedLongOverflowException) {
        s0 > 0L && s1 > 0L
    }
    if (forbids11) existingBinary.add(binaryImplicationKey(c0, 1, c1, 0))
    if (s0 > b) existingBinary.add(binaryImplicationKey(c0, 1, c1, 1))
    if (s1 > b) existingBinary.add(binaryImplicationKey(c0, 0, c1, 0))
    if (0L > b) existingBinary.add(binaryImplicationKey(c0, 0, c1, 1))
}

@Suppress("LongParameterList")
private fun recordBinaryPairHalf(
    c0: Int,
    c1: Int,
    s0: Double,
    s1: Double,
    rhs: Double,
    existingBinary: LongHashSet,
) {
    if (s0 + s1 > rhs) existingBinary.add(binaryImplicationKey(c0, 1, c1, 0))
    if (s0 > rhs) existingBinary.add(binaryImplicationKey(c0, 1, c1, 1))
    if (s1 > rhs) existingBinary.add(binaryImplicationKey(c0, 0, c1, 0))
    if (0.0 > rhs) existingBinary.add(binaryImplicationKey(c0, 0, c1, 1))
}

@Suppress("LongParameterList")
private fun recordVBoundHalf(
    pCol: Int,
    yCol: Int,
    aP: Double,
    aY: Double,
    sign: Double,
    existingVBounds: LongHashSet,
) {
    val sP = sign * aP
    val sY = sign * aY
    if (sP == 0.0 || sY == 0.0) return
    existingVBounds.add(vBoundKey(pCol, if (sP > 0.0) 1 else 0, yCol, isUpper = sY > 0.0))
}

private fun binaryImplicationRow(pRef: Int, branchVal: Int, qRef: Int, otherVal: Int): MatrixRow = when {
    branchVal == 1 && otherVal == 0 -> MatrixRow.ofLong(
        refs = intArrayOf(pRef, qRef),
        coeffs = longArrayOf(1L, 1L),
        hasLower = false,
        lower = 0L,
        hasUpper = true,
        upper = 1L,
    )
    branchVal == 1 && otherVal == 1 -> MatrixRow.ofLong(
        refs = intArrayOf(pRef, qRef),
        coeffs = longArrayOf(1L, -1L),
        hasLower = false,
        lower = 0L,
        hasUpper = true,
        upper = 0L,
    )
    branchVal == 0 && otherVal == 0 -> MatrixRow.ofLong(
        refs = intArrayOf(pRef, qRef),
        coeffs = longArrayOf(-1L, 1L),
        hasLower = false,
        lower = 0L,
        hasUpper = true,
        upper = 0L,
    )
    else -> MatrixRow.ofLong(
        refs = intArrayOf(pRef, qRef),
        coeffs = longArrayOf(1L, 1L),
        hasLower = true,
        lower = 1L,
        hasUpper = false,
        upper = 0L,
    )
}

@Suppress("LongParameterList")
private fun intVBoundRow(
    pRef: Int,
    branchVal: Int,
    yIntVar: Int,
    isUpper: Boolean,
    rootBound: Long,
    branchBound: Long,
    d: Long,
): MatrixRow {
    val yRef = Term.ofIntVar(yIntVar)
    return if (isUpper) {
        if (branchVal == 1) {
            MatrixRow.ofLong(intArrayOf(yRef, pRef), longArrayOf(1L, d), false, 0L, true, rootBound)
        } else {
            MatrixRow.ofLong(intArrayOf(yRef, pRef), longArrayOf(1L, -d), false, 0L, true, branchBound)
        }
    } else {
        if (branchVal == 1) {
            MatrixRow.ofLong(intArrayOf(yRef, pRef), longArrayOf(1L, -d), true, rootBound, false, 0L)
        } else {
            MatrixRow.ofLong(intArrayOf(yRef, pRef), longArrayOf(1L, d), true, branchBound, false, 0L)
        }
    }
}

@Suppress("LongParameterList")
private fun buildRealVBoundRow(
    pRef: Int,
    branchVal: Int,
    realVar: Int,
    isUpper: Boolean,
    boundEff: Double,
    branchBound: Double,
    d: Double,
): MatrixRow.DoubleRow? {
    val yRef = Term.ofRealVar(realVar)
    return if (isUpper) {
        if (branchVal == 1) {
            val rhs = maxOf(boundEff, (branchBound + d).nextUp()).nextUp()
            if (!rhs.isFinite()) return null
            MatrixRow.ofDouble(intArrayOf(yRef, pRef), doubleArrayOf(1.0, d), Double.NEGATIVE_INFINITY, rhs)
        } else {
            val rhs = maxOf(branchBound, (boundEff - d).nextUp()).nextUp()
            if (!rhs.isFinite()) return null
            MatrixRow.ofDouble(intArrayOf(yRef, pRef), doubleArrayOf(1.0, -d), Double.NEGATIVE_INFINITY, rhs)
        }
    } else {
        if (branchVal == 1) {
            val lhs = minOf(boundEff, (branchBound - d).nextDown()).nextDown()
            if (!lhs.isFinite()) return null
            MatrixRow.ofDouble(intArrayOf(yRef, pRef), doubleArrayOf(1.0, -d), lhs, Double.POSITIVE_INFINITY)
        } else {
            val lhs = minOf(branchBound, (boundEff + d).nextDown()).nextDown()
            if (!lhs.isFinite()) return null
            MatrixRow.ofDouble(intArrayOf(yRef, pRef), doubleArrayOf(1.0, d), lhs, Double.POSITIVE_INFINITY)
        }
    }
}
