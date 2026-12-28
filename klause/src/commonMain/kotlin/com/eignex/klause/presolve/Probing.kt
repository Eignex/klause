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

internal object Probing {

    // The result when there is nothing to probe or no budget to do it with, null when probing should run.
    private fun withoutProbing(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        resume: PassResume,
        control: ExecutionControl,
        secondaryResume: PassResume? = null,
    ): MatrixPassResult? {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (resume.nextIndex == 0 &&
            (secondaryResume == null || secondaryResume.nextIndex == 0) &&
            matrix.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true)
        ) {
            return MatrixPassResult.UNCHANGED
        }
        return if (control()) MatrixPassResult.INTERRUPTED else null
    }

    private fun refuted(matrix: PresolveMatrix, cursor: MatrixChangeCursor, resume: PassResume): MatrixPassResult {
        resume.clear()
        matrix.syncCursor(cursor)
        return MatrixPassResult.REFUTED
    }

    // Interval/open-range probing directly on PresolveMatrix across Bool, binary Int, Int, and Real columns.
    // Reads live MatrixRows, Clauses, and non-linear impliedLinearRows, tightening matrix.columns in place
    // and lifting non-redundant single-branch implications into implied binary conflicts and variable-bound rows.
    fun probeIntervalOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        control: ExecutionControl = ExecutionControl.Never,
        resume: PassResume = PassResume(),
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
            return refuted(matrix, cursor, resume)
        }
        val totalCandidates = matrix.numBoolVars + matrix.numIntVars
        val startVar = resume.nextIndex.coerceIn(0, totalCandidates)
        val wrap = startVar > 0 && !resume.unchangedSinceStop(matrix, bools = true, ints = true, reals = true)
        val nextVar = probe.probeAll(startVar, wrap)
        if (nextVar < 0) {
            matrix.markInfeasible()
            return refuted(matrix, cursor, resume)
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
        resume: PassResume = PassResume(),
        realResume: PassResume = PassResume(),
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
                    return refuted(matrix, cursor, resume)
                }
                LocalProbeView.Interrupted -> {
                    return MatrixPassResult.INTERRUPTED
                }
            }
            val startVar = resume.nextIndex.coerceIn(0, matrix.numBoolVars)
            val wrap = startVar > 0 && !resume.unchangedSinceStop(matrix, bools = true, ints = true, reals = true)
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
                    return refuted(matrix, cursor, resume)
                }
                if (domainsChanged) {
                    for (v in domains.indices) {
                        if (matrix.restrictIntDomain(v, domains[v], control)) changed = true
                        if (matrix.infeasible) {
                            return refuted(matrix, cursor, resume)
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
            resume.recordStop(matrix, stoppedNextVar ?: resume.nextIndex, matrix.numBoolVars)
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

    // Funded by the pass work budget and bounded per invocation by a resumable slice.
    private val implications = ProbeImplications(
        numInts, numBools, matrix.tuning.probeLiftSlice(matrix.liveSlotCount), ::chargeLift,
    )
    private var currentCandIdx = 0
    val firstSkippedLiftCand: Int get() = implications.firstSkipped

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
        if (lits.size == 2) implications.recordBinaryClause(lits[0], lits[1])
        val idx = clauseCols.size
        clauseCols.add(cCols)
        clausePos.add(cPos)
        entryKind.add(1)
        entryIdx.add(idx)
    }

    private fun recordDirectPairFromRow(rCols: IntArray, guard: Int) {
        if (guard < 0 && rCols.size == 2) {
            implications.recordPair(rCols[0], rCols[1])
        } else if (guard >= 0) {
            for (c in rCols) {
                if (!visit()) return
                implications.recordPair(guard, c)
            }
        }
    }

    private fun recordLongRowPairs(rCols: IntArray, guard: Int, implied: Boolean, row: MatrixRow.LongRow) {
        if (implied && guard < 0 && rCols.size == 2 && !row.excluded) {
            val (c0, c1) = rCols
            implications.recordImpliedRow(c0, c1, isBinaryCandidateCol(c0), isBinaryCandidateCol(c1), row)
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
            val (c0, c1) = fCols
            implications.recordImpliedRow(
                c0,
                c1,
                binary0 = c0 < numDiscrete && isBinaryCandidateCol(c0),
                binary1 = c1 < numDiscrete && isBinaryCandidateCol(c1),
                a0 = fCoeffs[0],
                a1 = fCoeffs[1],
                lower = loBound,
                upper = hiBound,
            )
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
        if (currentProbeCol >= 0 && i != currentProbeCol) tagBranch(branchStamp, branchLoTag, branchHiTag, i)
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
        if (currentProbeCol >= 0 && i != currentProbeCol) tagBranch(branchStamp, branchHiTag, branchLoTag, i)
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
        if (currentProbeCol >= 0) tagBranch(realBranchStamp, realBranchLoTag, realBranchHiTag, r)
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
        if (currentProbeCol >= 0) tagBranch(realBranchStamp, realBranchHiTag, realBranchLoTag, r)
        enqueue(numDiscrete + r)
    }

    // Records the current entry behind the endpoint of column `i` that moved.
    @Suppress("NOTHING_TO_INLINE") // Every bound move of a probe runs this.
    private inline fun tagBranch(stamps: IntArray, moved: IntArray, opposite: IntArray, i: Int) {
        if (stamps[i] != branchId) {
            stamps[i] = branchId
            opposite[i] = ENTRY_UNTOUCHED
        }
        moved[i] = currentTag
    }

    private fun branchTag(stamps: IntArray, tags: IntArray, i: Int): Int =
        if (stamps[i] == branchId) tags[i] else ENTRY_UNTOUCHED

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
        val least = RowActivityEnd(n)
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
            least.add(k, contrib, boundSlack = 0.0)
            if (least.isOpen) return
        }
        val baseSlack = if (relaxed) maxOf(absTol * effScale, relTol * abs(rhs)) else 0.0
        val totalSlack = if (relaxed) baseSlack + relTol * least.magnitude else 0.0
        if (least.outward(gamma, sign = -1.0) > rhs + totalSlack) {
            if (guardFree) {
                if (floatGuardValue[h] == 1L) setHi(guard, 0L) else setLo(guard, 1L)
            } else {
                conflict = true
            }
            return
        }
        if (!guardActive) return
        val remainder = DoubleArray(4)
        for (k in least.tightenable) {
            if (conflict) return
            val a = sign * fCoeffs[k]
            if (a == 0.0) continue
            least.remainderWithout(k, remainder)
            val otherMin = remainder[0]
            val otherAbs = remainder[1]
            if (!otherMin.isFinite()) continue
            val remErr = gamma * (remainder[3] + abs(rhs)) + RELAXED_ROUNDING_ERROR_FLOOR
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
    private val whenTrue = BranchIntervals()

    private val falseStamp = IntArray(numDiscrete)
    private val falseRealStamp = IntArray(numReals)
    private val whenFalse = BranchIntervals()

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
        val next = probeRange(start, total)
        if (next < total || stopped || !wrap) return next
        val wrapped = probeRange(0, start)
        return if (wrapped < start || stopped) wrapped else total
    }

    // As [probeAll], where only a stop during the last candidate also returns `until`.
    private fun probeRange(from: Int, until: Int): Int {
        var idx = from
        while (idx < until) {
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
            if (checkStop()) return idx
        }
        return until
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
        whenTrue.clear()
        for (k in dMark until trail.size) {
            if (!visit()) return
            val col = trail[k] ushr 2
            if (stamp[col] == probeId) continue
            stamp[col] = probeId
            slot[col] = whenTrue.cols.size
            whenTrue.addDiscrete(
                col, branchTag(branchStamp, branchLoTag, col), branchTag(branchStamp, branchHiTag, col),
            )
        }
        for (k in rMark until realTrail.size) {
            if (!visit()) return
            val r = realTrail[k] ushr 1
            if (realStamp[r] == probeId) continue
            realStamp[r] = probeId
            realSlot[r] = whenTrue.reals.size
            whenTrue.addReal(
                r, branchTag(realBranchStamp, realBranchLoTag, r), branchTag(realBranchStamp, realBranchHiTag, r),
            )
        }
    }

    private fun recordFalseTouched(dMark: Int, rMark: Int) {
        whenFalse.clear()
        for (k in dMark until trail.size) {
            val col = trail[k] ushr 2
            if (col == currentProbeCol || falseStamp[col] == probeId) continue
            val lTag = branchTag(branchStamp, branchLoTag, col)
            val hTag = branchTag(branchStamp, branchHiTag, col)
            if (isClauseOnly(lTag) && isClauseOnly(hTag)) continue
            if (!visit()) return
            falseStamp[col] = probeId
            whenFalse.addDiscrete(col, lTag, hTag)
        }
        for (k in rMark until realTrail.size) {
            val r = realTrail[k] ushr 1
            if (falseRealStamp[r] == probeId) continue
            val lTag = branchTag(realBranchStamp, realBranchLoTag, r)
            val hTag = branchTag(realBranchStamp, realBranchHiTag, r)
            if (lTag == ENTRY_UNTOUCHED && hTag == ENTRY_UNTOUCHED) continue
            if (!visit()) return
            falseRealStamp[r] = probeId
            whenFalse.addReal(r, lTag, hTag)
        }
    }

    // An endpoint that did not move, or moved through binary clauses alone.
    private fun isClauseOnly(tag: Int): Boolean = tag == ENTRY_UNTOUCHED || tag == ENTRY_PURE_2CLAUSE

    // The columns one branch moved, the interval it left each at and the entry behind each endpoint.
    private inner class BranchIntervals {
        val cols = IntArrayList()
        val lower = LongArrayList()
        val upper = LongArrayList()
        val lowerOpen = DynamicBits()
        val upperOpen = DynamicBits()
        val lowerTag = IntArrayList()
        val upperTag = IntArrayList()
        val reals = IntArrayList()
        val realLower = ArrayList<Double>()
        val realUpper = ArrayList<Double>()
        val realLowerTag = IntArrayList()
        val realUpperTag = IntArrayList()

        fun clear() {
            cols.clear()
            lower.clear()
            upper.clear()
            lowerOpen.reset()
            upperOpen.reset()
            lowerTag.clear()
            upperTag.clear()
            reals.clear()
            realLower.clear()
            realUpper.clear()
            realLowerTag.clear()
            realUpperTag.clear()
        }

        fun addDiscrete(col: Int, lTag: Int, hTag: Int) {
            cols.add(col)
            lower.add(lo[col])
            upper.add(hi[col])
            lowerOpen.add(loOpen[col])
            upperOpen.add(hiOpen[col])
            lowerTag.add(lTag)
            upperTag.add(hTag)
        }

        fun addReal(r: Int, lTag: Int, hTag: Int) {
            reals.add(r)
            realLower.add(realLo[r])
            realUpper.add(realHi[r])
            realLowerTag.add(lTag)
            realUpperTag.add(hTag)
        }
    }

    private fun liftImplicationsForCandidate(col: Int) {
        liftBranch(col, branchVal = 1, whenTrue)
        if (stopped || firstSkippedLiftCand >= 0) return
        liftBranch(col, branchVal = 0, whenFalse)
    }

    private fun liftBranch(col: Int, branchVal: Int, branch: BranchIntervals) {
        liftDiscreteBranch(col, branchVal, branch)
        if (stopped || firstSkippedLiftCand >= 0) return
        liftRealBranch(col, branchVal, branch)
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private fun liftDiscreteBranch(col: Int, branchVal: Int, branch: BranchIntervals) {
        for (s in 0 until branch.cols.size) {
            val other = branch.cols[s]
            if (other == col || fixed(other)) continue
            val lTag = branch.lowerTag[s]
            val hTag = branch.upperTag[s]
            if (isClauseOnly(lTag) && isClauseOnly(hTag)) continue
            if (!visit()) return
            if (implications.relates(col, other)) continue
            val bLo = branch.lower[s]
            val bHi = branch.upper[s]
            if (isBinaryCandidateCol(other)) {
                if (!branch.lowerOpen[s] && !branch.upperOpen[s] && bLo == bHi && (bLo == 0L || bLo == 1L) &&
                    isBinaryTagUseful(if (bLo == 1L) lTag else hTag) &&
                    !implications.liftBinary(currentCandIdx, col, branchVal, other, bLo.toInt())
                ) {
                    return
                }
                continue
            }
            if (other >= numInts) continue
            if (!hiOpen[other] && !branch.upperOpen[s] && bHi < hi[other] &&
                isDiscreteVBoundTagUseful(hTag, col, other, isUpper = true, branchBound = bHi) &&
                !implications.liftIntBound(currentCandIdx, col, branchVal, other, isUpper = true, hi[other], bHi)
            ) {
                return
            }
            if (!loOpen[other] && !branch.lowerOpen[s] && bLo > lo[other] &&
                isDiscreteVBoundTagUseful(lTag, col, other, isUpper = false, branchBound = bLo) &&
                !implications.liftIntBound(currentCandIdx, col, branchVal, other, isUpper = false, lo[other], bLo)
            ) {
                return
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private fun liftRealBranch(col: Int, branchVal: Int, branch: BranchIntervals) {
        if (!cols.relaxesRows || cols.relTolerance > 0.0) return
        val candidate = currentCandIdx
        for (s in 0 until branch.reals.size) {
            val r = branch.reals[s]
            val allCol = numDiscrete + r
            val rootLo = realLo[r]
            val rootHi = realHi[r]
            if (!rootLo.isFinite() || !rootHi.isFinite()) continue
            val span = rootHi - rootLo
            if (!span.isFinite() || span <= 0.0) continue
            if (!visit()) return
            if (implications.relates(col, allCol)) continue
            val bHi = branch.realUpper[s]
            if (bHi.isFinite() && bHi < rootHi &&
                isRealVBoundTagUseful(branch.realUpperTag[s], col, allCol, rootHi - bHi)
            ) {
                val uEff = rootHi.nextUp()
                val d = if (uEff.isFinite() && uEff > bHi) (uEff - bHi).nextDown() else Double.NaN
                if (!implications.liftRealBound(candidate, col, branchVal, r, isUpper = true, uEff, bHi, d)) return
            }
            val bLo = branch.realLower[s]
            if (bLo.isFinite() && bLo > rootLo &&
                isRealVBoundTagUseful(branch.realLowerTag[s], col, allCol, bLo - rootLo)
            ) {
                val lEff = rootLo.nextDown()
                val d = if (lEff.isFinite() && bLo > lEff) (bLo - lEff).nextDown() else Double.NaN
                if (!implications.liftRealBound(candidate, col, branchVal, r, isUpper = false, lEff, bLo, d)) return
            }
        }
    }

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
                if (!whenTrue.lowerOpen[s] && !loOpen[col]) {
                    pending.add(col shl 1)
                    pendingValue.add(minOf(whenTrue.lower[s], lo[col]))
                }
            } else if (!whenTrue.upperOpen[s] && !hiOpen[col]) {
                pending.add((col shl 1) or 1)
                pendingValue.add(maxOf(whenTrue.upper[s], hi[col]))
            }
        }
        for (k in rMark until realTrail.size) {
            if (!visit()) return
            val entry = realTrail[k]
            val r = entry ushr 1
            if (realStamp[r] != probeId) continue
            val s = realSlot[r]
            if ((entry and 1) == 0) {
                val common = minOf(whenTrue.realLower[s], realLo[r])
                if (common.isFinite()) {
                    pendingReal.add(r shl 1)
                    pendingRealValue.add(common)
                }
            } else {
                val common = maxOf(whenTrue.realUpper[s], realHi[r])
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
        // Real intervals stay private to the probe workspace for refutation and Boolean/integer
        // tightening: outward-rounded binary64 endpoints inject 53-bit denominators into exact
        // models and disrupt LP scaling on epigraph real columns without shrinking the relaxation.
        val lifted = implications.commit(target, control, startVar, numDiscrete)
        return CommitOutcome(changed || lifted.changed, lifted.earliestUncommitted)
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
    private val singleTermGuardedPairs: LongHashSet,
    private val implications: ProbeImplications,
) {
    val firstInterruptedVar: Int get() = implications.firstSkipped

    fun commit(matrix: PresolveMatrix, control: ExecutionControl, startVar: Int, numBools: Int): CommitOutcome =
        implications.commit(matrix, control, startVar, numBools)

    fun liftCandidate(
        v: Int,
        whenTrue: PropagationResult.Implied,
        whenFalse: PropagationResult.Implied,
        domains: Array<IntDomain>,
        matrix: PresolveMatrix,
        control: ExecutionControl,
    ) {
        if (firstInterruptedVar >= 0 || matrix.columns.isBoolPinned(v)) return
        if (!liftBranch(v, branchVal = 1, whenTrue, domains, matrix, control) ||
            !liftBranch(v, branchVal = 0, whenFalse, domains, matrix, control)
        ) {
            implications.skipFrom(v)
        }
    }

    // False when interrupted.
    @Suppress("CyclomaticComplexMethod", "LongParameterList", "NestedBlockDepth", "ReturnCount")
    private fun liftBranch(
        v: Int,
        branchVal: Int,
        implied: PropagationResult.Implied,
        domains: Array<IntDomain>,
        matrix: PresolveMatrix,
        control: ExecutionControl,
    ): Boolean {
        val pCol = numInts + v
        if (hasNonBinaryFactor) {
            for (i in implied.boolKeys.indices) {
                control.charge(DEFAULT_PASS_WORK_WEIGHT)
                if (control()) return false
                val z = implied.boolKeys[i]
                if (z == v || matrix.columns.isBoolPinned(z)) continue
                val oCol = numInts + z
                if (implications.relates(pCol, oCol)) continue
                val zVal = if (implied.boolValues[i]) 1 else 0
                if (!implications.liftBinary(v, pCol, branchVal, oCol, zVal)) return false
            }
        }
        fun lift(y: Int, newMin: Long?, newMax: Long?): Boolean {
            control.charge(DEFAULT_PASS_WORK_WEIGHT)
            return !control() && liftIntBounds(v, branchVal, y, newMin, newMax, domains[y], implied, matrix)
        }
        for (i in implied.intKeys.indices) {
            val value = implied.intValues[i]
            if (!lift(implied.intKeys[i], value, value)) return false
        }
        val deductions = implied.deductions
        for (i in deductions.intMaxKeys.indices) {
            if (!lift(deductions.intMaxKeys[i], null, deductions.intMaxValues[i])) return false
        }
        for (i in deductions.intMinKeys.indices) {
            if (!lift(deductions.intMinKeys[i], deductions.intMinValues[i], null)) return false
        }
        return true
    }

    @Suppress("CyclomaticComplexMethod", "LongParameterList", "ReturnCount")
    private fun liftIntBounds(
        v: Int,
        branchVal: Int,
        y: Int,
        newMin: Long?,
        newMax: Long?,
        domain: IntDomain,
        implied: PropagationResult.Implied,
        matrix: PresolveMatrix,
    ): Boolean {
        val pCol = numInts + v
        if (domain.isFixed) return true
        if (implications.relates(pCol, y)) return true
        if (matrix.occurrences.intDegree(y) == 1 && isDominatedSingleGuardedInt(y, implied)) return true
        val isBinary = domain.min == 0L && domain.max == 1L
        if (isBinary && newMin != null && newMin == newMax && (newMin == 0L || newMin == 1L)) {
            return implications.liftBinary(v, pCol, branchVal, y, newMin.toInt())
        }
        if (newMax != null && newMax < domain.max &&
            !implications.liftIntBound(v, pCol, branchVal, y, isUpper = true, domain.max, newMax)
        ) {
            return false
        }
        return newMin == null || newMin <= domain.min ||
            implications.liftIntBound(v, pCol, branchVal, y, isUpper = false, domain.min, newMin)
    }

    private fun isDominatedSingleGuardedInt(y: Int, implied: PropagationResult.Implied): Boolean {
        for (i in implied.boolKeys.indices) {
            if (singleTermGuardedPairs.contains(packOrderedPair(implied.boolKeys[i], y))) return true
        }
        return false
    }

    companion object {
        @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
        fun build(matrix: PresolveMatrix, control: ExecutionControl): FiniteProbeLifter? {
            val numInts = matrix.numIntVars
            val maxAmoPairSize = matrix.tuning.probeMaxAmoPairSize
            val implications = ProbeImplications(
                numInts, matrix.numBoolVars, matrix.tuning.probeLiftSlice(matrix.liveSlotCount),
            ) {
                control.charge(PROBE_LIFT_WORK_WEIGHT)
                !control()
            }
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
                                    implications.recordImpliedRow(
                                        c0,
                                        c1,
                                        isBinaryDiscreteCol(c0, matrix.columns, numInts),
                                        isBinaryDiscreteCol(c1, matrix.columns, numInts),
                                        row,
                                    )
                                } else {
                                    implications.recordPair(c0, c1)
                                }
                            }
                        } else if (!row.isUnconditional) {
                            val gCol = numInts + row.activator
                            for (k in 0 until row.size) {
                                scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                                if (scan.poll()) return null
                                val c = termToDiscreteOrNeg(row.refs[k], numInts)
                                if (c >= 0) implications.recordPair(gCol, c)
                            }
                            if (row.size == 1 && Term.isInt(row.refs[0])) {
                                singleTermGuarded.add(packOrderedPair(row.activator, Term.intVar(row.refs[0])))
                            }
                        } else if (row.isUnconditional && row is MatrixRow.LongRow &&
                            row.size in 3..maxAmoPairSize && !row.hasReals
                        ) {
                            if (!recordSmallAmoPairs(row, matrix.columns, numInts, implications, scan)) return null
                        }
                        continue
                    }
                    val factor = matrix.factorOrNull(slot) ?: continue
                    if (factor is Clause) {
                        if (factor.literals.size == 2) {
                            implications.recordBinaryClause(factor.literals[0], factor.literals[1])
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
                                implications.recordPair(gCol, v)
                            }
                            for (b in factor.boolVars) {
                                if (b == gVar) continue
                                scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                                if (scan.poll()) return null
                                implications.recordPair(gCol, numInts + b)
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
                                if (c0 >= 0 && c1 >= 0) implications.recordPair(c0, c1)
                            } else if (imp.activator != LinearRow.ALWAYS) {
                                val gCol = numInts + imp.activator
                                for (k in 0 until imp.size) {
                                    scan.charge(DEFAULT_PASS_WORK_WEIGHT)
                                    if (scan.poll()) return null
                                    val c = termToDiscreteOrNeg(imp.ref(k), numInts)
                                    if (c >= 0) implications.recordPair(gCol, c)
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
                singleTermGuardedPairs = singleTermGuarded,
                implications = implications,
            )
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
            implications: ProbeImplications,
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
                    implications.recordPair(rCols[i], rCols[j])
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
