package com.eignex.klause.presolve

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

// Resumable Boolean candidate offset carried across interrupted probing rounds on one PresolveMatrix.
internal class ProbeResumeState {
    var nextBoolVar: Int = 0
    var slotLogAtStop: Int = -1
    var boolLogAtStop: Int = -1
    var intLogAtStop: Int = -1
    var realLogAtStop: Int = -1

    fun unchangedSinceStop(matrix: PresolveMatrix): Boolean =
        slotLogAtStop == matrix.changeLog.slotLogSize &&
            boolLogAtStop == matrix.changeLog.boolColLogSize &&
            intLogAtStop == matrix.changeLog.intColLogSize &&
            realLogAtStop == matrix.changeLog.realColLogSize

    fun recordStop(matrix: PresolveMatrix, nextVar: Int) {
        nextBoolVar = if (matrix.numBoolVars > 0) nextVar.coerceIn(0, matrix.numBoolVars) else 0
        slotLogAtStop = matrix.changeLog.slotLogSize
        boolLogAtStop = matrix.changeLog.boolColLogSize
        intLogAtStop = matrix.changeLog.intColLogSize
        realLogAtStop = matrix.changeLog.realColLogSize
    }

    fun clear() {
        nextBoolVar = 0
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
    ): MatrixPassResult? {
        if (matrix.infeasible) return MatrixPassResult(changed = false, infeasible = true)
        if (resume.nextBoolVar == 0 &&
            matrix.changeLog.unchangedSince(cursor, bools = true, ints = true, reals = true)
        ) {
            return MatrixPassResult.UNCHANGED
        }
        return if (control()) MatrixPassResult.INTERRUPTED else null
    }

    // Interval/open-range probing directly on PresolveMatrix across Bool, Int, and Real columns.
    // Reads live MatrixRows, Clauses, and non-linear impliedLinearRows, tightening matrix.columns in place.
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
        val startVar = resume.nextBoolVar.coerceIn(0, matrix.numBoolVars)
        val wrap = startVar > 0 && !resume.unchangedSinceStop(matrix)
        val nextVar = probe.probeAll(startVar, wrap)
        if (nextVar < 0) {
            matrix.markInfeasible()
            resume.clear()
            matrix.syncCursor(cursor)
            return MatrixPassResult.REFUTED
        }
        val changed = probe.commitToMatrix(matrix, control)
        val interrupted = probe.stopped || control()
        if (!interrupted) {
            resume.clear()
            matrix.syncCursor(cursor)
        } else {
            resume.recordStop(matrix, if (nextVar >= matrix.numBoolVars) 0 else nextVar)
        }
        return MatrixPassResult(
            changed = changed,
            infeasible = matrix.infeasible,
            interrupted = interrupted,
        )
    }

    // Finite probing on PresolveMatrix: reuses the base BakedProblem when the matrix is unmodified,
    // runs pure matrix interval probing when no non-linear CP globals or domain holes require
    // propagators, and otherwise builds a budget-admitted local probe-only BakedProblem.
    fun probeFiniteOnMatrix(
        matrix: PresolveMatrix,
        cursor: MatrixChangeCursor,
        problem: BakedProblem,
        control: ExecutionControl = ExecutionControl.Never,
        resume: ProbeResumeState = ProbeResumeState(),
        realResume: ProbeResumeState = ProbeResumeState(),
    ): MatrixPassResult {
        withoutProbing(matrix, cursor, resume, control)?.let { return it }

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
            val startVar = resume.nextBoolVar.coerceIn(0, matrix.numBoolVars)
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
                        domainsChanged = harvestCommonBounds(
                            tryTrue as PropagationResult.Implied,
                            tryFalse as PropagationResult.Implied,
                            probeProblem,
                            domains,
                        ) || domainsChanged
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
            }
        }
        if (stoppedNextVar == null && matrix.numRealVars > 0 && !matrix.infeasible && !control()) {
            val realRes = probeIntervalOnMatrix(matrix, matrix.newCursor(), control, realResume)
            if (realRes.infeasible) {
                resume.clear()
                realResume.clear()
                matrix.syncCursor(cursor)
                return MatrixPassResult.REFUTED
            }
            if (realRes.changed) changed = true
            if (realRes.interrupted) return MatrixPassResult(changed = changed, interrupted = true)
        }
        val interrupted = stoppedNextVar != null || control()
        if (!interrupted) {
            resume.clear()
            matrix.syncCursor(cursor)
        } else {
            resume.recordStop(matrix, stoppedNextVar ?: resume.nextBoolVar)
        }
        return MatrixPassResult(changed = changed, infeasible = matrix.infeasible, interrupted = interrupted)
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
    private val tuning = matrix.tuning
    private val probeSourceWorkWeight = tuning.probeSourceWorkWeight
    private val probeSourceVisitsPerRow = tuning.probeSourceVisitsPerRow
    private val probeRealMinAbs = tuning.probeRealMinAbs
    private val probeRealMinRel = tuning.probeRealMinRel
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
        meter?.charge(probeSourceWorkWeight)
        if (poll.due(probeSourceWorkWeight)) checkStop()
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
        if (curLo.isFinite() && value - curLo < maxOf(probeRealMinAbs, probeRealMinRel * abs(curLo))) return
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
        if (curHi.isFinite() && curHi - value < maxOf(probeRealMinAbs, probeRealMinRel * abs(curHi))) return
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

    // Returns -1 on refutation, `numBools` when all candidates complete, or the next unprobed variable index on stop.
    fun probeAll(startVar: Int, wrap: Boolean): Int {
        if (checkStop()) return startVar
        val start = startVar.coerceIn(0, numBools)
        var b = start
        while (b < numBools && !stopped) {
            if (checkStop() || !visit()) return b
            val col = numInts + b
            if (!fixed(col) && incidenceStart[col] != incidenceStart[col + 1]) {
                when (probe(col)) {
                    PROBE_INFEASIBLE -> return -1
                    PROBE_INTERRUPTED -> return b
                }
            }
            b++
            if (checkStop() || stopped) return b
        }
        if (stopped) return b
        if (wrap && start > 0) {
            var w = 0
            while (w < start && !stopped) {
                if (checkStop() || !visit()) return w
                val col = numInts + w
                if (!fixed(col) && incidenceStart[col] != incidenceStart[col + 1]) {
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
        return numBools
    }

    @Suppress("ReturnCount")
    private fun probe(col: Int): Int {
        val dMark = trail.size
        val rMark = realTrail.size
        setLo(col, 1L)
        val trueHolds = propagate()
        if (trueHolds && !stopped) recordTouched(dMark, rMark)
        undoTo(dMark, rMark)
        if (stopped || checkStop()) return PROBE_INTERRUPTED
        setHi(col, 0L)
        val falseHolds = propagate()
        if (trueHolds && falseHolds && !stopped) collectCommon(dMark, rMark)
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
        return if (stopped || checkStop()) PROBE_INTERRUPTED else PROBE_COMPLETE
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
        // Real intervals stay private to the probe workspace for refutation and Boolean/integer
        // tightening: outward-rounded binary64 endpoints inject 53-bit denominators into exact
        // models and disrupt LP scaling on epigraph real columns without shrinking the relaxation.
        return changed
    }

    private companion object {
        const val PROBE_INFEASIBLE = -1
        const val PROBE_INTERRUPTED = 0
        const val PROBE_COMPLETE = 1
    }
}
