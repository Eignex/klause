package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.engine.restrictTo
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.sqrt

@InternalKlauseApi
fun LpModel.nonzeros(): Long = (doubleView?.colVal?.size ?: csc.rowIdx.size).toLong()

@InternalKlauseApi
fun LpModel.extent(): Long = saturatedAdd(saturatedAdd(n.toLong(), m.toLong()), nonzeros())

// How a delayed-row solve ended. Results and rays are in the full model's row coordinates.
@InternalKlauseApi
sealed interface LpRowGenerationOutcome {
    // Optimal only when its point satisfies every omitted row; otherwise its duals still bound the full model.
    @InternalKlauseApi
    class Solved(val result: FloatLpResult) : LpRowGenerationOutcome

    @InternalKlauseApi
    class Infeasible(val ray: DoubleArray) : LpRowGenerationOutcome

    // Still unbounded with every omitted row that can block a recession direction installed.
    @InternalKlauseApi
    data object Unbounded : LpRowGenerationOutcome

    @InternalKlauseApi
    data object Declined : LpRowGenerationOutcome
}

// Solves a row-heavy relaxation over a working set of its rows. Each completed working solve is scanned against the
// omitted rows at its point; the most violated batch joins the working set, whose previous basis warm-starts the next
// solve with the added rows' logicals basic. The loop ends when no omitted row is violated.
//
// A working set is a subset of the full model's rows over the same columns, so it relaxes the full model: its
// multipliers and Farkas rays, extended by zeros on omitted rows, certify the full model directly. An omitted row's
// logical stays basic in the extended basis, keeping it dual-feasible; only a point satisfying every omitted row makes
// that basis primal feasible, so only then is the result optimal. A recession direction moves only columns lacking a
// finite bound, so an unbounded working solve installs every omitted row over such a column before it is trusted.
@InternalKlauseApi
class LpRowGeneration(
    private val model: LpModel,
    // Rows the working set may omit; `eligibleRows` decides admission.
    private val omissible: BooleanArray,
    private val cancellation: ExecutionControl,
    // Covers scans, working-set builds and solves together; 0 is unlimited.
    private val workLimit: Long,
    // Shared by every working solve; 0 shares the limit a full-model solve would derive from its size.
    private val pivotLimit: Int,
    // Builds a solver for a working set under the given work and pivot limits; a work limit of 0 is the solver default.
    private val newSolver: (LpModel, Long, Int) -> LpSolver?,
    // Returns the work charged for the solve, preparation included.
    private val chargeSolve: (LpSolver) -> Long,
    private val chargeWork: (Long) -> Unit,
    private val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    minBatch: Int = LpBoundingTuning.DEFAULT.minRowGenerationBatch,
) {
    private val violationTolerance = rowGenerationViolationTolerance(feasibilityTolerance)
    private class Attempt(val result: FloatLpResult?, val ray: DoubleArray?, val termination: LpFloatTermination?)

    private val n = model.n
    private val m = model.m
    private val installed = BooleanArray(m)
    private val activity = DoubleArray(m)
    private val rowNorm = DoubleArray(m)
    private val opensRow = BooleanArray(m)
    private val slackLower = DoubleArray(m)
    private val slackUpper = DoubleArray(m)
    private val efficacy = DoubleArray(m)
    private var costedLogicals = false

    // A basic solution has at most n tight rows with nonbasic logicals, so one batch can hold a whole active set. Each
    // round rebuilds and rescans at full-model extent, so the batch doubles per round to keep rounds logarithmic.
    private var batch = maxOf(minBatch, n)
    private var spent = 0L
    private var pivots = 0L
    private val sharedPivots: Long = if (pivotLimit > 0) pivotLimit.toLong() else Long.MAX_VALUE

    var solves: Int = 0
        private set
    var scans: Int = 0
        private set
    var installedRows: Int = 0
        private set

    fun solve(): LpRowGenerationOutcome {
        if (!prepare()) return LpRowGenerationOutcome.Declined
        for (i in 0 until m) if (!omissible[i]) install(i)
        val start = scan(boxPoint()) ?: return LpRowGenerationOutcome.Declined
        for (i in start) install(i)
        // An empty working set means the box point satisfies every row; the full model's cold start is optimal.
        if (installedRows == 0) for (i in 0 until m) install(i)
        var rows = IntArray(0)
        var basis: Basis? = null
        var last: FloatLpResult? = null
        while (true) {
            if (cancellation()) return stopped(last, rows)
            val next = installedRowList()
            val warm = basis?.let { remap(it, rows, next) }
            val sub = if (next.size == m) model else {
                if (!affords(model.extent() * LpNodeOverhead.BUILD)) return stopped(last, rows)
                charge(model.extent() * LpNodeOverhead.BUILD)
                model.restrictTo(allColumns(), IntArrayList(next.size).also { list -> next.forEach(list::add) },
                    colMap = null, copyCosts = true).model
            }
            val attempt = attempt(sub, warm) ?: return stopped(last, rows)
            val result = attempt.result
            if (result == null) {
                attempt.ray?.let { return LpRowGenerationOutcome.Infeasible(extendRow(it, next)) }
                if (attempt.termination != LpFloatTermination.UNBOUNDED_CANDIDATE) return stopped(last, rows)
                var added = 0
                for (i in 0 until m) {
                    if (!installed[i] && opensRow[i]) {
                        install(i)
                        added++
                    }
                }
                if (added == 0) return LpRowGenerationOutcome.Unbounded
                continue
            }
            rows = next
            basis = result.basis
            last = result
            if (!result.optimal) return stopped(last, rows)
            val violated = scan(shifted(result.primal)) ?: return stopped(last, rows)
            if (violated.isEmpty()) return LpRowGenerationOutcome.Solved(extend(result, rows, complete = true))
            for (i in violated) install(i)
            batch = if (batch > Int.MAX_VALUE / 2) Int.MAX_VALUE else 2 * batch
        }
    }

    private fun stopped(last: FloatLpResult?, rows: IntArray): LpRowGenerationOutcome =
        last?.let { LpRowGenerationOutcome.Solved(extend(it, rows, complete = false)) }
            ?: LpRowGenerationOutcome.Declined

    private fun attempt(sub: LpModel, warm: Basis?): Attempt? {
        if (!affords(0L) || pivots >= sharedPivots) return null
        val remainingPivots = if (pivotLimit > 0) {
            (sharedPivots - pivots).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
        } else {
            0
        }
        val solver = newSolver(sub, if (workLimit == 0L) 0L else workLimit - spent, remainingPivots) ?: return null
        val attempt = try {
            val result = solver.solve(warm)
            Attempt(result, if (result == null) solver.infeasibleRay?.copyOf() else null, solver.lastTermination)
        } finally {
            try {
                pivots += solver.lastMetrics.pivots
                spent = saturatedAdd(spent, chargeSolve(solver))
            } finally {
                solver.close()
            }
        }
        solves++
        return attempt
    }

    // Whether `ops` more work leaves some of the limit for a solve.
    private fun affords(ops: Long): Boolean = workLimit == 0L || saturatedAdd(spent, ops) < workLimit

    private fun charge(ops: Long) {
        spent = saturatedAdd(spent, ops)
        chargeWork(ops)
    }

    private fun install(row: Int) {
        if (installed[row]) return
        installed[row] = true
        installedRows++
    }

    private fun installedRowList(): IntArray {
        val rows = IntArray(installedRows)
        var k = 0
        for (i in 0 until m) if (installed[i]) rows[k++] = i
        return rows
    }

    private fun allColumns(): IntArrayList = IntArrayList(n).also { for (j in 0 until n) it.add(j) }

    private fun prepare(): Boolean {
        charge(model.extent())
        for (j in 0 until n) {
            if (cancellation.pollStop()) return false
            val open = !model.hasFiniteLower(j) || !model.hasFiniteUpper(j)
            model.forEachInColumnD(j) { i, value ->
                rowNorm[i] += value * value
                if (open) opensRow[i] = true
            }
        }
        for (i in 0 until m) {
            val logical = n + i
            rowNorm[i] = sqrt(rowNorm[i])
            slackLower[i] = if (model.hasFiniteLower(logical)) model.lowerD(logical) else Double.NEGATIVE_INFINITY
            slackUpper[i] = if (model.hasFiniteUpper(logical)) model.upperD(logical) else Double.POSITIVE_INFINITY
            if (model.costD(logical) != 0.0) costedLogicals = true
        }
        return true
    }

    // The objective's minimizing box vertex, as a slack-basis cold start seats the columns.
    private fun boxPoint(): DoubleArray = DoubleArray(n) { j ->
        when {
            model.exactState != null && model.fixed(j) -> model.lowerD(j)
            model.hasFiniteLower(j) && (model.costD(j) >= 0.0 || !model.hasFiniteUpper(j)) -> model.lowerD(j)
            model.hasFiniteUpper(j) -> model.upperD(j)
            else -> 0.0
        }
    }

    private fun shifted(primal: DoubleArray): DoubleArray = DoubleArray(n) { primal[it] - model.loShiftD(it) }

    // The omitted rows violated at `point`, most violated per unit row norm first and at most one batch; null when
    // cancelled.
    private fun scan(point: DoubleArray): IntArray? {
        scans++
        if (!computeActivity(point)) return null
        val violated = IntArrayList()
        for (i in 0 until m) {
            if (installed[i]) continue
            val slack = model.rhsD(i) - activity[i]
            val violation = maxOf(slackLower[i] - slack, slack - slackUpper[i])
            if (violation > violationTolerance * maxOf(1.0, abs(model.rhsD(i)))) {
                violated.add(i)
                efficacy[i] = if (rowNorm[i] > 0.0) violation / rowNorm[i] else Double.POSITIVE_INFINITY
            }
        }
        if (violated.size <= batch) return violated.toIntArray()
        val order = argsortBy(violated.size) { a, b -> efficacy[violated[b]].compareTo(efficacy[violated[a]]) }
        return IntArray(batch) { violated[order[it]] }
    }

    private fun computeActivity(point: DoubleArray): Boolean {
        charge(model.extent())
        activity.fill(0.0)
        for (j in 0 until n) {
            if (cancellation.pollStop()) return false
            val x = point[j]
            if (x != 0.0) model.forEachInColumnD(j) { i, value -> activity[i] += value * x }
        }
        return true
    }

    // `from` ⊆ `to`, both ascending full-model rows. Rows new in `to` enter with their logicals basic.
    private fun remap(basis: Basis, from: IntArray, to: IntArray): Basis {
        val position = IntArray(m) { -1 }
        for (t in to.indices) position[to[t]] = t
        val status = Array(n + to.size) { VarStatus.BASIC }
        for (j in 0 until n) status[j] = basis.status[j]
        val retained = BooleanArray(to.size)
        for (t in from.indices) {
            val p = position[from[t]]
            retained[p] = true
            status[n + p] = basis.status[n + t]
        }
        val basic = IntArray(to.size)
        var k = 0
        for (v in basis.basicVars) basic[k++] = if (v < n) v else n + position[from[v - n]]
        for (p in to.indices) if (!retained[p]) basic[k++] = n + p
        return Basis(basic, status, captureEligible = false)
    }

    private fun extendRow(values: DoubleArray, rows: IntArray): DoubleArray =
        DoubleArray(m).also { for (t in rows.indices) it[rows[t]] = values[t] }

    private fun extend(result: FloatLpResult, rows: IntArray, complete: Boolean): FloatLpResult {
        if (rows.size == m) return result
        val point = shifted(result.primal)
        var objective = model.objConstantD
        for (j in 0 until n) objective += model.costD(j) * point[j]
        // Costed logicals belong to installed rows, so their working slacks are the full model's.
        if (costedLogicals && computeActivity(point)) {
            for (i in 0 until m) objective += model.costD(n + i) * (model.rhsD(i) - activity[i])
        }
        val duals = extendRow(result.duals, rows)
        return FloatLpResult(
            remap(result.basis, rows, IntArray(m) { it }),
            model.objectiveD(objective),
            duals,
            result.primal.copyOf(),
            pivots = result.pivots,
            luMaxFill = result.luMaxFill,
            luMaxDensity = result.luMaxDensity,
            luMaxDim = result.luMaxDim,
            warmStarted = result.warmStarted,
            refactorizations = result.refactorizations,
            optimal = result.optimal && complete,
            exactState = model.exactState,
        )
    }

    @InternalKlauseApi
    companion object {

        /**
         * The rows a working set may omit, or null when the relaxation is not row-heavy. Only inequality rows of a
         * single source factor whose logical has no cost are omissible; cut, cross-factor, equality and costed rows
         * stay installed. A basic solution has n nonbasic columns, so at most n omissible rows are tight with a
         * nonbasic logical and the rest carry zero multipliers. The relaxation is row-heavy when those rows, at least
         * `E - n` of `E` omissible rows, make up half of all rows.
         */
        fun eligibleRows(model: LpModel, rowFactorIds: IntArray): BooleanArray? {
            val m = model.m
            if (rowFactorIds.size != m) return null
            val omissible = BooleanArray(m)
            var count = 0L
            for (i in 0 until m) {
                val logical = model.n + i
                if (rowFactorIds[i] >= 0 && !model.fixed(logical) && model.costD(logical) == 0.0) {
                    omissible[i] = true
                    count++
                }
            }
            return omissible.takeIf { 2L * (count - model.n) >= m && count > model.n }
        }

        /**
         * Whether [workLimit] (0 is unlimited) funds the loop. Its setup (row norms, the box-point scan and the
         * first working-set build) must leave at least as much of the limit to the working solves as it takes;
         * otherwise a full solve under the same limit reaches a truncated dual-feasible bound the loop could not.
         */
        fun affordable(model: LpModel, workLimit: Long): Boolean {
            if (workLimit == 0L) return true
            val setup = model.extent() * (2L + LpNodeOverhead.BUILD)
            return setup <= workLimit / 2
        }
    }
}
