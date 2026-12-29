package com.eignex.klause.localsearch.movesource

import com.eignex.klause.factor.arithmetic.FloatLinearInvariant
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.localsearch.ComputedReal
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.REAL_POLISH_DAMPED_DECREASE_FRACTION
import com.eignex.klause.localsearch.REAL_POLISH_ENTRIES_PER_CHARGE
import com.eignex.klause.localsearch.REAL_POLISH_FEASIBLE_ERROR_FLOOR
import com.eignex.klause.localsearch.REAL_POLISH_GRADIENT_DECREASE
import com.eignex.klause.localsearch.REAL_POLISH_INITIAL_ENTRIES
import com.eignex.klause.localsearch.REAL_POLISH_INITIAL_ROWS
import com.eignex.klause.localsearch.REAL_POLISH_OBJECTIVE_IMPROVE_TOL
import com.eignex.klause.localsearch.REAL_POLISH_SETTLED
import com.eignex.klause.localsearch.REAL_POLISH_SLOPE_WIDTH
import com.eignex.klause.localsearch.REAL_POLISH_STRICT_MARGIN_FLOOR
import com.eignex.klause.localsearch.RealReader
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.util.collections.IntArrayList
import kotlin.math.abs
import kotlin.math.max
import kotlin.math.sqrt

/**
 * Joint continuous Newton projection and active-constraint nullspace objective descent over the
 * current discrete assignment. Linearizes every active real linear row and nonlinear [ComputedReal]
 * operator simultaneously, solves the normalized sparse least-squares step by conjugate gradients
 * with damped backtracking, and once feasible slides along the tangent nullspace of active
 * constraints to lower a [LinearObjective] while re-projecting onto curved manifolds.
 *
 * [Phase.Any] and [Pool.ScoreOnly]: closes coupled nonlinear residuals during the infeasibility
 * fight and descends continuous objectives once feasible without exposing the multi-coordinate jump
 * to random noise draws.
 */
class ContinuousPolish(
    /** Accepted LS steps between triggers; `0` uses `LocalSearchTuning.continuousPolishCadence`. */
    private val cadence: Int = 0,
) : MoveSource {

    init {
        require(cadence >= 0) { "cadence >= 0, got $cadence" }
    }

    override val id: MoveSourceId = ID
    override val phase: Phase = Phase.Any
    override val pool: Pool = Pool.ScoreOnly

    override fun generate(state: LocalSearchState, sink: MoveSink) {
        if (state.problem.numRealVars == 0) return
        val cache = polishStateOf(state)
        if (!cache.hasMovableReals || !cache.hasConstraintsOrObjective(state)) return
        val effectiveCadence = if (cadence > 0) cadence else state.tuning.continuousPolishCadence
        if (!cache.shouldRun(state, effectiveCadence)) return
        cache.recordAttempt(state)
        val polished = cache.polish(state) ?: return
        emitSearchedMove(state, cache.movable, polished, sink)
    }

    private fun polishStateOf(state: LocalSearchState): ContinuousPolishState {
        val existing = state.continuousPolishState as? ContinuousPolishState
        if (existing != null) return existing
        return ContinuousPolishState.build(state).also { state.continuousPolishState = it }
    }

    private fun emitSearchedMove(
        state: LocalSearchState,
        movable: BooleanArray,
        polished: DoubleArray,
        sink: MoveSink,
    ) {
        var changed = 0
        var last = -1
        for (r in polished.indices) {
            if (!movable[r] || state.realDefiningFactor(r) >= 0) continue
            val value = polished[r] + 0.0
            if (!value.isFinite() || value == state.assignment.realValue(r)) continue
            changed++
            last = r
        }
        if (changed == 0) return
        if (changed == 1) {
            sink.addRealSet(last, polished[last] + 0.0)
            return
        }
        val parts = ArrayList<Move>(changed)
        for (r in polished.indices) {
            if (!movable[r] || state.realDefiningFactor(r) >= 0) continue
            val value = polished[r] + 0.0
            if (value.isFinite() && value != state.assignment.realValue(r)) {
                parts.add(Move.RealSet(r, value))
            }
        }
        if (parts.isNotEmpty()) sink.addCompound(parts)
    }

    /** Catalog identity and default-tuned factory. */
    companion object {
        /** Stable catalog identifier (`"continuous-polish"`). */
        val ID: MoveSourceId = MoveSourceId("continuous-polish")

        /** Default-configured continuous polish using `LocalSearchTuning.continuousPolishCadence`. */
        fun tunedDefault(): ContinuousPolish = ContinuousPolish()
    }
}

private class ContinuousPolishState private constructor(
    val movable: BooleanArray,
    val hasMovableReals: Boolean,
    private val linearRows: Array<FloatLinearInvariant>,
    private val computed: Array<ComputedReal>,
) {
    private var lastAttemptStep: Long = Long.MIN_VALUE
    private var lastAttemptRevision: Long = Long.MIN_VALUE
    private var lastAttemptCostPositive: Boolean = true

    private val discreteBase = DoubleArray(linearRows.size)
    private val rowLo = DoubleArray(linearRows.size)
    private val rowHi = DoubleArray(linearRows.size)
    private val rowActive = BooleanArray(linearRows.size)

    fun hasConstraintsOrObjective(state: LocalSearchState): Boolean {
        if (linearRows.isNotEmpty() || computed.isNotEmpty()) return true
        val obj = state.shaping.objective as? LinearObjective ?: return false
        return hasRealObjectiveWeight(obj)
    }

    fun shouldRun(state: LocalSearchState, cadence: Int): Boolean {
        if (state.assignmentRevision == lastAttemptRevision) return false
        val step = state.step
        val justBecameFeasible = lastAttemptCostPositive && state.cost == 0L
        if (lastAttemptStep == Long.MIN_VALUE || step < lastAttemptStep || justBecameFeasible) return true
        return step - lastAttemptStep >= cadence
    }

    fun recordAttempt(state: LocalSearchState) {
        lastAttemptStep = state.step
        lastAttemptRevision = state.assignmentRevision
        lastAttemptCostPositive = state.cost > 0L
    }

    fun polish(state: LocalSearchState): DoubleArray? {
        val problem = state.problem
        val tuning = state.tuning
        val lower = problem.realLower
        val upper = problem.realUpper
        val start = DoubleArray(problem.numRealVars) { r ->
            val v = state.assignment.realValue(r)
            if (movable[r]) v.coerceIn(lower[r], upper[r]) else v
        }
        val strictMargin = maxOf(state.realSolveTolerance, REAL_POLISH_STRICT_MARGIN_FLOOR)
        if (!prepareLinearSnapshot(state, strictMargin)) return null
        val initial = linearize(state, start) ?: return null
        var system = initial
        var rounds = 0
        while (system.error > REAL_POLISH_SETTLED && rounds++ < tuning.continuousPolishMaxRounds) {
            system = advance(state, system) ?: break
        }
        val obj = state.shaping.objective as? LinearObjective
        val feasLimit = maxOf(state.realSolveTolerance, REAL_POLISH_FEASIBLE_ERROR_FLOOR)
        val allowObjectiveDescent = obj != null &&
            tuning.continuousPolishObjectiveSteps > 0 &&
            hasRealObjectiveWeight(obj) &&
            system.error <= feasLimit &&
            (state.cost == 0L || state.shaping.shapingLambda > 0.0)
        if (allowObjectiveDescent) {
            system = descendObjective(state, system, obj, feasLimit)
        }
        return system.point.takeIf { system !== initial }
    }

    private fun hasRealObjectiveWeight(obj: LinearObjective): Boolean {
        val coeffs = obj.realCoefficientValues
        val limit = minOf(movable.size, coeffs.size)
        for (r in 0 until limit) {
            val c = coeffs[r]
            if (movable[r] && c != 0.0 && c.isFinite()) return true
        }
        return false
    }

    private fun prepareLinearSnapshot(state: LocalSearchState, strictMargin: Double): Boolean {
        for (i in linearRows.indices) {
            state.checkScoringWork()
            val row = linearRows[i]
            rowActive[i] = false
            row.forActiveBounds(state, strictMargin) { lo, hi ->
                val base = row.discreteContribution(state)
                if (!base.isFinite()) return false
                discreteBase[i] = base
                rowLo[i] = lo
                rowHi[i] = hi
                rowActive[i] = true
            }
        }
        return true
    }

    private fun descendObjective(
        state: LocalSearchState,
        initial: LinearizedSystem,
        obj: LinearObjective,
        feasLimit: Double,
    ): LinearizedSystem {
        val coeffs = obj.realCoefficientValues
        val tuning = state.tuning
        val lower = state.problem.realLower
        val upper = state.problem.realUpper
        var current = initial
        var currentObj = evalRealObjective(coeffs, current.point)
        if (!currentObj.isFinite()) return current
        var stepCount = 0
        while (stepCount++ < tuning.continuousPolishObjectiveSteps) {
            state.checkScoringWork()
            val dir = current.projectedDescentDirection(state, coeffs, lower, upper) ?: break
            val maxStep = boundedStepLength(current.point, dir, lower, upper)
            if (maxStep <= 0.0) break
            val minImprove = REAL_POLISH_OBJECTIVE_IMPROVE_TOL * max(1.0, abs(currentObj))
            val next = backtrackObjectiveStep(state, current, dir, maxStep, coeffs, currentObj, minImprove, feasLimit)
                ?: break
            current = next
            currentObj = evalRealObjective(coeffs, current.point)
        }
        return current
    }

    private fun boundedStepLength(
        point: DoubleArray,
        dir: DoubleArray,
        lower: DoubleArray,
        upper: DoubleArray,
    ): Double {
        var maxStep = 1.0
        var dirNorm = 0.0
        for (c in dir.indices) {
            val dc = dir[c]
            if (dc == 0.0) continue
            val ad = abs(dc)
            if (ad > dirNorm) dirNorm = ad
            if (dc < 0.0 && lower[c].isFinite()) {
                val lim = (point[c] - lower[c]).coerceAtLeast(0.0) / (-dc)
                if (lim < maxStep) maxStep = lim
            } else if (dc > 0.0 && upper[c].isFinite()) {
                val lim = (upper[c] - point[c]).coerceAtLeast(0.0) / dc
                if (lim < maxStep) maxStep = lim
            }
        }
        return if (dirNorm <= REAL_POLISH_SETTLED) 0.0 else maxStep
    }

    @Suppress("LongParameterList")
    private fun backtrackObjectiveStep(
        state: LocalSearchState,
        current: LinearizedSystem,
        dir: DoubleArray,
        maxStep: Double,
        coeffs: DoubleArray,
        currentObj: Double,
        minImprove: Double,
        feasLimit: Double,
    ): LinearizedSystem? {
        val tuning = state.tuning
        val lower = state.problem.realLower
        val upper = state.problem.realUpper
        var alpha = maxStep
        var bt = 0
        val errorBound = max(feasLimit, current.error)
        while (bt++ <= tuning.continuousPolishObjectiveBacktracks) {
            state.checkScoringWork()
            val trial = DoubleArray(current.point.size) { c ->
                bounded(c, current.point[c] + alpha * dir[c], lower, upper)
            }
            var candidate = linearize(state, trial)
            var reproj = 0
            while (candidate != null && candidate.error > feasLimit &&
                reproj++ < tuning.continuousPolishObjectiveReprojRounds
            ) {
                candidate = advance(state, candidate)
            }
            if (candidate != null && candidate.error <= errorBound) {
                val candObj = evalRealObjective(coeffs, candidate.point)
                if (candObj.isFinite() && candObj < currentObj - minImprove) return candidate
            }
            alpha *= 0.5
        }
        return null
    }

    private fun evalRealObjective(coeffs: DoubleArray, point: DoubleArray): Double {
        var total = 0.0
        val limit = minOf(coeffs.size, point.size)
        for (c in 0 until limit) {
            val w = coeffs[c]
            if (w != 0.0) total += w * point[c]
        }
        return total
    }

    @Suppress("ReturnCount")
    private fun advance(state: LocalSearchState, system: LinearizedSystem): LinearizedSystem? {
        val tuning = state.tuning
        val lower = state.problem.realLower
        val upper = state.problem.realUpper
        val change = system.leastChange(state) ?: return null
        val clipped = BooleanArray(change.size)
        var anyClipped = false
        val stepped = DoubleArray(change.size) { c ->
            val raw = system.point[c] + change[c]
            val clamped = bounded(c, raw, lower, upper)
            if (clamped != raw) {
                clipped[c] = true
                anyClipped = true
            }
            clamped
        }
        val required = tuning.continuousPolishRequiredDecrease * system.error
        linearize(state, stepped)?.takeIf { it.error <= required }?.let { return it }
        val constrained = if (anyClipped) system.leastChange(state, clipped) else null
        if (constrained != null) {
            val projected = DoubleArray(constrained.size) { c ->
                bounded(c, system.point[c] + constrained[c], lower, upper)
            }
            linearize(state, projected)?.takeIf { it.error <= required }?.let { return it }
        }
        return backtrackStep(state, system, constrained ?: change)
            ?: if (constrained != null) backtrackStep(state, system, change) else null
    }

    private fun backtrackStep(
        state: LocalSearchState,
        system: LinearizedSystem,
        direction: DoubleArray,
    ): LinearizedSystem? {
        val lower = state.problem.realLower
        val upper = state.problem.realUpper
        val maxSteps = state.tuning.continuousPolishLineSearchBacktracks
        var alpha = 0.5
        var step = 0
        while (step++ < maxSteps) {
            state.checkScoringWork()
            val trial = DoubleArray(direction.size) { c ->
                bounded(c, system.point[c] + alpha * direction[c], lower, upper)
            }
            val threshold = (1.0 - REAL_POLISH_DAMPED_DECREASE_FRACTION * alpha) * system.error
            linearize(state, trial)?.takeIf { it.error <= threshold }?.let { return it }
            alpha *= 0.5
        }
        return null
    }

    private fun bounded(column: Int, value: Double, lower: DoubleArray, upper: DoubleArray): Double =
        if (movable[column]) value.coerceIn(lower[column], upper[column]) else value

    private fun linearize(state: LocalSearchState, point: DoubleArray): LinearizedSystem? {
        for (v in point) if (!v.isFinite()) return null
        val system = LinearizedSystem(point, movable)
        for (i in linearRows.indices) {
            state.checkScoringWork()
            if (!rowActive[i]) continue
            system.addLinearRow(linearRows[i], discreteBase[i], rowLo[i], rowHi[i])
        }
        val reader = RealReader { point[it] }
        for (op in computed) {
            state.checkScoringWork()
            if (!system.addComputed(state, op, reader)) return null
        }
        return system
    }

    companion object {
        fun build(state: LocalSearchState): ContinuousPolishState {
            val problem = state.problem
            val nReals = problem.numRealVars
            val movable = BooleanArray(nReals) { r -> problem.realLower[r] < problem.realUpper[r] }
            val hasMovable = movable.any { it }
            val rows = ArrayList<FloatLinearInvariant>()
            val ops = ArrayList<ComputedReal>()
            if (hasMovable) {
                for (fid in problem.factors.indices) {
                    val factor = problem.factors[fid]
                    if (factor is Linear) {
                        val inv = state.factors[fid] as? FloatLinearInvariant
                        if (inv != null && inv.realColumns.isNotEmpty()) rows.add(inv)
                    } else {
                        ComputedReal.of(factor)?.let { ops.add(it) }
                    }
                }
            }
            return ContinuousPolishState(movable, hasMovable, rows.toTypedArray(), ops.toTypedArray())
        }
    }
}

// Sparse row-normalized Jacobian system at one continuous point, solved via conjugate gradients on the normal
// equations J * J^T * y = r (accumulating x = J^T * y directly without forming J * J^T).
private class LinearizedSystem(
    val point: DoubleArray,
    private val movable: BooleanArray,
) {
    private val scale = DoubleArray(point.size) { if (movable[it]) max(1.0, abs(point[it])) else 0.0 }
    private val starts = IntArrayList().apply { add(0) }
    private var slopes = DoubleArray(REAL_POLISH_INITIAL_ENTRIES)
    private var columns = IntArray(slopes.size)
    private var entries = 0
    private var gaps = DoubleArray(REAL_POLISH_INITIAL_ROWS)

    var error: Double = 0.0
        private set

    fun addLinearRow(row: FloatLinearInvariant, discreteBase: Double, lo: Double, hi: Double) {
        var sum = discreteBase
        val cols = row.realColumns
        val weights = row.realWeights
        for (k in cols.indices) sum += weights[k] * point[cols[k]]
        if (!sum.isFinite()) return
        val target = when {
            sum < lo || lo == hi -> lo
            sum > hi -> hi
            else -> return
        }
        for (k in cols.indices) entry(cols[k], weights[k])
        finish(target - sum)
    }

    fun addComputed(state: LocalSearchState, op: ComputedReal, reader: RealReader): Boolean {
        val here = op.value(state, reader)
        if (!here.isFinite()) return false
        var ok = true
        op.forEachSlope(state, reader) { k, slope ->
            if (!ok) return@forEachSlope
            val col = op.operands[k]
            if (!movable[col]) return@forEachSlope
            val s = if (slope.isFinite()) slope else finiteDifferenceSlope(state, op, col, here)
            if (!s.isFinite()) {
                ok = false
            } else {
                entry(col, s)
            }
        }
        if (!ok) return false
        entry(op.result, -1.0)
        finish(point[op.result] - here)
        return true
    }

    private fun finiteDifferenceSlope(
        state: LocalSearchState,
        op: ComputedReal,
        col: Int,
        here: Double,
    ): Double {
        val at = point[col]
        val width = REAL_POLISH_SLOPE_WIDTH * max(1.0, abs(at))
        val above = op.value(state) { r -> if (r == col) at + width else point[r] }
        val below = op.value(state) { r -> if (r == col) at - width else point[r] }
        return when {
            above.isFinite() && below.isFinite() -> (above - below) / (2.0 * width)
            above.isFinite() -> (above - here) / width
            below.isFinite() -> (here - below) / width
            else -> Double.NaN
        }
    }

    private fun entry(column: Int, slope: Double) {
        if (slope == 0.0 || !movable[column]) return
        if (entries == slopes.size) {
            slopes = slopes.copyOf(2 * entries)
            columns = columns.copyOf(slopes.size)
        }
        slopes[entries] = slope * scale[column]
        columns[entries] = column
        entries++
    }

    private fun finish(gap: Double) {
        val from = starts[starts.size - 1]
        // Merge duplicate columns in small nonlinear rows (e.g. x * x = z or aliased output) so the row norm is exact.
        if (entries - from in 2..8) coalesceSmallRow(from)
        var norm = 0.0
        for (k in from until entries) norm += slopes[k] * slopes[k]
        norm = sqrt(norm)
        if (norm == 0.0 || !norm.isFinite()) {
            entries = from
            return
        }
        for (k in from until entries) slopes[k] /= norm
        val row = starts.size - 1
        if (row == gaps.size) gaps = gaps.copyOf(2 * gaps.size)
        gaps[row] = gap / norm
        error = max(error, abs(gaps[row]))
        starts.add(entries)
    }

    private fun coalesceSmallRow(from: Int) {
        var write = from
        for (read in from until entries) {
            val col = columns[read]
            val s = slopes[read]
            var merged = false
            for (prev in from until write) {
                if (columns[prev] == col) {
                    slopes[prev] += s
                    merged = true
                    break
                }
            }
            if (!merged) {
                columns[write] = col
                slopes[write] = s
                write++
            }
        }
        entries = write
    }

    fun leastChange(state: LocalSearchState, frozen: BooleanArray? = null): DoubleArray? {
        val rows = starts.size - 1
        if (rows == 0) return null
        val change = leastChangeScaled(state, gaps.copyOf(rows), frozen) ?: return null
        for (c in change.indices) {
            change[c] *= scale[c]
            if (!change[c].isFinite()) return null
        }
        return change
    }

    @Suppress("ReturnCount")
    fun projectedDescentDirection(
        state: LocalSearchState,
        coeffs: DoubleArray,
        lower: DoubleArray,
        upper: DoubleArray,
    ): DoubleArray? {
        val n = scale.size
        val frozen = BooleanArray(n)
        val negGrad = DoubleArray(n)
        var hasFree = false
        val limit = minOf(n, coeffs.size)
        for (c in 0 until n) {
            if (!movable[c]) {
                frozen[c] = true
                continue
            }
            val g = if (c < limit) coeffs[c] * scale[c] else 0.0
            if ((point[c] <= lower[c] && g > 0.0) || (point[c] >= upper[c] && g < 0.0)) {
                frozen[c] = true
                continue
            }
            if (g != 0.0) {
                negGrad[c] = -g
                hasFree = true
            }
        }
        if (!hasFree) return null
        val rows = starts.size - 1
        val projectedScaled = if (rows == 0) {
            negGrad
        } else {
            val rhs = DoubleArray(rows)
            multiply(negGrad) { row, value -> rhs[row] = value }
            val correction = leastChangeScaled(state, rhs, frozen) ?: return null
            DoubleArray(n) { c -> if (frozen[c]) 0.0 else negGrad[c] - correction[c] }
        }
        var normSq = 0.0
        var directional = 0.0
        for (c in 0 until n) {
            val pc = projectedScaled[c]
            if (!pc.isFinite()) return null
            normSq += pc * pc
            if (c < limit && !frozen[c]) directional += coeffs[c] * scale[c] * pc
        }
        if (normSq <= REAL_POLISH_SETTLED * REAL_POLISH_SETTLED || directional >= 0.0) return null
        val norm = sqrt(normSq)
        return DoubleArray(n) { c -> (projectedScaled[c] / norm) * scale[c] }
    }

    private fun leastChangeScaled(
        state: LocalSearchState,
        rhs: DoubleArray,
        frozen: BooleanArray? = null,
    ): DoubleArray? {
        val rows = rhs.size
        val maxIterations = state.tuning.continuousPolishMaxIterations
        val change = DoubleArray(scale.size)
        val gradient = DoubleArray(scale.size)
        accumulateTranspose(rhs, frozen, gradient)
        val direction = gradient.copyOf()
        val image = DoubleArray(rows)
        var energy = squared(gradient)
        val settled = energy * REAL_POLISH_GRADIENT_DECREASE * REAL_POLISH_GRADIENT_DECREASE
        val workSteps = 1 + entries / REAL_POLISH_ENTRIES_PER_CHARGE
        for (iteration in 0 until minOf(rows, maxIterations)) {
            if (energy <= settled) break
            repeat(workSteps) { state.checkScoringWork() }
            var curvature = 0.0
            multiply(direction) { row, value ->
                image[row] = value
                curvature += value * value
            }
            if (curvature == 0.0) break
            val length = energy / curvature
            for (c in change.indices) change[c] += length * direction[c]
            for (r in rhs.indices) rhs[r] -= length * image[r]
            gradient.fill(0.0)
            accumulateTranspose(rhs, frozen, gradient)
            val nextEnergy = squared(gradient)
            val carried = nextEnergy / energy
            for (c in direction.indices) direction[c] = gradient[c] + carried * direction[c]
            energy = nextEnergy
        }
        for (c in change.indices) if (!change[c].isFinite()) return null
        return change
    }

    private inline fun multiply(vector: DoubleArray, emit: (Int, Double) -> Unit) {
        for (row in 0 until starts.size - 1) {
            var sum = 0.0
            for (k in starts[row] until starts[row + 1]) sum += slopes[k] * vector[columns[k]]
            emit(row, sum)
        }
    }

    private fun accumulateTranspose(vector: DoubleArray, frozen: BooleanArray?, out: DoubleArray) {
        for (row in vector.indices) {
            for (k in starts[row] until starts[row + 1]) {
                val col = columns[k]
                if (frozen == null || !frozen[col]) out[col] += slopes[k] * vector[row]
            }
        }
    }

    private fun squared(values: DoubleArray): Double {
        var sum = 0.0
        for (v in values) sum += v * v
        return sum
    }
}
