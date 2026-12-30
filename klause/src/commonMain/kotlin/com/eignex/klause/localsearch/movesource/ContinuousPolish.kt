package com.eignex.klause.localsearch.movesource

import com.eignex.klause.arithmetic.nonlinear.LinearizedSystem
import com.eignex.klause.arithmetic.nonlinear.PointPolish
import com.eignex.klause.arithmetic.nonlinear.PointPolishLimits
import com.eignex.klause.arithmetic.nonlinear.PolishedModel
import com.eignex.klause.arithmetic.nonlinear.differenceQuotient
import com.eignex.klause.arithmetic.nonlinear.differenceWidth
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.localsearch.ComputedReal
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.REAL_POLISH_ENTRIES_PER_CHARGE
import com.eignex.klause.localsearch.REAL_POLISH_FEASIBLE_ERROR_FLOOR
import com.eignex.klause.localsearch.REAL_POLISH_INITIAL_ENTRIES
import com.eignex.klause.localsearch.REAL_POLISH_STRICT_MARGIN_FLOOR
import com.eignex.klause.localsearch.RealReader
import com.eignex.klause.localsearch.factor.arithmetic.FloatLinearInvariant
import com.eignex.klause.solution.Move
import com.eignex.klause.solver.objective.LinearObjective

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
        val model = AssignmentModel(state)
        val initial = model.linearize(start) ?: return null
        val steps = PointPolish(model, movable, lower, upper, limitsOf(tuning))
        val closed = steps.close(initial)
        val obj = state.shaping.objective as? LinearObjective
        val feasLimit = maxOf(state.realSolveTolerance, REAL_POLISH_FEASIBLE_ERROR_FLOOR)
        val allowObjectiveDescent = obj != null &&
            tuning.continuousPolishObjectiveSteps > 0 &&
            hasRealObjectiveWeight(obj) &&
            closed.error <= feasLimit &&
            (state.cost == 0L || state.shaping.shapingLambda > 0.0)
        val system = if (allowObjectiveDescent) {
            steps.descend(closed, obj.realCoefficientValues, constant = 0.0, feasLimit)
        } else {
            closed
        }
        return system.point.takeIf { system !== initial }
    }

    private fun limitsOf(tuning: LocalSearchTuning) = PointPolishLimits(
        maxRounds = tuning.continuousPolishMaxRounds,
        maxIterations = tuning.continuousPolishMaxIterations,
        requiredDecrease = tuning.continuousPolishRequiredDecrease,
        lineSearchBacktracks = tuning.continuousPolishLineSearchBacktracks,
        objectiveSteps = tuning.continuousPolishObjectiveSteps,
        objectiveBacktracks = tuning.continuousPolishObjectiveBacktracks,
        objectiveReprojRounds = tuning.continuousPolishObjectiveReprojRounds,
    )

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

    // Its charges throw when the work runs out, so it never reports stopped.
    private inner class AssignmentModel(private val state: LocalSearchState) : PolishedModel {
        override fun chargeStep() = state.checkScoringWork()

        override fun chargeIteration(entries: Int) {
            repeat(1 + entries / REAL_POLISH_ENTRIES_PER_CHARGE) { state.checkScoringWork() }
        }

        override fun stopped(): Boolean = false

        override fun linearize(point: DoubleArray): LinearizedSystem? {
            for (v in point) if (!v.isFinite()) return null
            val system = LinearizedSystem(point, movable, REAL_POLISH_INITIAL_ENTRIES)
            for (i in linearRows.indices) {
                state.checkScoringWork()
                if (!rowActive[i]) continue
                addLinearRow(system, linearRows[i], discreteBase[i], rowLo[i], rowHi[i])
            }
            val reader = RealReader { point[it] }
            for (op in computed) {
                state.checkScoringWork()
                if (!addComputed(system, op, reader)) return null
            }
            return system
        }

        private fun addLinearRow(
            system: LinearizedSystem,
            row: FloatLinearInvariant,
            discreteBase: Double,
            lo: Double,
            hi: Double,
        ) {
            val point = system.point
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
            for (k in cols.indices) system.entry(cols[k], weights[k])
            finish(system, target - sum)
        }

        private fun addComputed(system: LinearizedSystem, op: ComputedReal, reader: RealReader): Boolean {
            val here = op.value(state, reader)
            if (!here.isFinite()) return false
            var ok = true
            op.forEachSlope(state, reader) { k, slope ->
                if (!ok) return@forEachSlope
                val col = op.operands[k]
                if (!movable[col]) return@forEachSlope
                val s = if (slope.isFinite()) slope else finiteDifferenceSlope(system.point, op, col, here)
                if (!s.isFinite()) {
                    ok = false
                } else {
                    system.entry(col, s)
                }
            }
            if (!ok) return false
            system.entry(op.result, -1.0)
            finish(system, system.point[op.result] - here)
            return true
        }

        private fun finiteDifferenceSlope(point: DoubleArray, op: ComputedReal, col: Int, here: Double): Double {
            val at = point[col]
            val width = differenceWidth(at)
            val above = op.value(state) { r -> if (r == col) at + width else point[r] }
            val below = op.value(state) { r -> if (r == col) at - width else point[r] }
            return differenceQuotient(below, here, above, width)
        }

        private fun finish(system: LinearizedSystem, gap: Double) {
            system.mergeRepeatedColumns()
            val norm = system.rowNorm()
            if (norm == 0.0 || !norm.isFinite()) system.dropRow() else system.closeRow(gap, norm)
        }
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
