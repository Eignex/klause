package com.eignex.klause.lp.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbBoundChange
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.BnbPrimalLpScope
import com.eignex.klause.lp.bnb.bnbObjectiveClosureTolerance
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpNodeOverhead
import com.eignex.klause.lp.bounding.checkOrdinaryRootBound
import com.eignex.klause.lp.bounding.extent
import com.eignex.klause.lp.cut.RootCutDeferred
import com.eignex.klause.lp.cut.RootCutInfeasible
import com.eignex.klause.lp.cut.RootCutPoint
import com.eignex.klause.lp.cut.RootCutProgress
import com.eignex.klause.lp.cut.RootCutStep
import com.eignex.klause.lp.cut.separateRootCuts
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.adaptedTo
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.primal.LpDiveStep
import com.eignex.klause.lp.primal.LpPrimalScope
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.lp.primal.allDiscreteFixed
import com.eignex.klause.lp.primal.pinnedDiscreteLeaf
import com.eignex.klause.lp.primal.runLpDiving
import com.eignex.klause.lp.primal.runLpRens
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpGlobalRow
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.floatReals
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.time.TimeSource

// One root relaxation held across slices: solved, cut, read for the root bound, then searched for an incumbent near
// its optimum. Its LP and cut rows survive a slice that ends inside any of these stages, because the first slices of
// a portfolio are shorter than the root work of a large model.
@InternalKlauseApi
class LpRootStep private constructor(
    private val engine: LpEngine,
    private val relaxer: CpToLpRelaxation,
    private val lifetime: ExecutionControl,
    private val session: PropagationSession,
    private val relaxation: LpRelaxation,
    private val driver: BnbNodeLpDriver,
) : AutoCloseable {
    private enum class Stage { SOLVE, SEPARATE, DIVE, DONE }

    private val solver get() = driver.solver
    private val tolerance = engine.solveContext.feasibilityTolerance
    private val tuning = LpPrimalTuning.DEFAULT
    private val cutTuning = engine.cutTuning
    private val progress = RootCutProgress()
    private val rows = ArrayList<LpGlobalRow>()
    private var nextRowId = solver.state.rows.lastId + 1L
    private val numericalMode = engine.solveContext.numericalDeductions
    private var point: FloatLpResult? = null
    private var stage = Stage.SOLVE
    private var resolving = false
    private var savedObjective: ExactLpObjective? = null
    private var pumpBasis: Basis? = null
    private var livePumpBasis = false

    // The relaxation invents an endpoint for an open source side, and a cut rounds from it. Such a model gets no cuts,
    // no bound and no refutation here.
    private val open = engine.problem.intBounds.hasOpenSides

    val pending: Boolean get() = stage != Stage.DONE
    val pumpPaused: Boolean get() = solver.floatPaused

    // The relaxation or its cuts admit no point.
    var refuted = false
        private set

    var infeasibleCompletions = 0
        private set

    // Leaves out what is left of the step; its LP still completes proposals.
    fun abandon() {
        stage = Stage.DONE
    }

    // Runs until done or until `stop`, which may end the slice only. When `deferDive` is true, a slice that solved or
    // separated pauses before diving so the dive starts with a fresh slice. Returns the accepted incumbent, if any.
    fun advance(
        stop: ExecutionControl, guide: Sample?, onBound: (Double) -> Unit = {}, deferDive: Boolean = false,
        accept: (Sample) -> Sample?,
    ): Sample? {
        val started = TimeSource.Monotonic.markNow()
        val entered = stage
        var found: Sample? = null
        try {
            if (stage == Stage.SOLVE && !stop()) solveRoot(stop, onBound)
            if (stage == Stage.SEPARATE && !stop()) separate(stop, onBound)
            val defer = deferDive && !open && engine.params.lpPlan.cuts && entered != Stage.DIVE
            if (stage == Stage.DIVE && !stop() && !defer) {
                stage = Stage.DONE
                found = dive(stop, guide, accept)
            }
            return found
        } finally {
            val outcome = if (found != null) "PROPOSED" else if (pending) "PAUSED_$stage" else "DONE_FROM_$entered"
            engine.sink.lp.observePrimalPhase("ROOT_STEP", outcome, started.elapsedNow().inWholeNanoseconds)
        }
    }

    private fun publishBound(onBound: (Double) -> Unit) {
        val model = if (!open) solver.state.ownerWorkingModel() else null
        if (model == null) return
        engine.checkOrdinaryRootBound(relaxation.withModel(model), point, null, lifetime, recordContinued = true)
        engine.continuedRootLowerBound?.let(onBound)
    }

    private fun solveRoot(stop: ExecutionControl, onBound: (Double) -> Unit) {
        point = solve(null, stop)
        if (point != null) publishBound(onBound)
        stage = when {
            point != null -> Stage.SEPARATE
            !refuted && stop() && !lifetime() -> Stage.SOLVE
            else -> Stage.DONE
        }
    }

    // Null when the solve paused or ended without an optimum; `solver.floatPaused` holds a paused one.
    private fun solve(warm: Basis?, stop: ExecutionControl): FloatLpResult? {
        val solved = solver.advanceFloat(
            0L, LpFloatAllowance(engine.effectiveRootWorkLimit(), 0), lifetime, warm = warm, shouldPause = { stop() },
        )
        engine.observeRootWork(solver.lastMetrics, finished = !solver.floatPaused)
        // The numerical engine's verdict is final. A false claim is fixed in the simplex, not by a second check here.
        if (!open && numericalMode && !solver.floatPaused &&
            solver.lastFloatTermination == LpFloatTermination.INFEASIBLE_CANDIDATE
        ) refuted = true
        return solved?.second?.takeIf { it.optimal }
    }

    private fun separate(stop: ExecutionControl, onBound: (Double) -> Unit) {
        if (!open && engine.params.lpPlan.cuts) {
            if (resolving) {
                val resumed = solve(null, stop)
                if (resumed == null) {
                    if (refuted || !stop() || lifetime()) stage = Stage.DONE
                    return
                }
                resolving = false
                point = resumed
            }
            point = solver.separateRootCuts(
                initial = cutPoint(checkNotNull(point)),
                numericalMode = numericalMode,
                feasibilityTolerance = tolerance, stop = stop, nextRowId = { nextRowId++ },
                onModelCutWork = engine::noteRootOverhead, tuning = cutTuning, progress = progress,
                resolve = { cuts, previous -> append(cuts, previous, stop) },
            )
            if (resolving || !progress.completed) return
        }
        if (refuted) {
            stage = Stage.DONE
            return
        }
        if (rows.isNotEmpty()) relaxer.globalRows = rows
        engine.installRootRelaxation(point?.basis, invalidateLayout = rows.isNotEmpty())
        engine.sink.lp.observeCuts(rows.size)
        publishBound(onBound)
        engine.retainRootPrimalGuidance(relaxation, point, copyWith = null)
        stage = Stage.DIVE
    }

    private fun append(
        cuts: List<LpScopedRow>,
        previous: RootCutPoint<FloatLpResult>,
        stop: ExecutionControl,
    ): RootCutStep<FloatLpResult>? {
        if (!solver.append(emptyList(), cuts, scoped = false, token = lifetime)) return null
        cuts.mapNotNullTo(rows) {
            LpGlobalRow.of(it.terms, it.rhs, relaxation, !numericalMode, cutTuning.modelCutMaxIntCoeff)
        }
        val next = solve(previous.basis?.adaptedTo(solver.state.model), stop)
        return when {
            next != null -> cutPoint(next)
            refuted -> RootCutInfeasible(previous.result)
            stop() && !lifetime() -> {
                resolving = true
                RootCutDeferred(previous.result)
            }
            else -> null
        }
    }

    private fun cutPoint(result: FloatLpResult) = RootCutPoint(result, result.objective, result.primal, result.basis)

    // First among the points that keep the integral values of the cut optimum, then by a dive from it.
    private fun dive(stop: ExecutionControl, guide: Sample?, accept: (Sample) -> Sample?): Sample? {
        val root = checkNotNull(point)
        return probe(root, stop, accept) { runLpRens(root.primal, guide, Double.POSITIVE_INFINITY) }
            ?: probe(root, stop, accept) { runLpDiving(root.primal, guide, tuning.divingMaxSteps) }
    }

    private fun probe(
        root: FloatLpResult,
        stop: ExecutionControl,
        accept: (Sample) -> Sample?,
        search: LpPrimalScope<Sample>.() -> Sample?,
    ): Sample? {
        if (stop() || session.fixpointCancelled) return null
        return try {
            session.withProbeInvocation(stop) {
                driver.withPrimalScope(root.basis, stop) { lpScope ->
                    fun resolve(iterationLimit: Int, step: ExecutionControl): LpDiveStep = lpScope.assertBoundsAndSolve(
                        sessionBounds(), engine.effectiveRootWorkLimit(), iterationLimit, step,
                    ).also { engine.observeRootWork(solver.lastMetrics) }
                    LpPrimalScope(
                        problem = engine.problem, session = session, relaxation = relaxation,
                        objectiveConstant = relaxation.objectiveConstant.toDouble(),
                        objectiveClosureTolerance = bnbObjectiveClosureTolerance(tolerance),
                        integralityTolerance = lpIntegralityTolerance(tolerance),
                        tuning = tuning, stop = stop, resolveLp = ::resolve,
                        completeLeaf = { leafStop -> complete(::resolve, leafStop)?.let(accept) },
                    ).search()
                }
            }
        } finally {
            session.popToLevel(0)
        }
    }

    // The fixed leaf with the continuous values its own LP gives, which spares the acceptance a second LP.
    private fun complete(resolve: (Int, ExecutionControl) -> LpDiveStep, stop: ExecutionControl): Sample? {
        val problem = engine.problem
        val leaf = pinnedDiscreteLeaf(session)?.takeIf { allDiscreteFixed(problem, session) } ?: return null
        if (problem.numRealVars == 0 || !numericalMode) return leaf
        return when (val step = resolve(Int.MAX_VALUE, stop)) {
            is LpDiveStep.Optimal -> leaf.copy(reals = relaxation.floatReals(step.result.primal, problem))
            LpDiveStep.Infeasible, LpDiveStep.Stopped -> null
        }
    }

    fun pumpInitial(): Pair<LpRelaxation, DoubleArray>? = point?.let { relaxation to it.primal }

    // Solves a feasibility-pump distance objective on the cut-strengthened root LP, reusing live LU factors across
    // rounds and pausing at slice boundaries without losing pivot progress.
    fun solvePumpObjective(
        objective: LinearObjective, stop: ExecutionControl, onSliceStop: () -> Unit,
    ): Pair<LpRelaxation, DoubleArray>? {
        val root = point
        val offered = engine.rootSliceWorkAllowance()
        val remaining = engine.rootPrimalRemainingWork()
        if (root == null || lifetime() || remaining == 0L) return null
        if (stop() || (offered != null && offered <= 0L)) return null.also { onSliceStop() }
        val started = TimeSource.Monotonic.markNow()
        var outcome = "DECLINED"
        return try {
            val resuming = solver.floatPaused
            if (!resuming && !installPumpObjective(objective, stop)) {
                if (stop() && !lifetime()) outcome = "PAUSED".also { onSliceStop() }
                null
            } else advancePumpSolve(root.basis, resuming, offered ?: 0L, remaining, stop).let { (phase, solved) ->
                outcome = phase
                if (phase == "PAUSED" || (solved == null && stop() && !lifetime())) onSliceStop()
                solved
            }
        } finally {
            engine.sink.lp.observePrimalPhase("PRIMAL_LP_PRIMAL", outcome, started.elapsedNow().inWholeNanoseconds)
        }
    }

    private fun installPumpObjective(objective: LinearObjective, stop: ExecutionControl): Boolean {
        if (savedObjective == null) savedObjective = solver.state.model.objective
        val n = solver.state.model.n
        val zero = ExactLpNumber.of(0L)
        val costs = List(solver.state.model.numVars) { col ->
            val v = if (col < n) relaxation.colVarId[col] else -1
            val c = when {
                v < 0 || relaxation.colRealId[col] >= 0 -> 0L
                relaxation.colIsBool[col] ->
                    if (relaxation.boolColOf[v] == col) objective.boolWeightValues.getOrElse(v) { 0L } else 0L
                relaxation.intColOf[v] == col -> objective.intCoefficientValues.getOrElse(v) { 0L }
                else -> 0L
            }
            if (c == 0L) zero else ExactLpNumber.of(c)
        }
        return solver.replaceObjective(ExactLpObjective(costs), stop)
    }

    private fun advancePumpSolve(
        rootBasis: Basis, resuming: Boolean, quantum: Long, remaining: Long?, stop: ExecutionControl,
    ): Pair<String, Pair<LpRelaxation, DoubleArray>?> {
        val warm = if (resuming || (livePumpBasis && solver.hasRetainedFactors)) null
        else (pumpBasis ?: rootBasis).adaptedTo(solver.state.model)
        val solved = solver.advanceFloat(
            quantum, LpFloatAllowance(remaining?.coerceAtLeast(1L) ?: 0L, 0), lifetime, warm, { stop() },
        )
        engine.observeRootWork(solver.lastMetrics, finished = !solver.floatPaused)
        val result = solved?.second?.takeIf { it.optimal }
        livePumpBasis = result != null
        return when {
            solver.floatPaused -> "PAUSED" to null
            result != null -> "OPTIMAL" to (relaxation to result.primal).also { pumpBasis = result.basis }
            else -> (solver.lastFloatTermination?.name ?: "OTHER") to null
        }
    }

    // A proposal that fixes every discrete column, with the continuous values the root LP gives it. The point as it
    // came when it has them already or the LP does not decide; null when the LP admits no values. Keeps any active pump
    // objective and live LU factors intact for completion, restoring the original objective only when a feasible point
    // needs continuous re-optimization. Drops livePumpBasis after a pivoted infeasible completion so the next pump
    // solve warm-starts from the primal-feasible pump basis rather than a fixed-bound infeasible basis.
    fun completeReals(proposal: Sample, stop: ExecutionControl): Sample? {
        val problem = engine.problem
        val basis = point?.basis
        if (proposal.numRealVars == problem.numRealVars || basis == null || stop()) return proposal
        val bounds = tightenedBounds(proposal::boolValue) { proposal.intValue(it).let { v -> v..v } }
        val warm = if (livePumpBasis && solver.hasRetainedFactors) null else (pumpBasis ?: basis)
        var completionPivots = 0
        val solved = driver.withPrimalScope(warm, stop) { scope ->
            val first = scope.assertBoundsAndSolve(bounds, engine.effectiveRootWorkLimit(), Int.MAX_VALUE, stop)
            completionPivots = solver.lastMetrics.pivots
            engine.observeRootWork(solver.lastMetrics)
            reoptimizeCompletion(scope, first, stop)
        }
        val keptUnfixedBasis = solved is LpDiveStep.Optimal ||
            (solved == LpDiveStep.Infeasible && completionPivots == 0)
        livePumpBasis = keptUnfixedBasis && solver.hasRetainedFactors
        return when (solved) {
            is LpDiveStep.Optimal -> proposal.copy(reals = relaxation.floatReals(solved.result.primal, problem))
            LpDiveStep.Infeasible -> proposal.takeIf { open } ?: null.also { infeasibleCompletions++ }
            LpDiveStep.Stopped, null -> proposal
        }
    }

    private fun reoptimizeCompletion(scope: BnbPrimalLpScope, first: LpDiveStep, stop: ExecutionControl): LpDiveStep {
        val saved = savedObjective
        if (first !is LpDiveStep.Optimal || saved == null || !hasUnfixedObjectiveCost(saved) ||
            !solver.replaceObjective(saved, stop)
        ) return first
        savedObjective = null
        val refined = scope.assertBoundsAndSolve(emptyList(), engine.effectiveRootWorkLimit(), Int.MAX_VALUE, stop)
        engine.observeRootWork(solver.lastMetrics)
        return if (refined is LpDiveStep.Stopped) first else refined
    }

    private fun hasUnfixedObjectiveCost(objective: ExactLpObjective): Boolean =
        (0 until relaxation.model.n).any { col ->
            (relaxation.colVarId[col] < 0 || relaxation.colRealId[col] >= 0) && !objective.cost(col).value.isZero
        }

    fun restorePumpObjective() {
        val saved = savedObjective ?: return
        if (solver.replaceObjective(saved, ExecutionControl.Never)) savedObjective = null
    }

    private fun sessionBounds(): List<BnbBoundChange> =
        tightenedBounds(session::boolValue) { session.intDomain(it).let { d -> d.min..d.max } }

    private inline fun tightenedBounds(bool: (Int) -> Boolean?, int: (Int) -> LongRange): List<BnbBoundChange> {
        val model = relaxation.model
        val changes = ArrayList<BnbBoundChange>()
        for (column in relaxation.colVarId.indices) {
            val variable = relaxation.colVarId[column]
            if (variable < 0 || relaxation.colRealId[column] >= 0) continue
            val range = if (relaxation.colIsBool[column]) {
                val value = if (bool(variable) ?: continue) 1L else 0L
                value..value
            } else int(variable)
            if (!model.hasFiniteLower(column) || range.first > model.lowerD(column)) {
                changes.add(BnbBoundChange(column, upper = false, range.first))
            }
            if (!model.hasFiniteUpper(column) || range.last < model.upperD(column)) {
                changes.add(BnbBoundChange(column, upper = true, range.last))
            }
        }
        return changes
    }

    override fun close() {
        stage = Stage.DONE
        engine.primalPropagationWork += session.work
        session.releaseRetainedState()
        driver.close()
    }

    @InternalKlauseApi
    companion object {
        // Null when the model has no linear relaxation to work on. The assembly runs to its end whatever the slice, so
        // that a slice shorter than it still makes progress; `lifetime` stops it.
        fun open(engine: LpEngine, lifetime: ExecutionControl): LpRootStep? {
            val relaxer = engine.lpRelaxer ?: return null
            if ((!engine.solveContext.numericalDeductions && !engine.isLpTree) || lifetime()) return null
            val session = PropagationSession(engine.problem, lifetime)
            var step: LpRootStep? = null
            try {
                if (session.isUnsatAtRoot) return null
                val relaxation = relaxer.build(session, engine.lpGlobalCuts, lifetime)
                engine.noteRootOverhead(relaxation.model.extent() * LpNodeOverhead.BUILD)
                if (relaxation.model.n == 0) return null
                val exact = relaxation.model.authoritativeModel(lifetime) ?: return null
                val driver = BnbNodeLpDriver.open(exact, engine.solveContext, lifetime, pricing = engine.pricingOptions)
                return LpRootStep(engine, relaxer, lifetime, session, relaxation, driver).also { step = it }
            } catch (_: LpAssemblyCancelled) {
                return null
            } finally {
                if (step == null) session.releaseRetainedState()
            }
        }
    }
}
