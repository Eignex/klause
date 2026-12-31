package com.eignex.klause.lp.backtrack

import com.eignex.klause.bnb.BnbBoundChange
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.bnbObjectiveClosureTolerance
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpNodeOverhead
import com.eignex.klause.lp.bounding.checkOrdinaryRootBound
import com.eignex.klause.lp.bounding.extent
import com.eignex.klause.lp.cut.RootCutDeferred
import com.eignex.klause.lp.cut.RootCutInfeasible
import com.eignex.klause.lp.cut.RootCutPoint
import com.eignex.klause.lp.cut.RootCutProgress
import com.eignex.klause.lp.cut.RootCutRound
import com.eignex.klause.lp.cut.RootCutStep
import com.eignex.klause.lp.cut.separateRootCuts
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.adaptedTo
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.primal.LpDiveStep
import com.eignex.klause.lp.primal.LpPrimalScope
import com.eignex.klause.lp.primal.LpPrimalTuning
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
import com.eignex.klause.util.ExecutionControl
import kotlin.time.TimeSource

// One root relaxation held across slices: solved, cut, read for the root bound, then searched for an incumbent near
// its optimum. Its LP and cut rows survive a slice that ends inside any of these stages, because the first slices of
// a portfolio are shorter than the root work of a large model.
internal class LpRootStep private constructor(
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
    private var point: FloatLpResult? = null
    private var stage = Stage.SOLVE
    private var resolving = false
    private var interruptedDives = 0

    // The relaxation invents an endpoint for an open source side, and a cut rounds from it. Such a model gets no cuts,
    // no bound and no refutation here.
    private val open = engine.problem.intBounds.hasOpenSides

    val pending: Boolean get() = stage != Stage.DONE

    // The relaxation or its cuts admit no point.
    var refuted = false
        private set

    // Leaves out what is left of the step; its LP still completes proposals.
    fun abandon() {
        stage = Stage.DONE
    }

    // Runs until done or until `stop`, which may end the slice only. Returns the accepted incumbent, if any.
    fun advance(stop: ExecutionControl, guide: Sample?, accept: (Sample) -> Sample?): Sample? {
        val started = TimeSource.Monotonic.markNow()
        val entered = stage
        var found: Sample? = null
        try {
            if (stage == Stage.SOLVE && !stop()) solveRoot(stop)
            if (stage == Stage.SEPARATE && !stop()) separate(stop)
            if (stage == Stage.DIVE && !stop()) found = dive(stop, guide, accept)
            return found
        } finally {
            val outcome = if (found != null) "PROPOSED" else if (pending) "PAUSED_$stage" else "DONE_FROM_$entered"
            engine.sink.lp.observePrimalPhase("ROOT_STEP", outcome, started.elapsedNow().inWholeNanoseconds)
        }
    }

    private fun solveRoot(stop: ExecutionControl) {
        point = solve(null, stop)
        stage = when {
            point != null -> Stage.SEPARATE
            !refuted && stop() && !lifetime() -> Stage.SOLVE
            else -> Stage.DONE
        }
    }

    // Null when the solve paused or ended without an optimum; `solver.floatPaused` holds a paused one.
    private fun solve(warm: Basis?, stop: ExecutionControl): FloatLpResult? {
        val solved = solver.advanceFloat(
            quantum = 0L,
            allowance = LpFloatAllowance(engine.effectiveRootWorkLimit(), 0),
            token = lifetime,
            warm = warm,
            shouldPause = { stop() },
        )
        engine.observeRootWork(solver.lastMetrics, finished = !solver.floatPaused)
        // The numerical engine's verdict is final. A false claim is fixed in the simplex, not by a second check here.
        if (!open && !solver.floatPaused && solver.lastFloatTermination == LpFloatTermination.INFEASIBLE_CANDIDATE) {
            refuted = true
        }
        return solved?.second?.takeIf { it.optimal }
    }

    private fun separate(stop: ExecutionControl) {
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
                maxRounds = cutTuning.defaultRootCutRounds,
                numericalMode = true,
                feasibilityTolerance = tolerance,
                stop = stop,
                nextRowId = { nextRowId++ },
                onModelCutWork = engine::noteRootOverhead,
                tuning = cutTuning,
                progress = progress,
                resolve = { round, previous -> append(round, previous, stop) },
            )
            if (resolving || !progress.completed) return
        }
        if (refuted) {
            stage = Stage.DONE
            return
        }
        stage = Stage.DIVE
        relaxer.globalRows = rows
        engine.sink.lp.observeCuts(rows.size)
        val model = solver.state.ownerWorkingModel()
        if (!open && model != null) {
            engine.checkOrdinaryRootBound(relaxation.withModel(model), point, null, lifetime, recordContinued = true)
        }
    }

    private fun append(
        round: RootCutRound,
        previous: RootCutPoint<FloatLpResult>,
        stop: ExecutionControl,
    ): RootCutStep<FloatLpResult>? {
        if (!solver.append(emptyList(), round.rows, scoped = false, token = lifetime)) return null
        round.rows.mapNotNullTo(rows) { LpGlobalRow.of(it.terms, it.rhs.approximation, relaxation) }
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
        val found = probe(root, stop, accept) { runLpRens(root.primal, guide, Double.POSITIVE_INFINITY) }
            ?: probe(root, stop, accept) { runLpDiving(root.primal, guide, tuning.divingMaxSteps) }
        val interrupted = found == null && stop() && !lifetime()
        if (!interrupted || ++interruptedDives >= tuning.rootDiveMaxInterruptions) stage = Stage.DONE
        return found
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
                        problem = engine.problem,
                        session = session,
                        relaxation = relaxation,
                        objectiveConstant = relaxation.objectiveConstant.toDouble(),
                        objectiveClosureTolerance = bnbObjectiveClosureTolerance(tolerance),
                        integralityTolerance = lpIntegralityTolerance(tolerance),
                        tuning = tuning,
                        stop = stop,
                        resolveLp = ::resolve,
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
        val bools = BooleanArray(problem.numBoolVars) { session.boolValue(it) ?: return null }
        val ints = LongArray(problem.numIntVars) { variable ->
            val domain = session.intDomain(variable)
            if (!domain.isFixed) return null
            domain.min
        }
        val leaf = Sample(bools, ints)
        if (problem.numRealVars == 0) return leaf
        return when (val step = resolve(Int.MAX_VALUE, stop)) {
            is LpDiveStep.Optimal -> leaf.copy(reals = relaxation.floatReals(step.result.primal, problem))
            LpDiveStep.Infeasible, LpDiveStep.Stopped -> null
        }
    }

    // A proposal that fixes every discrete column, with the continuous values the root LP gives it. The point as it
    // came when it has them already or the LP does not decide; null when the LP admits no values.
    fun completeReals(proposal: Sample, stop: ExecutionControl): Sample? {
        val problem = engine.problem
        val basis = point?.basis
        if (proposal.numRealVars == problem.numRealVars || basis == null || stop()) return proposal
        val bounds = tightenedBounds(
            bool = { proposal.boolValue(it) },
            int = { proposal.intValue(it).let { value -> value..value } },
        )
        val solved = driver.withPrimalScope(basis, stop) {
            it.assertBoundsAndSolve(bounds, engine.effectiveRootWorkLimit(), Int.MAX_VALUE, stop)
        }
        engine.observeRootWork(solver.lastMetrics)
        return when (solved) {
            is LpDiveStep.Optimal -> proposal.copy(reals = relaxation.floatReals(solved.result.primal, problem))
            LpDiveStep.Infeasible -> proposal.takeIf { open }
            LpDiveStep.Stopped, null -> proposal
        }
    }

    private fun sessionBounds(): List<BnbBoundChange> = tightenedBounds(
        bool = { session.boolValue(it) },
        int = { session.intDomain(it).let { domain -> domain.min..domain.max } },
    )

    private inline fun tightenedBounds(bool: (Int) -> Boolean?, int: (Int) -> LongRange): List<BnbBoundChange> {
        val model = relaxation.model
        val changes = ArrayList<BnbBoundChange>()
        for (column in relaxation.colVarId.indices) {
            val variable = relaxation.colVarId[column]
            if (variable < 0 || relaxation.colRealId[column] >= 0) continue
            val lower: Long
            val upper: Long
            if (relaxation.colIsBool[column]) {
                val value = bool(variable) ?: continue
                lower = if (value) 1L else 0L
                upper = lower
            } else {
                val range = int(variable)
                lower = range.first
                upper = range.last
            }
            if (!model.hasFiniteLower(column) || lower > model.lowerD(column)) {
                changes.add(BnbBoundChange(column, upper = false, lower))
            }
            if (!model.hasFiniteUpper(column) || upper < model.upperD(column)) {
                changes.add(BnbBoundChange(column, upper = true, upper))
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

    companion object {
        // Null when the model has no linear relaxation to work on. The assembly runs to its end whatever the slice, so
        // that a slice shorter than it still makes progress; `lifetime` stops it.
        fun open(engine: LpEngine, lifetime: ExecutionControl): LpRootStep? {
            val relaxer = engine.lpRelaxer
            if (relaxer == null || !engine.solveContext.numericalDeductions || lifetime()) return null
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
