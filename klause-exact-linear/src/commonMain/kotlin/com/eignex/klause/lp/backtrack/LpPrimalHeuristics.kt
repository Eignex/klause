package com.eignex.klause.lp.backtrack

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bound.linearLowerBound
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.ContiguousDomain
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpNodeOverhead
import com.eignex.klause.lp.bounding.PendingRootSolve
import com.eignex.klause.lp.bounding.RootRoundingStage
import com.eignex.klause.lp.bounding.RootRoundingWarmStart
import com.eignex.klause.lp.bounding.checkOrdinaryRootBound
import com.eignex.klause.lp.bounding.nonzeros
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.primal.LpRoundingMode
import com.eignex.klause.lp.primal.buildPumpDistanceObjective
import com.eignex.klause.lp.primal.perturbPumpRounding
import com.eignex.klause.lp.primal.pinTowardLp
import com.eignex.klause.lp.primal.pumpColTarget
import com.eignex.klause.lp.primal.pumpTargetKey
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.lp.relaxation.SessionDomains
import com.eignex.klause.lp.relaxation.modelUnder
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MutableExecutionControl
import com.eignex.klause.util.suppressing
import com.eignex.klause.util.work.WorkStep
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.round
import kotlin.random.Random
import kotlin.time.TimeMark
import kotlin.time.TimeSource

internal fun LpEngine.lpRoundingProbe(
    objective: LinearObjective,
    cancellation: ExecutionControl,
    initial: Sample? = null,
    accept: (Sample) -> Sample? = { it },
): Sample? {
    requireOpen()
    val started = TimeSource.Monotonic.markNow()
    var outcome = "RELAXATION_DECLINED"
    rootRoundingInterrupted = false
    rootRoundingAbandoned = false
    val pending = rootRoundingWarmStart?.takeIf { it.objective === objective }
    rootRoundingWarmStart = pending
    if (pending?.roundingComplete == true) {
        rootRoundingInterrupted = cancellation()
        if (!rootRoundingInterrupted) rootRoundingWarmStart = null
        sink.lp.observePrimalPhase("PRIMAL_ROUNDING",
            if (rootRoundingInterrupted) "COMPLETED_PENDING" else "COMPLETED_REUSED",
            started.elapsedNow().inWholeNanoseconds)
        return null
    }
    val retained = rootRoundingWarmStart
    var resumed = retained?.pinning
    var session = resumed ?: PropagationSession(problem, cancellation)
    var previousWork = if (resumed == null) 0L else session.work
    var keepPinning = resumed != null
    try {
        if (cancellation()) {
            rootRoundingInterrupted = true
            outcome = "CANCELLED"
            return null
        }
        if (session.isUnsatAtRoot) {
            outcome = "DISCRETE_ROOT_REJECTED"
            return null
        }
        val relaxation = retained?.relaxation ?: primalRelaxer(objective).build(session)
        if (relaxation.model.n == 0) {
            outcome = "EMPTY_RELAXATION"
            return null
        }
        val sourceProblem = if (retained == null) problem else retained.sourceProblem
        val baseline = if (isEngineRootScope(objective, sourceProblem)) {
            if (rootRoundingBaseline.isFinite()) {
                rootRoundingBaseline
            } else {
                linearLowerBound(objective, session).takeUnless { it == Long.MIN_VALUE }?.toDouble() ?: Double.NaN
            }
        } else {
            Double.NaN
        }
        val primal = retained?.primal?.also {
            sink.lp.observePrimalPhase("PRIMAL_LP_GUIDANCE", "REUSED", started.elapsedNow().inWholeNanoseconds)
        } ?: run {
            val result = try {
                solvePrimalRelaxation(
                    relaxation,
                    objective,
                    sourceProblem,
                    cancellation,
                    primal = false,
                    warm = retained?.basis,
                    retainCursor = true,
                    baseline = baseline,
                ) { iterate, termination ->
                    if (iterate?.optimal != true &&
                        (termination == LpFloatTermination.CANCELLED || termination == LpFloatTermination.WORK)
                    ) {
                        rootRoundingInterrupted = true
                    }
                    if (iterate != null && (iterate.optimal || termination == LpFloatTermination.CANCELLED ||
                            termination == LpFloatTermination.WORK)
                    ) {
                        rootRoundingWarmStart = RootRoundingWarmStart(objective, relaxation, iterate.basis,
                            sourceProblem = sourceProblem)
                    }
                }
            } catch (_: CheckedLongOverflowException) {
                return null
            } ?: run {
                if (rootRoundingAbandoned) outcome = "UNPRODUCTIVE"
                return null
            }
            retainRootPrimalGuidance(relaxation, result, copyWith = null, objective, sourceProblem)
            rootRoundingWarmStart?.takeIf {
                it.objective === objective && it.relaxation === relaxation
            }?.primal ?: result.primal
        }
        val seed = initial?.takeIf {
            it.numIntVars == problem.numIntVars && it.numBoolVars == problem.numBoolVars
        }
        val discrete = problem.numRealVars == 0
        val guidance = rootRoundingWarmStart?.takeIf {
            it.objective === objective && it.relaxation === relaxation && it.primal === primal
        }
        guidance?.pinning = session
        if (resumed != null) {
            sink.lp.observePrimalPhase("PRIMAL_CP_GUIDANCE", "REUSED", started.elapsedNow().inWholeNanoseconds)
        }
        val seen = HashSet<String>()
        fun completeStage(stage: RootRoundingStage) {
            if (guidance == null) return
            val next = if (discrete) null else stage.next()
            if (next == null) guidance.roundingComplete = true else guidance.stage = next
            if (stage == RootRoundingStage.SEED) guidance.seedSample = null
        }
        fun propose(stage: RootRoundingStage, rounding: LpRoundingMode, seed: Sample? = null): Sample? {
            if (cancellation()) {
                rootRoundingInterrupted = true
                return null
            }
            if (session.isUnsatAtRoot) return null
            keepPinning = false
            if (session.fixpointCancelled) {
                rootRoundingInterrupted = true
                outcome = "CANCELLED"
                return null
            }
            val sample = session.withProbeInvocation(cancellation) {
                pinToward(session, relaxation, rounding) { col ->
                    if (col !in relaxation.colVarId.indices) {
                        null
                    } else if (seed == null) {
                        primal.getOrNull(col)?.takeIf { it.isFinite() }
                    } else {
                        val variable = relaxation.colVarId[col]
                        if (relaxation.colIsBool[col]) {
                            if (seed.boolValue(variable)) 1.0 else 0.0
                        } else seed.intValue(variable).toDouble()
                    }
                }
            }
            if (sample == null && !session.fixpointCancelled && !session.probeCancelled && !cancellation()) {
                completeStage(stage)
            }
            if (session.fixpointCancelled || session.probeCancelled || cancellation()) {
                rootRoundingInterrupted = true
                keepPinning = !session.fixpointCancelled && (sample != null || session.probeCancelled)
                outcome = "CANCELLED"
                return null
            }
            if (sample == null) return null
            outcome = "PROPOSED"
            if (!seen.add(pumpTargetKey(sample.ints, sample.bools))) {
                completeStage(stage)
                return null
            }
            val accepted = accept(sample)
            if (accepted == null) {
                if (cancellation()) {
                    rootRoundingInterrupted = true
                    keepPinning = true
                    outcome = "CANCELLED"
                } else completeStage(stage)
            }
            return accepted
        }
        outcome = "PINNING_DECLINED"
        fun roundings(): Sample? {
            var stage = when {
                guidance == null || discrete -> RootRoundingStage.NEAREST
                else -> guidance.stage
            }
            while (true) {
                val activeSeed = if (stage == RootRoundingStage.SEED) {
                    val target = guidance?.seedSample ?: seed
                    if (target == null) {
                        completeStage(stage)
                        stage = RootRoundingStage.UP
                        guidance?.stage = stage
                        continue
                    }
                    guidance?.seedSample = target
                    target
                } else null
                val rounding = when (stage) {
                    RootRoundingStage.NEAREST, RootRoundingStage.SEED -> LpRoundingMode.NEAREST
                    RootRoundingStage.UP -> LpRoundingMode.UP
                    RootRoundingStage.DOWN -> LpRoundingMode.DOWN
                }
                propose(stage, rounding, activeSeed)?.let { return it }
                primalPropagationWork += session.work - previousWork
                previousWork = session.work
                if (rootRoundingInterrupted) return null
                if (stage == RootRoundingStage.DOWN || discrete) return null
                session.popToLevel(0)
                stage = stage.next() ?: return null
                guidance?.stage = stage
            }
        }
        return roundings()
    } finally {
        primalPropagationWork += session.work - previousWork
        if (cancellation()) rootRoundingInterrupted = true
        val guidance = rootRoundingWarmStart
        if (keepPinning && rootRoundingInterrupted && !session.fixpointCancelled &&
            guidance?.pinning === session
        ) {
            sink.lp.observePrimalPhase("PRIMAL_CP_GUIDANCE", "RETAINED", started.elapsedNow().inWholeNanoseconds)
        } else {
            if (guidance != null && guidance.pinning === session) {
                guidance.pinning = null
                guidance.seedSample = null
            }
            session.releaseRetainedState()
        }
        if (!rootRoundingInterrupted) {
            rootRoundingWarmStart = null
        }
        sink.lp.observePrimalPhase("PRIMAL_ROUNDING", outcome, started.elapsedNow().inWholeNanoseconds)
    }
}

// Null after the last stage.
private fun RootRoundingStage.next(): RootRoundingStage? = when (this) {
    RootRoundingStage.NEAREST -> RootRoundingStage.SEED
    RootRoundingStage.SEED -> RootRoundingStage.UP
    RootRoundingStage.UP -> RootRoundingStage.DOWN
    RootRoundingStage.DOWN -> null
}

// Pins most-confident variables first, each with pinIntTowardLp's two-sided fallback, so a non-null result is
// a discrete search leaf. Continuous feasibility remains the caller's completion duty.
internal fun LpEngine.pinToward(
    session: PropagationSession,
    relaxation: LpRelaxation,
    rounding: LpRoundingMode = LpRoundingMode.NEAREST,
    targetOf: (col: Int) -> Double?,
): Sample? = pinTowardLp(
    problem = problem,
    session = session,
    relaxation = relaxation,
    rounding = rounding,
    integralityTolerance = lpIntegralityTolerance(solveContext.feasibilityTolerance),
    targetOf = targetOf,
)

// Feasibility pump for when root rounding fails: alternate between an LP solution and its rounding,
// re-solving under an L1-distance objective toward the rounding. The distance is linear only for targets at
// a declared bound, so interior integer targets are omitted; this only steers, since a returned sample is a
// pinned leaf. A repeated rounding triggers a perturbation. Re-solves prefer `LpSolver.solvePrimal` and fall
// back to `LpSolver.solve`. `initial` supplies only the first discrete target, never admission authority.
//
// Fischetti, Glover and Lodi, "The feasibility pump", Math. Program. 104, 2005,
// https://doi.org/10.1007/s10107-004-0570-3
internal fun LpEngine.lpFeasibilityPump(
    objective: LinearObjective,
    cancellation: ExecutionControl,
    initial: Sample? = null,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    accept: (Sample) -> Sample? = { it },
): Sample? = RootFeasibilityPump(this, objective, initial, tuning).use { it.advance(cancellation, accept) }

// Resumable feasibility pump held across slices while root primal work pauses at a slice boundary.
internal class RootFeasibilityPump(
    private val engine: LpEngine,
    private val objective: LinearObjective,
    initial: Sample? = null,
    private val tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    private val rootStep: LpRootStep? = null,
) : AutoCloseable {
    private val problem = engine.problem
    private val seed = initial?.takeIf { it.numIntVars == problem.numIntVars && it.numBoolVars == problem.numBoolVars }
    private val components = if (rootStep?.pumpInitial() == null && engine.automaticRootPumpComponents) {
        PumpComponentOwner(engine, tuning)
    } else null
    private val seen = HashSet<String>()
    private val rng = Random(engine.params.randomSeed ?: 0L)
    private var preparedRoot: PumpPreparation? = null
    private var iterate: Pair<LpRelaxation, DoubleArray>? = null
    private var lastBasis: Basis? = null
    private var pendingTargets: Pair<LongArray, BooleanArray>? = null
    private var pendingDistance: LinearObjective? = null
    private var step = 0
    private var restarts = 0
    private var consecutiveInfeasible = 0
    private var retried = false
    var pending = true
        private set

    fun advance(cancellation: ExecutionControl, accept: (Sample) -> Sample?): Sample? {
        if (!pending || tuning.pumpRounds == 0) return null.also { pending = false }
        if (iterate == null) {
            iterate = rootStep?.pumpInitial() ?: run {
                val solved = solveStep(objective, cancellation, initial = true) ?: return null
                if (engine.sourcePreparation == LpSourcePreparation.ADMITTED) {
                    preparedRoot = engine.admitPumpPreparation(solved.first, cancellation, tuning)
                }
                solved
            }
        }
        while (step < tuning.pumpRounds) {
            if (cancellation()) return null
            pendingDistance?.let { distance ->
                iterate = solveStep(distance, cancellation, initial = false) ?: return null
                pendingDistance = null
                if (cancellation()) return null
            }
            val (relaxation, primal) = checkNotNull(iterate)
            val targets = pendingTargets ?: nextTargets(relaxation, primal) ?: return null.also { pending = false }
            pendingTargets = targets
            tryPinAndAccept(relaxation, targets, cancellation, accept)?.let { return it.also { pending = false } }
            if (!pending || pendingTargets != null) return null
            if (++step >= tuning.pumpRounds) return null.also { pending = false }
            pendingDistance = buildPumpDistanceObjective(problem, relaxation, targets.first, targets.second)
                ?: return null.also { pending = false }
        }
        return null.also { pending = false }
    }

    private fun solveStep(
        obj: LinearObjective, stop: ExecutionControl, initial: Boolean,
    ): Pair<LpRelaxation, DoubleArray>? {
        var sliceStopped = false
        val activeStep = rootStep?.takeIf { !initial && it.pumpInitial() != null }
        val solved = activeStep?.solvePumpObjective(obj, stop) { sliceStopped = true } ?: run {
            val result = engine.solveRelaxation(
                obj, stop, if (initial) null else preparedRoot, components, if (initial) null else lastBasis,
            ) { sliceStopped = true }
            if (!initial && preparedRoot?.valid == false) preparedRoot = null
            result?.also { lastBasis = it.second.basis }?.let { it.first to it.second.primal }
        }
        if (solved != null) return solved.also { retried = false }
        when {
            activeStep?.pumpPaused == true -> retried = false
            sliceStopped && !retried -> retried = true
            else -> pending = false
        }
        return null
    }

    private fun nextTargets(relaxation: LpRelaxation, primal: DoubleArray): Pair<LongArray, BooleanArray>? {
        val ints = LongArray(problem.numIntVars) { v ->
            val d = problem.rootDomainOf(v)
            val col = relaxation.intColOf[v]
            when {
                step == 0 && seed != null -> seed.intValue(v)
                col in primal.indices -> round(primal[col]).toLong()
                else -> d.min
            }.coerceIn(d.min, d.max)
        }
        val bools = BooleanArray(problem.numBoolVars) { b ->
            val col = relaxation.boolColOf[b]
            if (step == 0 && seed != null) seed.boolValue(b) else col in primal.indices && primal[col] >= 0.5
        }
        if (!seen.add(pumpTargetKey(ints, bools))) {
            if (++restarts > tuning.pumpMaxRestarts) return null
            val minFlip = tuning.pumpMinFlip.toLong()
            val flips = saturatedAdd(minFlip, rng.nextLong(minFlip + 1L)).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
            val tol = lpIntegralityTolerance(engine.solveContext.feasibilityTolerance)
            perturbPumpRounding(problem, relaxation, primal, ints, bools, flips, rng, tol)
            seen.add(pumpTargetKey(ints, bools))
        }
        return ints to bools
    }

    private fun tryPinAndAccept(
        relaxation: LpRelaxation, targets: Pair<LongArray, BooleanArray>, stop: ExecutionControl,
        accept: (Sample) -> Sample?,
    ): Sample? {
        val started = TimeSource.Monotonic.markNow()
        val session = PropagationSession(problem, stop)
        var outcome = "PINNING_DECLINED"
        var failedPinning = false
        var accepted: Sample? = null
        val infeasibleBefore = rootStep?.infeasibleCompletions ?: 0
        try {
            var proposed = false
            if (!session.isUnsatAtRoot) {
                val sample = engine.pinToward(session, relaxation) { col ->
                    pumpColTarget(relaxation, targets.first, targets.second, col)
                }
                if (!session.probeCancelled) {
                    if (sample != null && !session.fixpointCancelled && !stop()) {
                        outcome = "PROPOSED"
                        proposed = true
                        accepted = accept(sample)
                    }
                    failedPinning = sample == null && !session.fixpointCancelled
                }
            }
            if (accepted != null) return accepted
            if (session.probeCancelled || session.fixpointCancelled || stop()) {
                if (retried) pending = false else retried = true
            } else {
                retried = false
                pendingTargets = null
                if (proposed) {
                    consecutiveInfeasible = if ((rootStep?.infeasibleCompletions ?: 0) > infeasibleBefore) {
                        consecutiveInfeasible + 1
                    } else 0
                    if (consecutiveInfeasible >= tuning.pumpMaxConsecutiveInfeasible) pending = false
                }
                if (failedPinning && components?.continueAfterFailedPinning(session, stop) == false) pending = false
            }
            return null
        } finally {
            engine.primalPropagationWork += session.work
            if (session.fixpointCancelled || session.probeCancelled) outcome = "CANCELLED"
            engine.sink.lp.observePrimalPhase("PRIMAL_PUMP_ROUND", outcome, started.elapsedNow().inWholeNanoseconds)
            session.releaseRetainedState()
        }
    }

    override fun close() {
        pending = false
        rootStep?.restorePumpObjective()
        components?.close()
    }
}

private fun LpEngine.solveRelaxation(
    obj: LinearObjective, cancellation: ExecutionControl, previous: PumpPreparation? = null,
    components: PumpComponentOwner? = null, warm: Basis? = null, onSliceStop: () -> Unit = {},
): Pair<LpRelaxation, FloatLpResult>? {
    if (lpWorkAllowanceSpent()) return null
    if (cancellation()) return null.also { onSliceStop() }
    val retained = components?.rebind(obj, cancellation)
    if (components != null && retained != null) {
        components.solveRebound(retained, cancellation)?.let { return retained.relaxation to it }
    }
    if (lpWorkAllowanceSpent() || (components != null && rootPumpRemainingWork() == 0L)) return null
    if (cancellation()) return null.also { onSliceStop() }
    val stamp = components?.captureSource(cancellation)
    val prepared = previous?.let { preparePumpObjective(it, obj, cancellation) }
    val relaxation = if (lpWorkAllowanceSpent()) null else prepared ?: buildPumpRelaxation(obj, cancellation)
    if (relaxation == null || relaxation.model.n == 0 || lpWorkAllowanceSpent()) {
        if (cancellation() && !lpWorkAllowanceSpent()) onSliceStop()
        return null
    }
    val result = try {
        val component = if (components != null && stamp != null) {
            components.solveFirst(relaxation, stamp, cancellation)
        } else null
        when {
            component != null -> component
            lpWorkAllowanceSpent() || (components != null && rootPumpRemainingWork() == 0L) -> return null
            cancellation() -> return null.also { onSliceStop() }
            else -> {
                var sliceStopped = false
                val markStop = {
                    sliceStopped = true
                    onSliceStop()
                }
                solvePrimalRelaxation(
                    relaxation, obj, problem, cancellation, primal = true, warm = warm, onSliceStop = markStop,
                ) ?: if (sliceStopped) null else solvePrimalRelaxation(
                    relaxation, obj, problem, cancellation, primal = false, warm = warm, onSliceStop = markStop,
                )
            }
        }
    } catch (_: CheckedLongOverflowException) {
        return null
    } ?: return null
    return relaxation to result
}

private fun LpEngine.buildPumpRelaxation(
    objective: LinearObjective,
    cancellation: ExecutionControl,
): LpRelaxation? {
    val started = TimeSource.Monotonic.markNow()
    val before = totalSolveWork()
    val session = PropagationSession(problem, cancellation)
    var outcome = "INTERRUPTED"
    try {
        if (session.isUnsatAtRoot) {
            outcome = "ROOT_INFEASIBLE"
            return null
        }
        var built: LpRelaxation? = null
        primalRelaxer(objective).prepareBuild(SessionDomains(session), cancellation, onWork = {
            val work = it * LpNodeOverhead.BUILD
            noteNodeOverhead(work)
            cancellation.charge(work)
        }, onComplete = { built = it }).forEach { }
        outcome = "BUILT"
        return checkNotNull(built)
    } catch (_: LpAssemblyCancelled) {
        outcome = "CANCELLED"
        return null
    } catch (_: CheckedLongOverflowException) {
        outcome = "SCALAR_WIDTH"
        return null
    } finally {
        primalPropagationWork += session.work
        sink.lp.observePrimalPhase("PRIMAL_LP_ASSEMBLY", outcome,
            started.elapsedNow().inWholeNanoseconds, totalSolveWork() - before)
    }
}

private class PumpPreparation(
    val source: Problem,
    val relaxation: LpRelaxation,
    val domains: LongArray?,
) {
    var valid: Boolean = true
}

private fun LpEngine.admitPumpPreparation(
    base: LpRelaxation,
    cancellation: ExecutionControl,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
): PumpPreparation? {
    val model = base.model
    val started = TimeSource.Monotonic.markNow()
    var outcome = "LAYOUT"
    var work = 0L
    try {
        if (model.exactState != null || model.sense != Sense.MINIMIZE || base.circuitArcs.isNotEmpty() ||
            base.gatedRows.isNotEmpty() || model.n != base.colVarId.size || model.n != base.colIsBool.size
        ) return null
        val nnz = model.nonzeros()
        val construction = (model.n.toLong() + model.m + nnz) * LpNodeOverhead.BUILD
        val domains = if (problem.declaredIntDomains.stableEndpoints) 0 else problem.numIntVars
        val admission = model.n.toLong() + model.m + 3L * domains + 1L
        val objectiveWork = 3L * model.n + model.m + 3L * domains + 1L
        outcome = "COST"
        if (construction <= admission + objectiveWork) return null
        val storage = 128L + 64L * model.n + 32L * model.m + 3L * nnz +
            base.intColOf.size + base.boolColOf.size + base.hullFactorIds.size + 2L * domains +
            (base.preparationTemplates?.storageUnits ?: 0L)
        outcome = "STORAGE"
        if (storage > tuning.pumpAssemblyMaxStorageUnits) return null
        outcome = "ALLOWANCE"
        if (lpWorkAllowanceSpent(admission + objectiveWork) ||
            rootPrimalWorkBudget().let { it > 0L && it <= admission + objectiveWork }
        ) return null
        work = admission
        noteNodeOverhead(work)
        cancellation.charge(work)
        outcome = "CANCELLED"
        if (cancellation()) return null
        outcome = "ALLOWANCE"
        if (lpWorkAllowanceSpent()) return null
        outcome = "LAYOUT"
        for (column in 0 until model.n) {
            if ((base.colVarId[column] < 0 && base.colRealId[column] < 0) ||
                base.colReq[column] != null || base.colPresence[column] != null
            ) return null
            outcome = "CANCELLED"
            if (cancellation()) return null
            outcome = "LAYOUT"
        }
        for (row in 0 until model.m) {
            if (model.rowPremises[row] != null) return null
            outcome = "CANCELLED"
            if (cancellation()) return null
            outcome = "LAYOUT"
        }
        val captured = if (domains == 0) null else {
            val endpoints = LongArray(2 * domains)
            for (variable in 0 until domains) {
                val domain = problem.declaredIntDomains.statedOrNull(variable)
                outcome = "DOMAIN_LAYOUT"
                if (domain !is ContiguousDomain) return null
                endpoints[2 * variable] = domain.min
                endpoints[2 * variable + 1] = domain.max
                outcome = "CANCELLED"
                if (cancellation()) return null
            }
            endpoints
        }
        outcome = "CANCELLED"
        if (cancellation()) return null
        outcome = "ADMITTED"
        return PumpPreparation(problem, base, captured)
    } finally {
        sink.lp.observePrimalPhase("PRIMAL_LP_TEMPLATE", outcome, started.elapsedNow().inWholeNanoseconds, work)
    }
}

private fun LpEngine.preparePumpObjective(
    prepared: PumpPreparation,
    objective: LinearObjective,
    cancellation: ExecutionControl,
): LpRelaxation? {
    val base = prepared.relaxation
    val model = base.model
    val work = 3L * model.n + model.m + 3L * (prepared.domains?.size?.div(2) ?: 0) + 1L
    if (objective.constant != 0L || lpWorkAllowanceSpent(work) ||
        rootPrimalWorkBudget().let { it > 0L && it <= work } || cancellation()
    ) return null
    val started = TimeSource.Monotonic.markNow()
    var outcome = "ALLOWANCE"
    try {
        noteNodeOverhead(work)
        if (cancellation.stoppedAfter(work)) {
            outcome = "CANCELLED"
            return null
        }
        if (lpWorkAllowanceSpent()) return null
        if (!prepared.valid || prepared.source !== problem) {
            outcome = "SOURCE_CHANGED"
            prepared.valid = false
            return null
        }
        prepared.domains?.let { domains ->
            for (variable in 0 until domains.size / 2) {
                val domain = problem.declaredIntDomains.statedOrNull(variable)
                if (domain !is ContiguousDomain || domain.min != domains[2 * variable] ||
                    domain.max != domains[2 * variable + 1]
                ) {
                    outcome = "SOURCE_CHANGED"
                    prepared.valid = false
                    return null
                }
                if (cancellation()) {
                    outcome = "CANCELLED"
                    return null
                }
            }
        }
        val rebound = base.modelUnder(objective)
        if (cancellation()) {
            outcome = "CANCELLED"
            return null
        }
        if (lpWorkAllowanceSpent()) return null
        outcome = "REUSED"
        return base.withModel(rebound, sources = base.sourceMap, objectiveConstant = 0L,
            preparationTemplates = base.preparationTemplates)
    } catch (_: CheckedLongOverflowException) {
        outcome = "SCALAR_WIDTH"
        return null
    } finally {
        sink.lp.observePrimalPhase("PRIMAL_LP_ASSEMBLY", outcome, started.elapsedNow().inWholeNanoseconds, work)
    }
}

@Suppress("LongParameterList") // Carries the root relaxation identity and continuation policy for ordinary solves.
private fun LpEngine.solvePrimalRelaxation(
    relaxation: LpRelaxation,
    targetObjective: LinearObjective,
    sourceProblem: Problem?,
    cancellation: ExecutionControl,
    primal: Boolean,
    warm: Basis? = null,
    retainCursor: Boolean = false,
    baseline: Double = Double.NaN,
    onSliceStop: (() -> Unit)? = null,
    observeResult: ((FloatLpResult?, LpFloatTermination?) -> Unit)? = null,
): FloatLpResult? {
    requireOpen()
    val model = relaxation.model
    val offered = rootSliceWorkAllowance()
    val rootRemaining = rootPrimalRemainingWork()
    val rootAvailable = rootRemaining == null || rootRemaining > 0L
    if (cancellation() || !rootAvailable || (offered != null && offered <= 0L)) {
        if (rootAvailable) {
            onSliceStop?.invoke()
            if (retainCursor && offered != null && offered <= 0L && !cancellation()) {
                rootRoundingInterrupted = true
                if (rootRoundingWarmStart?.relaxation !== relaxation) {
                    rootRoundingWarmStart = RootRoundingWarmStart(targetObjective, relaxation, warm,
                        sourceProblem = sourceProblem)
                }
            }
        }
        return null
    }
    val sameRootScope = !primal && isEngineRootScope(targetObjective, sourceProblem)
    val quantum = rootPrimalQueryWorkBudget() ?: 0L
    val existing = pendingRootSolve?.takeIf { !primal && retainCursor && it.relaxation.model === model }
    if (existing != null || (!primal && warm == null && retainCursor)) {
        return solveOrdinaryResumablePrimal(
            relaxation, targetObjective, sourceProblem, cancellation, quantum, existing, sameRootScope, baseline,
            observeResult,
        )
    }
    val started = TimeSource.Monotonic.markNow()
    val unproductiveCap = if (sameRootScope && retainCursor &&
        !rootRoundingBoundImproved(baseline, model.hasIntegralObjective())
    ) {
        rootRoundingUnproductiveWorkLimit()
    } else 0L
    val simplex = newRootPrimalSolver(model, cancellation, maxWork = unproductiveCap, sliceBound = retainCursor)
    val observe = onSliceStop?.let { mark ->
        { iterate: FloatLpResult?, term: LpFloatTermination? ->
            observeResult?.invoke(iterate, term)
            if (iterate?.optimal != true && offered != null && rootAvailable && term == LpFloatTermination.CANCELLED) {
                mark()
            }
        }
    } ?: observeResult
    return finishRootSolve(relaxation, simplex, simplex, simplex::lastMetrics, started, primal, sameRootScope,
        cancellation, observe) {
        if (primal) simplex.solvePrimal(warm) else simplex.solve(warm)
    }
}

private fun LpEngine.newRootPrimalSolver(
    model: LpModel,
    cancellation: ExecutionControl,
    maxWork: Long = 0L,
    sliceBound: Boolean = true,
): TableauCutSolver {
    val budget = if (sliceBound) rootPrimalQueryWorkBudget() else rootPrimalRemainingWork()
    val baseLimit = budget?.coerceAtLeast(1L) ?: 0L
    val workLimit = when {
        maxWork <= 0L -> baseLimit
        baseLimit <= 0L -> maxWork
        else -> minOf(baseLimit, maxWork)
    }
    return newTableauCutSolver(model, cancellation, workLimit = workLimit,
        factory = solveContext.tunedEngineFactory, pricing = pricingOptions,
        feasibilityTolerance = solveContext.feasibilityTolerance,
        numericalDeductions = solveContext.numericalDeductions)
}

// Checks, charges and reports the result `solve` ends with, then closes `owner`.
@Suppress("LongParameterList") // Carries the root scope and telemetry identity of one solve.
private inline fun LpEngine.finishRootSolve(
    relaxation: LpRelaxation,
    solver: LpSolver,
    owner: AutoCloseable,
    metrics: () -> LpSolveMetrics,
    started: TimeMark,
    primal: Boolean,
    sameRootScope: Boolean,
    cancellation: ExecutionControl,
    noinline observeResult: ((FloatLpResult?, LpFloatTermination?) -> Unit)?,
    solve: () -> FloatLpResult?,
): FloatLpResult? {
    var outcome = "FAILED"
    try {
        val result = solve()
        if (sameRootScope && result != null) {
            checkOrdinaryRootBound(relaxation, result, null, cancellation, recordContinued = true)
        }
        outcome = if (result?.optimal == true) "OPTIMAL" else {
            val reason = solver.lastTermination?.name ?: "OTHER"
            if (result == null) "NO_POINT_$reason" else "NON_OPTIMAL_$reason"
        }
        observeResult?.invoke(result, solver.lastTermination)
        return result?.takeIf { it.optimal }
    } finally {
        try {
            observeRootWork(metrics())
        } finally {
            try {
                owner.close()
            } finally {
                val stage = if (primal) "PRIMAL_LP_PRIMAL" else "PRIMAL_LP_DUAL"
                sink.lp.observePrimalPhase(stage, outcome, started.elapsedNow().inWholeNanoseconds)
            }
        }
    }
}

@Suppress(
    "CyclomaticComplexMethod",
    "LongMethod",
    "LongParameterList",
    "ReturnCount",
    "TooGenericExceptionCaught",
) // Preserves primary failure while closing resumable root solver.
private fun LpEngine.solveOrdinaryResumablePrimal(
    relaxation: LpRelaxation,
    targetObjective: LinearObjective,
    sourceProblem: Problem?,
    cancellation: ExecutionControl,
    quantum: Long,
    existing: PendingRootSolve?,
    sameRootScope: Boolean,
    baseline: Double,
    observeResult: ((FloatLpResult?, LpFloatTermination?) -> Unit)?,
): FloatLpResult? {
    val model = relaxation.model
    val started = TimeSource.Monotonic.markNow()
    val pending = existing ?: run {
        closePendingRootSolve()
        val invocation = MutableExecutionControl(cancellation)
        val simplex = newRootPrimalSolver(model, invocation)
        val resumable = simplex as? ResumableLpSolver ?: return finishRootSolve(
            relaxation, simplex, simplex, simplex::lastMetrics, started, primal = false, sameRootScope, cancellation,
            observeResult,
        ) {
            simplex.solve(null)
        }
        openPendingRootSolve(relaxation, sourceProblem, resumable, invocation)
    }
    val solver = pending.solver
    val unproductiveCap = if (sameRootScope) rootRoundingUnproductiveWorkLimit() else 0L
    val integralObjective = model.hasIntegralObjective()
    var remainingSlice = quantum.coerceAtLeast(0L)
    while (true) {
        val checkingUnproductive = unproductiveCap > 0L && !rootRoundingBoundImproved(baseline, integralObjective)
        val capRemaining = if (checkingUnproductive) {
            (unproductiveCap - pending.reported.workOps).coerceAtLeast(0L)
        } else 0L
        if (checkingUnproductive && capRemaining <= 0L) {
            retireUnproductiveRootRounding(pending, started)
            return null
        }
        val stepQuantum = when {
            checkingUnproductive && remainingSlice > 0L -> minOf(remainingSlice, capRemaining)
            checkingUnproductive -> capRemaining
            else -> remainingSlice
        }
        val step = try {
            pending.advance(stepQuantum, cancellation)
        } catch (failure: Throwable) {
            val delta = solver.lastMetrics - pending.reported
            if (delta.workOps > 0L || delta.pivots > 0) observeRootWork(delta, finished = false)
            if (pendingRootSolve === pending) takePendingRootSolve()
            failure.suppressing { pending.close() }
            sink.lp.observePrimalPhase("PRIMAL_LP_DUAL", "FAILED", started.elapsedNow().inWholeNanoseconds)
            throw failure
        }
        val actual = solver.lastMetrics
        val delta = actual - pending.reported
        pending.reported = actual
        if (step is WorkStep.Paused) {
            try {
                if (sameRootScope) {
                    checkOrdinaryRootBound(relaxation, null, solver, cancellation, recordContinued = true)
                }
            } finally {
                observeRootWork(delta, finished = false)
            }
            if (checkingUnproductive && pending.reported.workOps >= unproductiveCap &&
                !rootRoundingBoundImproved(baseline, integralObjective)
            ) {
                retireUnproductiveRootRounding(pending, started)
                return null
            }
            if (remainingSlice > 0L) {
                remainingSlice = (remainingSlice - delta.workOps).coerceAtLeast(0L)
            }
            val pausedOnlyForProbe = checkingUnproductive && delta.workOps > 0L &&
                rootRoundingBoundImproved(baseline, integralObjective) &&
                !cancellation() && !lpWorkAllowanceSpent() &&
                (rootPrimalRemainingWork()?.let { it > 0L } != false) &&
                (quantum <= 0L || remainingSlice > 0L)
            if (pausedOnlyForProbe) continue
            retainPendingRootSolve(pending)
            if (rootRoundingWarmStart?.relaxation !== relaxation ||
                rootRoundingWarmStart?.objective !== targetObjective
            ) {
                rootRoundingWarmStart = RootRoundingWarmStart(
                    targetObjective, relaxation, sourceProblem = sourceProblem,
                )
            }
            rootRoundingInterrupted = true
            sink.lp.observePrimalPhase("PRIMAL_LP_DUAL", "PAUSED", started.elapsedNow().inWholeNanoseconds)
            return null
        }
        if (pendingRootSolve === pending) takePendingRootSolve()
        return finishRootSolve(relaxation, solver, pending, { delta }, started, primal = false, sameRootScope,
            cancellation, observeResult) { (step as WorkStep.Completed<FloatLpResult?>).value }
    }
}

private fun LpEngine.retireUnproductiveRootRounding(pending: PendingRootSolve, started: TimeMark) {
    if (pendingRootSolve === pending) takePendingRootSolve()
    pending.close()
    rootRoundingWarmStart = null
    rootRoundingInterrupted = false
    rootRoundingAbandoned = true
    sink.lp.observePrimalPhase("PRIMAL_LP_DUAL", "UNPRODUCTIVE", started.elapsedNow().inWholeNanoseconds)
}
