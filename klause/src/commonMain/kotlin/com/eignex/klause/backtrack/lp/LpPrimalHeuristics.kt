package com.eignex.klause.backtrack.lp

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.intdomain.ContiguousDomain
import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpNodeOverhead
import com.eignex.klause.lp.bounding.LpRootPointDisposition
import com.eignex.klause.lp.bounding.LpRootPointStage
import com.eignex.klause.lp.bounding.LpRounding
import com.eignex.klause.lp.bounding.MutableExecutionControl
import com.eignex.klause.lp.bounding.PendingRootSolve
import com.eignex.klause.lp.bounding.RootComponentRounding
import com.eignex.klause.lp.bounding.RootRoundingStage
import com.eignex.klause.lp.bounding.RootRoundingWarmStart
import com.eignex.klause.lp.bounding.checkOrdinaryRootBound
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.primal.LpRoundingMode
import com.eignex.klause.lp.primal.PumpPinOutcome
import com.eignex.klause.lp.primal.pinTowardLp
import com.eignex.klause.lp.primal.pinnedDiscreteLeaf
import com.eignex.klause.lp.primal.pumpColTarget
import com.eignex.klause.lp.primal.pumpTargetKey
import com.eignex.klause.lp.primal.runFeasibilityPump
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.lp.relaxation.SessionDomains
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.suppressing
import com.eignex.util.numbers.CheckedLongOverflowException
import kotlin.time.TimeMark
import kotlin.time.TimeSource
import com.eignex.klause.lp.primal.pinIntTowardLp as sharedPinIntTowardLp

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
    val pending = rootRoundingWarmStart?.takeIf { it.objective === objective }
    rootRoundingWarmStart = pending
    if (pending?.roundingComplete == true) {
        if (problem.numRealVars == 0 && !cancellation() && rootPrimalTargets?.coordinates !== pending.primal) {
            retainRootPrimalTargets(cancellation)
        }
        rootRoundingInterrupted = cancellation()
        if (!rootRoundingInterrupted) rootRoundingWarmStart = null
        sink.lp.observePrimalPhase("PRIMAL_ROUNDING",
            if (rootRoundingInterrupted) "COMPLETED_PENDING" else "COMPLETED_REUSED",
            started.elapsedNow().inWholeNanoseconds)
        return null
    }
    if (pending != null && pending.primal == null) {
        retainRootPartialPrimalGuidance(pending.relaxation, cancellation)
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
        val knownColumns = retained?.knownColumns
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
        val primal = retained?.primal?.also {
            val guidance = if (knownColumns == null) "REUSED" else "PARTIAL_REUSED"
            sink.lp.observePrimalPhase("PRIMAL_LP_GUIDANCE", guidance, started.elapsedNow().inWholeNanoseconds)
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
            } ?: return null
            if (ownsRootPrimalModel(relaxation.model)) {
                retainRootPrimalGuidance(relaxation, result, cancellation)
            } else retainRoundingPrimalGuidance(relaxation, result, objective, sourceProblem)
            rootRoundingWarmStart?.takeIf {
                it.objective === objective && it.relaxation === relaxation && it.knownColumns == null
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
        val directed = retainedRootEnabled
        val seen = HashSet<String>()
        fun completeStage(stage: RootRoundingStage) {
            if (guidance == null) return
            if (discrete) {
                if (!directed) {
                    guidance.roundingComplete = true
                    return
                }
                when (stage) {
                    RootRoundingStage.NEAREST, RootRoundingStage.SEED -> guidance.stage = RootRoundingStage.UP
                    RootRoundingStage.UP -> guidance.stage = RootRoundingStage.DOWN
                    RootRoundingStage.DOWN -> guidance.roundingComplete = true
                }
                return
            }
            when (stage) {
                RootRoundingStage.NEAREST -> guidance.stage = RootRoundingStage.SEED
                RootRoundingStage.SEED -> {
                    guidance.seedSample = null
                    guidance.stage = RootRoundingStage.UP
                }
                RootRoundingStage.UP -> guidance.stage = RootRoundingStage.DOWN
                RootRoundingStage.DOWN -> guidance.roundingComplete = true
            }
        }
        fun propose(stage: RootRoundingStage, rounding: LpRounding, seed: Sample? = null): Sample? {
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
                        primal.getOrNull(col)?.takeIf {
                            it.isFinite() && (knownColumns == null || knownColumns.getOrNull(col) == true)
                        }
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
            if (!seen.add(pumpKey(sample.ints, sample.bools))) {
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
        fun proposeComponents(components: RootComponentRounding): Sample? {
            keepPinning = false
            if (resumed == null) components.reset()
            val sample = session.withProbeInvocation(cancellation) {
                pinRootComponents(session, components, relaxation, primal, knownColumns, cancellation) {
                    primalPropagationWork += session.work - previousWork
                    previousWork = session.work
                }
            }
            if (session.fixpointCancelled || session.probeCancelled || cancellation()) {
                rootRoundingInterrupted = true
                keepPinning = !session.fixpointCancelled
                outcome = "CANCELLED"
                return null
            }
            if (sample == null) {
                guidance?.roundingComplete = true
                return null
            }
            outcome = "PROPOSED"
            val accepted = accept(sample)
            if (accepted == null && cancellation()) {
                rootRoundingInterrupted = true
                keepPinning = true
                outcome = "CANCELLED"
            } else guidance?.roundingComplete = true
            return accepted
        }
        fun roundings(): Sample? {
            if (discrete && directed) guidance?.componentRounding?.let { return proposeComponents(it) }
            var stage = when {
                guidance == null -> RootRoundingStage.NEAREST
                !discrete || directed -> guidance.stage
                else -> RootRoundingStage.NEAREST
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
                    RootRoundingStage.NEAREST, RootRoundingStage.SEED -> LpRounding.NEAREST
                    RootRoundingStage.UP -> LpRounding.UP
                    RootRoundingStage.DOWN -> LpRounding.DOWN
                }
                propose(stage, rounding, activeSeed)?.let { return it }
                primalPropagationWork += session.work - previousWork
                previousWork = session.work
                if (rootRoundingInterrupted) return null
                if (stage == RootRoundingStage.DOWN || (discrete && !directed)) return null
                session.popToLevel(0)
                if (discrete && stage == RootRoundingStage.NEAREST && guidance != null && seed == null &&
                    outcome != "PROPOSED"
                ) {
                    prepareComponentRounding(session, guidance, cancellation)?.let { return proposeComponents(it) }
                }
                stage = when (stage) {
                    RootRoundingStage.NEAREST -> if (discrete) RootRoundingStage.UP else RootRoundingStage.SEED
                    RootRoundingStage.SEED -> RootRoundingStage.UP
                    RootRoundingStage.UP -> RootRoundingStage.DOWN
                    RootRoundingStage.DOWN -> return null
                }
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
            if (rootPrimalTargets?.coordinates !== guidance?.primal) retainRootPrimalTargets(cancellation)
            rootRoundingWarmStart = null
        }
        sink.lp.observePrimalPhase("PRIMAL_ROUNDING", outcome, started.elapsedNow().inWholeNanoseconds)
    }
}

// Pins most-confident variables first, each with pinIntTowardLp's two-sided fallback, so a non-null result is
// a discrete search leaf. Continuous feasibility remains the caller's completion duty.
internal fun LpEngine.pinToward(
    session: PropagationSession,
    relaxation: LpRelaxation,
    rounding: LpRounding = LpRounding.NEAREST,
    targetOf: (col: Int) -> Double?,
): Sample? = pinTowardLp(
    problem = problem,
    session = session,
    relaxation = relaxation,
    rounding = rounding.toPrimalMode(),
    integralityTolerance = lpIntegralityTolerance(solveContext.feasibilityTolerance),
    targetOf = targetOf,
)

internal fun pinnedLeaf(session: PropagationSession): Sample? = pinnedDiscreteLeaf(session)

// A conflicting pin reverts before trying the other side of the LP value; interruption restores the last
// complete fixpoint and withholds the proposal.
internal fun pinIntTowardLp(
    session: PropagationSession,
    v: Int,
    lp: Double?,
    lo: Long,
    hi: Long,
    rounding: LpRounding,
): Boolean = sharedPinIntTowardLp(session, v, lp, lo, hi, rounding.toPrimalMode())

private fun LpRounding.toPrimalMode(): LpRoundingMode = when (this) {
    LpRounding.NEAREST -> LpRoundingMode.NEAREST
    LpRounding.UP -> LpRoundingMode.UP
    LpRounding.DOWN -> LpRoundingMode.DOWN
}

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
): Sample? {
    val components = if (automaticRootPumpComponents) PumpComponentOwner(this, tuning) else null
    return components.use { feasibilityPump(objective, cancellation, initial, accept, it, tuning) }
}

private fun LpEngine.feasibilityPump(
    objective: LinearObjective,
    cancellation: ExecutionControl,
    initial: Sample?,
    accept: (Sample) -> Sample?,
    components: PumpComponentOwner?,
    tuning: BacktrackTuning,
): Sample? {
    val initialSolved = solveRelaxation(objective, cancellation, components = components) ?: return null
    var preparedRoot = if (sourcePreparation == LpSourcePreparation.ADMITTED) {
        admitPumpPreparation(initialSolved.first, cancellation, tuning)
    } else null
    return runFeasibilityPump(
        problem = problem,
        initialRelaxation = initialSolved.first,
        initialPrimal = initialSolved.second,
        initialSeed = initial,
        rounds = tuning.pumpRounds,
        maxRestarts = tuning.pumpMaxRestarts,
        minFlip = tuning.pumpMinFlip,
        randomSeed = params.randomSeed ?: 0L,
        integralityTolerance = lpIntegralityTolerance(solveContext.feasibilityTolerance),
        stop = cancellation,
        solveDistanceLp = { distance, stop ->
            val next = solveRelaxation(distance, stop, preparedRoot, components)
            if (preparedRoot?.valid == false) preparedRoot = null
            next
        },
        tryPinAndAccept = { relaxation, intTarget, boolTarget, stop ->
            val started = TimeSource.Monotonic.markNow()
            val session = PropagationSession(problem, stop)
            var outcome = "PINNING_DECLINED"
            var failedPinning = false
            var acceptedSample: Sample? = null
            var cancelled = false
            try {
                try {
                    if (!session.isUnsatAtRoot) {
                        val sample = pinToward(session, relaxation) { col ->
                            pumpColTarget(relaxation, intTarget, boolTarget, col)
                        }
                        if (session.probeCancelled) {
                            cancelled = true
                        } else {
                            if (sample != null && !session.fixpointCancelled && !stop()) {
                                outcome = "PROPOSED"
                                acceptedSample = accept(sample)
                            }
                            failedPinning = sample == null && !session.fixpointCancelled
                        }
                    }
                } finally {
                    primalPropagationWork += session.work
                    if (session.fixpointCancelled || session.probeCancelled) outcome = "CANCELLED"
                    sink.lp.observePrimalPhase("PRIMAL_PUMP_ROUND", outcome, started.elapsedNow().inWholeNanoseconds)
                }
                when {
                    cancelled -> PumpPinOutcome.Stop
                    acceptedSample != null -> PumpPinOutcome.Accepted(acceptedSample)
                    failedPinning && components?.continueAfterFailedPinning(session, stop) == false ->
                        PumpPinOutcome.Stop
                    else -> PumpPinOutcome.Continue
                }
            } finally {
                session.releaseRetainedState()
            }
        },
    )
}

private fun pumpKey(intTarget: LongArray, boolTarget: BooleanArray): String = pumpTargetKey(intTarget, boolTarget)

private fun LpEngine.solveRelaxation(
    obj: LinearObjective,
    cancellation: ExecutionControl,
    previous: PumpPreparation? = null,
    components: PumpComponentOwner? = null,
): Pair<LpRelaxation, DoubleArray>? {
    if (cancellation() || lpWorkAllowanceSpent()) return null
    val retained = components?.rebind(obj, cancellation)
    if (components != null && retained != null) {
        val result = components.solveRebound(retained, cancellation)
        if (result != null) return retained.relaxation to result.primal
    }
    if (cancellation() || lpWorkAllowanceSpent() || (components != null && rootPumpRemainingWork() == 0L)) return null
    val stamp = components?.captureSource(cancellation)
    val prepared = previous?.let { preparePumpObjective(it, obj, cancellation) }
    if (cancellation() || lpWorkAllowanceSpent()) return null
    val relaxation = prepared ?: buildPumpRelaxation(obj, cancellation) ?: return null
    if (relaxation.model.n == 0 || cancellation() || lpWorkAllowanceSpent()) return null
    val result = try {
        val component = if (components != null && stamp != null) {
            components.solveFirst(relaxation, stamp, cancellation)
        } else null
        if (component != null) {
            component
        } else if (
            cancellation() || lpWorkAllowanceSpent() ||
            (components != null && rootPumpRemainingWork() == 0L)
        ) {
            return null
        } else {
            solvePrimalRelaxation(relaxation, obj, problem, cancellation, primal = true)
                ?: solvePrimalRelaxation(relaxation, obj, problem, cancellation, primal = false)
        }
    } catch (_: CheckedLongOverflowException) {
        return null
    } ?: return null
    return relaxation to result.primal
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
        if (problem.numRealVars != 0 || model.doubleView != null || model.exactState != null ||
            model.sense != Sense.MINIMIZE || base.circuitArcs.isNotEmpty() || base.gatedRows.isNotEmpty() ||
            model.n != base.colVarId.size || model.n != base.colIsBool.size
        ) return null
        val construction = (model.n.toLong() + model.m + model.csc.rowIdx.size) * LpNodeOverhead.BUILD
        val domains = if (problem.declaredIntDomains.stableEndpoints) 0 else problem.numIntVars
        val admission = model.n.toLong() + model.m + 3L * domains + 1L
        val objectiveWork = 3L * model.n + model.m + 3L * domains + 1L
        outcome = "COST"
        if (construction <= admission + objectiveWork) return null
        val storage = 128L + 64L * model.n + 32L * model.m + 3L * model.csc.rowIdx.size +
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
            if (base.colVarId[column] < 0 || base.colRealId[column] >= 0 ||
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
        cancellation.charge(work)
        if (cancellation()) {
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
        val columns = IntArray(model.n) { it }
        val coefficients = LongArray(model.n) { column ->
            val variable = base.colVarId[column]
            when {
                base.colIsBool[column] && base.boolColOf[variable] == column ->
                    objective.boolWeightValues.getOrElse(variable) { 0L }
                !base.colIsBool[column] && base.intColOf[variable] == column ->
                    objective.intCoefficientValues.getOrElse(variable) { 0L }
                else -> 0L
            }
        }
        val rebound = model.withRowObjective(columns, coefficients)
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
    observeResult: ((FloatLpResult?, LpFloatTermination?) -> Unit)? = null,
): FloatLpResult? {
    requireOpen()
    val model = relaxation.model
    if (cancellation()) {
        if (rootPointObservationEnabled) {
            observeRootPoint(LpRootPointStage.QUERY_CALL, LpRootPointDisposition.CANCELLED, model)
        }
        return null
    }
    if (ownsRootPrimalModel(model)) return solveRetainedPrimalRelaxation(model, cancellation, observeResult)
    val sameRootScope = !primal && isEngineRootScope(targetObjective, sourceProblem)
    val offered = rootSliceWorkAllowance()
    val rootRemaining = rootPrimalRemainingWork()
    if ((rootRemaining != null && rootRemaining <= 0L) || (offered != null && offered <= 0L)) {
        if (offered != null && offered <= 0L && (rootRemaining == null || rootRemaining > 0L) && retainCursor) {
            rootRoundingInterrupted = true
            if (rootRoundingWarmStart?.relaxation !== relaxation) {
                rootRoundingWarmStart = RootRoundingWarmStart(targetObjective, relaxation, warm,
                    sourceProblem = sourceProblem)
            }
        }
        if (rootPointObservationEnabled) {
            observeRootPoint(LpRootPointStage.QUERY_CALL, LpRootPointDisposition.ROOT_WORK, model)
        }
        return null
    }
    val quantum = rootPrimalQueryWorkBudget() ?: 0L
    val existing = pendingRootSolve?.takeIf { !primal && retainCursor && it.relaxation.model === model }
    if (existing != null || (!primal && warm == null && retainCursor)) {
        return solveOrdinaryResumablePrimal(
            relaxation, targetObjective, sourceProblem, cancellation, quantum, existing, sameRootScope, observeResult,
        )
    }
    val workLimit = rootPrimalQueryWorkBudget()?.coerceAtLeast(1L) ?: 0L
    val started = TimeSource.Monotonic.markNow()
    val simplex = newTableauCutSolver(model, cancellation,
        workLimit = workLimit, factory = solveContext.tunedEngineFactory, pricing = pricingOptions,
        feasibilityTolerance = solveContext.feasibilityTolerance,
        numericalDeductions = solveContext.numericalDeductions)
    return solveAndCloseRoot(relaxation, simplex, started, primal, sameRootScope, cancellation, observeResult) {
        if (primal) simplex.solvePrimal(warm) else simplex.solve(warm)
    }
}

@Suppress("LongParameterList") // Carries the root scope and telemetry identity of one solve.
private inline fun LpEngine.solveAndCloseRoot(
    relaxation: LpRelaxation,
    simplex: TableauCutSolver,
    started: TimeMark,
    primal: Boolean,
    sameRootScope: Boolean,
    cancellation: ExecutionControl,
    noinline observeResult: ((FloatLpResult?, LpFloatTermination?) -> Unit)?,
    solve: () -> FloatLpResult?,
): FloatLpResult? {
    var outcome = "FAILED"
    try {
        beginRootPointQuery(relaxation.model)
        val result = solve()
        endRootPointQuery(relaxation.model, result)
        if (sameRootScope && result != null) {
            checkOrdinaryRootBound(relaxation, result, null, cancellation, recordContinued = true)
        }
        outcome = if (result?.optimal == true) "OPTIMAL" else {
            val reason = simplex.lastTermination?.name ?: "OTHER"
            if (result == null) "NO_POINT_$reason" else "NON_OPTIMAL_$reason"
        }
        observeResult?.invoke(result, simplex.lastTermination)
        return result?.takeIf { it.optimal }
    } finally {
        try {
            observeRootSolve(simplex)
        } finally {
            try {
                simplex.close()
            } finally {
                val stage = if (primal) "PRIMAL_LP_PRIMAL" else "PRIMAL_LP_DUAL"
                sink.lp.observePrimalPhase(stage, outcome, started.elapsedNow().inWholeNanoseconds)
            }
        }
    }
}

@Suppress(
    "LongParameterList",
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
    observeResult: ((FloatLpResult?, LpFloatTermination?) -> Unit)?,
): FloatLpResult? {
    val model = relaxation.model
    val started = TimeSource.Monotonic.markNow()
    var outcome = "FAILED"
    val pending = existing ?: run {
        closePendingRootSolve()
        val invocation = MutableExecutionControl(cancellation)
        val fallbackLimit = rootPrimalQueryWorkBudget()?.coerceAtLeast(1L) ?: 0L
        val simplex = newTableauCutSolver(model, invocation,
            workLimit = fallbackLimit, factory = solveContext.tunedEngineFactory, pricing = pricingOptions,
            feasibilityTolerance = solveContext.feasibilityTolerance,
            numericalDeductions = solveContext.numericalDeductions)
        val resumable = simplex as? ResumableLpSolver ?: return solveAndCloseRoot(
            relaxation, simplex, started, primal = false, sameRootScope, cancellation, observeResult,
        ) { simplex.solve(null) }
        openPendingRootSolve(relaxation, sourceProblem, resumable, invocation)
    }
    val solver = pending.solver
    val step = try {
        beginRootPointQuery(model)
        pending.advance(quantum.coerceAtLeast(0L), cancellation)
    } catch (failure: Throwable) {
        val delta = solver.lastMetrics - pending.reported
        if (delta.workOps > 0L || delta.pivots > 0) observeRootWork(delta, finished = false)
        if (pendingRootSolve === pending) takePendingRootSolve()
        failure.suppressing { pending.close() }
        sink.lp.observePrimalPhase("PRIMAL_LP_DUAL", outcome, started.elapsedNow().inWholeNanoseconds)
        throw failure
    }
    val actual = solver.lastMetrics
    val delta = actual - pending.reported
    pending.reported = actual
    if (step is LpSolveStep.Paused) {
        try {
            endRootPointQuery(model, null)
            if (sameRootScope) {
                checkOrdinaryRootBound(relaxation, null, solver, cancellation, recordContinued = true)
            }
        } finally {
            observeRootWork(delta, finished = false)
        }
        retainPendingRootSolve(pending)
        if (rootRoundingWarmStart?.relaxation !== relaxation || rootRoundingWarmStart?.objective !== targetObjective) {
            rootRoundingWarmStart = RootRoundingWarmStart(targetObjective, relaxation, sourceProblem = sourceProblem)
        }
        rootRoundingInterrupted = true
        outcome = "PAUSED"
        sink.lp.observePrimalPhase("PRIMAL_LP_DUAL", outcome, started.elapsedNow().inWholeNanoseconds)
        return null
    }
    if (pendingRootSolve === pending) takePendingRootSolve()
    val result = (step as LpSolveStep.Completed<FloatLpResult?>).value
    val termination = solver.lastTermination
    try {
        endRootPointQuery(model, result)
        if (sameRootScope && result != null) {
            checkOrdinaryRootBound(relaxation, result, null, cancellation, recordContinued = true)
        }
        outcome = if (result?.optimal == true) "OPTIMAL" else {
            val reason = termination?.name ?: "OTHER"
            if (result == null) "NO_POINT_$reason" else "NON_OPTIMAL_$reason"
        }
        observeResult?.invoke(result, termination)
        return result?.takeIf { it.optimal }
    } finally {
        try {
            observeRootWork(delta, finished = true)
        } finally {
            try {
                pending.close()
            } finally {
                sink.lp.observePrimalPhase("PRIMAL_LP_DUAL", outcome, started.elapsedNow().inWholeNanoseconds)
            }
        }
    }
}

private fun LpEngine.solveRetainedPrimalRelaxation(
    model: LpModel,
    cancellation: ExecutionControl,
    observeResult: ((FloatLpResult?, LpFloatTermination?) -> Unit)?,
): FloatLpResult? {
    val started = TimeSource.Monotonic.markNow()
    var outcome = "RETAINED_DECLINED"
    val remaining = minOf(rootPrimalWorkBudget(), retainedRootRemainingWork())
    if (remaining <= 0L) {
        if (rootPointObservationEnabled) {
            observeRootPoint(LpRootPointStage.QUERY_CALL, LpRootPointDisposition.ROOT_WORK, model)
        }
        return null
    }
    val token = cancellation or ExecutionControl { retainedRootRemainingWork() <= 0L }
    try {
        beginRootPointQuery(model)
        val attempt = propagator.solveFloat(token = token, queryAllowance = {
            minOf(rootPrimalWorkBudget(), retainedRootRemainingWork()).coerceAtLeast(1L)
        })
        if (rootPointObservationEnabled) {
            endRootPointQuery(model, attempt?.second, propagator.floatTermination)
        }
        val result = attempt?.second
        val termination = propagator.floatTermination
        outcome = if (result?.optimal == true) "RETAINED_OPTIMAL" else {
            "RETAINED_${termination?.name ?: "OTHER"}"
        }
        observeResult?.invoke(result, termination)
        if (result?.optimal != true && (termination == LpFloatTermination.WORK ||
                termination == LpFloatTermination.PIVOTS || termination == LpFloatTermination.CANCELLED)
        ) {
            rootRoundingInterrupted = true
        }
        return result?.takeIf { it.optimal }
    } finally {
        try {
            observeRootWork(propagator.lastMetrics.copy(preparationOps = 0L))
        } finally {
            sink.lp.observePrimalPhase("PRIMAL_LP_DUAL", outcome, started.elapsedNow().inWholeNanoseconds)
        }
    }
}
