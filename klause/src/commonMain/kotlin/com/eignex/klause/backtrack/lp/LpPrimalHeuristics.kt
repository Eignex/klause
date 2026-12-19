package com.eignex.klause.backtrack.lp

import com.eignex.klause.backtrack.snapshotAssignment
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
import com.eignex.klause.lp.bounding.checkContinuedRootBound
import com.eignex.klause.lp.bounding.checkOrdinaryRootBound
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpSolveMetrics
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.RevisedSimplex
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpPreparationTemplates
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.lp.relaxation.SessionDomains
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.lp.rootDomainOf
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.CheckedLongOverflowException
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.round
import kotlin.random.Random
import kotlin.time.TimeSource

internal fun LpEngine.lpRoundingProbe(
    objective: LinearObjective,
    cancellation: ExecutionControl,
    initial: Sample? = null,
    handoffRootPoint: () -> Boolean = { false },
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
                        if (automaticSparseTrial && iterate.optimal && ownsRootPrimalModel(relaxation.model)) {
                            retainRootPrimalGuidance(relaxation, iterate, cancellation)
                        }
                    }
                }
            } catch (_: CheckedLongOverflowException) {
                return null
            } ?: return null
            if (ownsRootPrimalModel(relaxation.model)) {
                if (!automaticSparseTrial) retainRootPrimalGuidance(relaxation, result, cancellation)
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
        if (discrete && automaticSparseTrial && retained?.primal == null && resumed == null && guidance != null &&
            guidance.knownColumns == null && !guidance.auxiliaryPoint &&
            guidance.sourceProblem === problem && ownsRootPrimalModel(relaxation.model) &&
            !cancellation()
        ) {
            if (handoffRootPoint()) {
                outcome = "SEARCH_HANDOFF"
                return null
            }
            val prepared = guidance.pinning?.takeIf { rootRoundingWarmStart === guidance }
            if (prepared != null && prepared !== session) {
                val unused = session
                val unusedPreviousWork = previousWork
                session = prepared
                previousWork = prepared.work
                resumed = prepared
                keepPinning = true
                try {
                    unused.releaseRetainedState()
                } finally {
                    primalPropagationWork += unused.work - unusedPreviousWork
                }
            }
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
): Sample? {
    if (session.fixpointCancelled || session.probeCancelled) return null
    val intOrder = (0 until problem.numIntVars).sortedBy { v ->
        targetOf(relaxation.intColOf[v])?.let { abs(it - round(it)) } ?: Double.MAX_VALUE
    }
    for (v in intOrder) {
        val d = session.intDomain(v)
        if (d.min == d.max) continue
        if (!pinIntTowardLp(session, v, targetOf(relaxation.intColOf[v]), d.min, d.max, rounding)) return null
        if (session.fixpointCancelled) return null
    }
    val boolOrder = (0 until problem.numBoolVars).sortedByDescending { b ->
        targetOf(relaxation.boolColOf[b])?.let { abs(it - 0.5) } ?: -1.0
    }
    for (b in boolOrder) {
        if (session.boolValue(b) != null) continue
        val target = targetOf(relaxation.boolColOf[b]) ?: 0.0
        val first = when (rounding) {
            LpRounding.NEAREST -> target >= 0.5
            LpRounding.UP -> target > 0.0
            LpRounding.DOWN -> target >= 1.0
        }
        val result = session.probeBool(b, first) ?: return null
        if (result !is PropagationResult.Unsat) continue
        val fallback = session.probeBool(b, !first) ?: return null
        if (fallback is PropagationResult.Unsat) return null
    }
    return pinnedLeaf(session)
}

internal fun pinnedLeaf(session: PropagationSession): Sample? =
    if (session.checkSelectedProjection() == ComponentCheck.Feasible) snapshotAssignment(session) else null

// A conflicting pin reverts before trying the other side of the LP value; interruption restores the last
// complete fixpoint and withholds the proposal.
internal fun pinIntTowardLp(
    session: PropagationSession,
    v: Int,
    lp: Double?,
    lo: Long,
    hi: Long,
    rounding: LpRounding,
): Boolean {
    if (lp == null) {
        val result = session.probeInt(v, lo) ?: return false
        if (result !is PropagationResult.Unsat) return true
        if (lo != 0L || hi != 1L) return false
        return session.probeInt(v, hi)?.let { it !is PropagationResult.Unsat } ?: false
    }
    val target = when (rounding) {
        LpRounding.NEAREST -> round(lp)
        LpRounding.UP -> ceil(lp)
        LpRounding.DOWN -> floor(lp)
    }
    val first = target.toLong().coerceIn(lo, hi)
    val result = session.probeInt(v, first) ?: return false
    if (result !is PropagationResult.Unsat) return true
    val second = when {
        lp >= first && first < hi -> first + 1L
        lp < first && first > lo -> first - 1L
        else -> first
    }
    if (second == first) return false
    return session.probeInt(v, second)?.let { it !is PropagationResult.Unsat } ?: false
}

/**
 * Feasibility pump for when root rounding fails: alternate between an LP solution and its rounding,
 * re-solving under an L1-distance objective toward the rounding. The distance is linear only for targets at
 * a declared bound, so interior integer targets are omitted; this only steers, since a returned sample is a
 * pinned leaf. A repeated rounding triggers a perturbation. Re-solves prefer [LpSolver.solvePrimal] and fall
 * back to [LpSolver.solve]. [initial] supplies only the first discrete target, never admission authority.
 *
 * Fischetti, Glover and Lodi, "The feasibility pump", Math. Program. 104, 2005,
 * https://doi.org/10.1007/s10107-004-0570-3
 */
internal fun LpEngine.lpFeasibilityPump(
    objective: LinearObjective,
    cancellation: ExecutionControl,
    initial: Sample? = null,
    accept: (Sample) -> Sample? = { it },
): Sample? {
    val components = if (automaticRootPumpComponents) PumpComponentOwner(this) else null
    return components.use { feasibilityPump(objective, cancellation, initial, accept, it) }
}

private fun LpEngine.feasibilityPump(
    objective: LinearObjective,
    cancellation: ExecutionControl,
    initial: Sample?,
    accept: (Sample) -> Sample?,
    components: PumpComponentOwner?,
): Sample? {
    val seed = initial?.takeIf { it.numIntVars == problem.numIntVars && it.numBoolVars == problem.numBoolVars }
    var solved = solveRelaxation(objective, cancellation, components = components) ?: return null
    val seen = HashSet<String>()
    val rng = Random(params.randomSeed ?: 0L)
    var restarts = 0
    var preparedRoot = if (sourcePreparation == LpSourcePreparation.ADMITTED) {
        admitPumpPreparation(solved.first, cancellation)
    } else null
    repeat(PUMP_ROUNDS) { step ->
        if (cancellation()) return null
        val (relaxation, primal) = solved
        val intTarget = LongArray(problem.numIntVars) { v ->
            val col = relaxation.intColOf[v]
            val d = problem.rootDomainOf(v)
            if (step == 0 && seed != null) seed.intValue(v).coerceIn(d.min, d.max) else {
                if (col in 0 until primal.size) round(primal[col]).toLong().coerceIn(d.min, d.max) else d.min
            }
        }
        val boolTarget = BooleanArray(problem.numBoolVars) { b ->
            val col = relaxation.boolColOf[b]
            if (step == 0 && seed != null) seed.boolValue(b) else col in 0 until primal.size && primal[col] >= 0.5
        }
        if (!seen.add(pumpKey(intTarget, boolTarget))) {
            if (++restarts > PUMP_MAX_RESTARTS) return null
            val flips = PUMP_MIN_FLIP + rng.nextInt(PUMP_MIN_FLIP + 1)
            perturbRounding(relaxation, primal, intTarget, boolTarget, flips, rng)
            seen.add(pumpKey(intTarget, boolTarget))
        }
        val started = TimeSource.Monotonic.markNow()
        val session = PropagationSession(problem, cancellation)
        var outcome = "PINNING_DECLINED"
        var failedPinning = false
        try {
            if (!session.isUnsatAtRoot) {
                val sample = pinToward(session, relaxation) { col ->
                    targetOfCol(relaxation, intTarget, boolTarget, col)
                }
                if (session.probeCancelled) return null
                if (sample != null && !session.fixpointCancelled && !cancellation()) {
                    outcome = "PROPOSED"
                    accept(sample)?.let { return it }
                }
                failedPinning = sample == null && !session.fixpointCancelled
            }
        } finally {
            primalPropagationWork += session.work
            if (session.fixpointCancelled || session.probeCancelled) outcome = "CANCELLED"
            sink.lp.observePrimalPhase("PRIMAL_PUMP_ROUND", outcome, started.elapsedNow().inWholeNanoseconds)
        }
        if (failedPinning && components?.continueAfterFailedPinning(session, cancellation) == false) return null
        val distance = distanceObjective(relaxation, intTarget, boolTarget) ?: return null
        solved = solveRelaxation(distance, cancellation, preparedRoot, components) ?: return null
        if (preparedRoot?.valid == false) preparedRoot = null
    }
    return null
}

private fun pumpKey(intTarget: LongArray, boolTarget: BooleanArray): String =
    intTarget.joinToString(",") + "|" + boolTarget.joinToString(",")

// Flips the most-fractional coordinates in place (a Boolean its bit, an integer the other rounding, clamped)
// so a cycled pump escapes; with none fractional, random live coordinates flip. Pure steering.
private fun LpEngine.perturbRounding(
    relaxation: LpRelaxation,
    primal: DoubleArray,
    intTarget: LongArray,
    boolTarget: BooleanArray,
    count: Int,
    rng: Random,
) {
    // Live structural columns by fractionality |primal − target|, descending.
    val cols = IntArrayList()
    val live = IntArrayList()
    val fracs = ArrayList<Double>()
    for (col in relaxation.colVarId.indices) {
        if (col >= primal.size || relaxation.colVarId[col] < 0 || relaxation.model.fixed(col)) continue
        val variable = relaxation.colVarId[col]
        if (!relaxation.colIsBool[col] && problem.rootDomainOf(variable).valueCount <= 1L) continue
        live.add(col)
        val t = targetOfCol(relaxation, intTarget, boolTarget, col) ?: continue
        val f = abs(primal[col] - t)
        if (f > PUMP_FRAC_TOL) {
            cols.add(col)
            fracs.add(f)
        }
    }
    // An integral distance optimum can repeat a feasible point the consumer declined.
    val order = if (cols.size == 0) {
        (0 until live.size).shuffled(rng).map { live[it] }
    } else (0 until cols.size).sortedByDescending { fracs[it] }.map { cols[it] }
    for (rank in 0 until minOf(count, order.size)) {
        val col = order[rank]
        val v = relaxation.colVarId[col]
        if (relaxation.colIsBool[col]) {
            boolTarget[v] = !boolTarget[v]
        } else {
            val d = problem.rootDomainOf(v)
            val cur = intTarget[v]
            intTarget[v] = when {
                primal[col] >= cur && cur < d.max -> cur + 1L
                cur > d.min -> cur - 1L
                cur < d.max -> cur + 1L
                else -> cur
            }
        }
    }
}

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
        if (storage > LpPreparationTemplates.MAX_UNITS) return null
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
        workLimit = workLimit, factory = solveContext.engineFactory, pricing = pricingOptions)
    var outcome = "FAILED"
    try {
        beginRootPointQuery(model)
        val result = if (primal) simplex.solvePrimal(warm) else simplex.solve(warm)
        endRootPointQuery(model, result)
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
            workLimit = fallbackLimit, factory = solveContext.engineFactory, pricing = pricingOptions)
        val resumable = simplex as? ResumableLpSolver ?: run {
            try {
                beginRootPointQuery(model)
                val result = simplex.solve(null)
                endRootPointQuery(model, result)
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
                        sink.lp.observePrimalPhase("PRIMAL_LP_DUAL", outcome, started.elapsedNow().inWholeNanoseconds)
                    }
                }
            }
        }
        val totalAllowance = rootPrimalWorkBudget()
        (resumable as? RevisedSimplex)?.enableProgressTrace()
        val cursor = try {
            resumable.openSolve(LpFloatAllowance(totalAllowance, 0))
        } catch (failure: Throwable) {
            try {
                resumable.close()
            } catch (closeFailure: Throwable) {
                failure.addSuppressed(closeFailure)
            }
            throw failure
        }
        PendingRootSolve(
            relaxation, sourceProblem, resumable, cursor, LpSolveMetrics(), invocation, nextPendingRootContinuation(),
        )
    }
    val solver = pending.solver
    val step = try {
        beginRootPointQuery(model)
        pending.advance(quantum.coerceAtLeast(0L), cancellation)
    } catch (failure: Throwable) {
        val delta = solver.lastMetrics - pending.reported
        if (delta.workOps > 0L || delta.pivots > 0) observeRootWork(delta, finished = false)
        if (pendingRootSolve === pending) takePendingRootSolve()
        try {
            pending.close()
        } catch (closeFailure: Throwable) {
            failure.addSuppressed(closeFailure)
        }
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
            observeSparseTrial(solver)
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
    var observed = false
    try {
        checkContinuedRootBound(model, null, token)
        beginRootPointQuery(model)
        val attempt = propagator.solveFloat(token = token, queryAllowance = {
            minOf(rootPrimalWorkBudget(), retainedRootRemainingWork()).coerceAtLeast(1L)
        })
        if (rootPointObservationEnabled) {
            endRootPointQuery(model, attempt?.second, propagator.floatPaused, propagator.floatTermination)
        }
        if (attempt == null) observeSparsePausedProgress()
        val result = attempt?.second
        if (sparseTrialActive) {
            observed = true
            observeRootWork(propagator.lastMetrics.copy(preparationOps = 0L), finished = !propagator.floatPaused)
        }
        val termination = propagator.floatTermination
        val observedBeforeCheck = automaticSparseTrial && result?.optimal == true && observeResult != null
        if (observedBeforeCheck) observeResult?.invoke(result, termination)
        if (result != null || (automaticSparseTrial && propagator.floatPaused)) {
            checkContinuedRootBound(model, result, token)
        }
        outcome = if (result?.optimal == true) "RETAINED_OPTIMAL" else {
            "RETAINED_${termination?.name ?: "OTHER"}"
        }
        if (!observedBeforeCheck) observeResult?.invoke(result, termination)
        if (result?.optimal != true && (propagator.floatPaused || termination == LpFloatTermination.WORK ||
                termination == LpFloatTermination.PIVOTS || termination == LpFloatTermination.CANCELLED)
        ) {
            rootRoundingInterrupted = true
        }
        attempt?.first?.let(::observeSparseTrial)
        return result?.takeIf { it.optimal }
    } finally {
        try {
            if (!observed) {
                observeRootWork(propagator.lastMetrics.copy(preparationOps = 0L), finished = !propagator.floatPaused)
            }
        } finally {
            sink.lp.observePrimalPhase("PRIMAL_LP_DUAL", outcome, started.elapsedNow().inWholeNanoseconds)
        }
    }
}

private fun LpEngine.targetOfCol(
    relaxation: LpRelaxation,
    intTarget: LongArray,
    boolTarget: BooleanArray,
    col: Int,
): Double? {
    if (col < 0 || col >= relaxation.colVarId.size) return null
    val v = relaxation.colVarId[col]
    return if (relaxation.colIsBool[col]) {
        if (boolTarget[v]) 1.0 else 0.0
    } else {
        intTarget[v].toDouble()
    }
}

// +1·x for a target at the lower bound, −1·x at the upper bound, 0 for an interior integer target whose
// |x − t| is not linear. Null when no coordinate contributes.
private fun LpEngine.distanceObjective(
    relaxation: LpRelaxation,
    intTarget: LongArray,
    boolTarget: BooleanArray,
): LinearObjective? {
    var any = false
    val intCoef = LongArray(problem.numIntVars) { v ->
        if (relaxation.intColOf[v] < 0) return@LongArray 0L
        val d = problem.rootDomainOf(v)
        when {
            intTarget[v] <= d.min -> {
                any = true
                1L
            }

            intTarget[v] >= d.max -> {
                any = true
                -1L
            }

            else -> 0L
        }
    }
    val boolCoef = LongArray(problem.numBoolVars) { b ->
        if (relaxation.boolColOf[b] < 0) {
            0L
        } else {
            any = true
            if (boolTarget[b]) -1L else 1L
        }
    }
    return if (any) LinearObjective(boolWeights = boolCoef, intCoefficients = intCoef) else null
}

private const val PUMP_ROUNDS = 20

private const val PUMP_MAX_RESTARTS = 8

// Flips per perturbation are this plus a random amount up to it.
private const val PUMP_MIN_FLIP = 3

private const val PUMP_FRAC_TOL = 1e-6
