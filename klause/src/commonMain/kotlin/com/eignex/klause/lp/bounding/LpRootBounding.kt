package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.cut.CutContext
import com.eignex.klause.lp.cut.CutPool
import com.eignex.klause.lp.cut.CutSeparator
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.CutPremise
import com.eignex.klause.lp.engine.CutRowKey
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPhaseTimer
import com.eignex.klause.lp.engine.LpSolvePhase
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.ResumableLpSolver
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.RootDomains
import com.eignex.klause.lp.relaxation.SessionDomains
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.MutableExecutionControl
import com.eignex.klause.util.lowerBoundDouble
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.suppressing
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.round
import kotlin.time.TimeSource

// The sound global objective lower bound at the root (`certifiedTightObjectiveLowerBound`) with the
// harvested cuts, or NaN when the relaxation is empty, not optimal or overflows.
internal fun LpEngine.rootLpRelaxationBound(
    relaxer: CpToLpRelaxation,
    globalCuts: List<Cut>,
    cancellation: ExecutionControl = ExecutionControl.Never,
): Double {
    val timer = LpPhaseTimer(sink.lp.certificationObserver(LpRoute.ROOT), LpSolvePhase.ROOT_QUERY)
    val before = totalSolveWork()
    val sourceCuts = if (problem.intBounds.hasOpenSides) globalCuts.filterNot { cut ->
        cut.family == CutFamily.SCHEDULING_COMPLETION ||
            cut.provenance?.facts?.any { it.premise is CutPremise.SchedulingResource } == true
    } else globalCuts
    var stage = "AT_SOURCE_LAYOUT"
    val bound = try {
        standaloneRootLpRelaxationBound(relaxer, sourceCuts, cancellation).also {
            stage = if (it.isNaN()) "DECLINED" else "BOUND"
        }
    } catch (_: CheckedLongOverflowException) {
        stage = "SCALAR_WIDTH"
        Double.NaN
    } catch (_: LpAssemblyCancelled) {
        stage = "ASSEMBLY_CANCELLED"
        Double.NaN
    } finally {
        timer.finish("STANDALONE_$stage", totalSolveWork() - before)
    }
    val preCut = rootBoundBeforeSchedulingCuts?.takeIf { it.first === relaxer }?.second ?: return bound
    return if (bound.isNaN() || preCut > bound) preCut else bound
}

private fun LpEngine.standaloneRootLpRelaxationBound(
    relaxer: CpToLpRelaxation,
    globalCuts: List<Cut>,
    cancellation: ExecutionControl,
): Double {
    val domains = if (problem.intBounds.hasOpenSides) {
        RootDomains(problem)
    } else {
        SessionDomains(PropagationSession(problem))
    }
    val relaxation = relaxer.build(domains, globalCuts, cancellation)
    // Charged after the solve, so a slice smaller than the assembly still opens a solve that later slices resume.
    return try {
        if (relaxation.model.n == 0) Double.NaN else solveStandaloneRoot(relaxation, cancellation)
    } finally {
        noteRootOverhead(relaxation.model.extent() * LpNodeOverhead.BUILD)
    }
}

internal inline fun <T> LpEngine.observedRootSolve(simplex: TableauCutSolver, solve: () -> T): T = try {
    solve()
} finally {
    try {
        observeRootSolve(simplex)
    } finally {
        simplex.close()
    }
}

private fun LpEngine.solveStandaloneRoot(relaxation: LpRelaxation, cancellation: ExecutionControl): Double {
    noteRootOverhead(relaxation.model.m.toLong())
    val workLimit = nodeWorkBudget()
    val rowGenLimit = if (params.lpPlan.probe) {
        rootSliceWorkAllowance()?.let { offered ->
            if (offered <= 0L) return Double.NaN
            minOf(workLimit, offered)
        } ?: workLimit
    } else workLimit
    LpRowGeneration.eligibleRows(relaxation.model, relaxation.rowFactorIds)
        ?.takeIf { LpRowGeneration.affordable(relaxation.model, rowGenLimit) }
        ?.let { omissible -> return rowGenerationRootBound(relaxation, omissible, rowGenLimit, cancellation) }
    if (params.lpPlan.probe) {
        return resumableStandaloneRootBound(relaxation, workLimit, cancellation)
    }
    val simplex = dualSimplex(relaxation.model, cancellation, workLimit)
    val result = observedRootSolve(simplex) { simplex.solve() }
    val bound = result?.let { checkedRootBound(relaxation, it) } ?: Double.NaN
    retainRootPrimalGuidance(relaxation, result, cancellation)
    return bound
}

@Suppress("TooGenericExceptionCaught") // Preserves primary failure while releasing cursor and solver.
private fun LpEngine.resumableStandaloneRootBound(
    relaxation: LpRelaxation,
    workLimit: Long,
    cancellation: ExecutionControl,
): Double {
    val offered = rootSliceWorkAllowance()
    if (offered == 0L || cancellation.pollStop()) return Double.NaN
    val rootRemaining = rootPrimalRemainingWork()
    if (rootRemaining != null && rootRemaining <= 0L) return Double.NaN
    val quantum = minOf(workLimit, offered ?: Long.MAX_VALUE, rootRemaining ?: Long.MAX_VALUE)
    val invocation = MutableExecutionControl(cancellation)
    val simplex = dualSimplex(relaxation.model, invocation, workLimit = quantum)
    fun conclude(result: FloatLpResult?, termination: LpFloatTermination?): Double {
        val bound = result?.let { checkedRootBound(relaxation, it) } ?: Double.NaN
        if (result?.optimal == true) {
            retainRootPrimalGuidance(relaxation, result, cancellation)
        } else if (result != null &&
            (termination == LpFloatTermination.WORK || termination == LpFloatTermination.CANCELLED)
        ) {
            rootRoundingWarmStart = RootRoundingWarmStart(objective, relaxation, result.basis, sourceProblem = problem)
        }
        return bound
    }
    val resumable = simplex as? ResumableLpSolver
    if (resumable == null) {
        val result = observedRootSolve(simplex) { simplex.solve() }
        return conclude(result, simplex.lastTermination)
    }
    val pending = openPendingRootSolve(relaxation, problem, resumable, invocation)
    val step = try {
        pending.advance(quantum.coerceAtLeast(0L), cancellation)
    } catch (failure: Throwable) {
        val delta = resumable.lastMetrics - pending.reported
        if (delta.workOps > 0L || delta.pivots > 0) observeRootWork(delta, finished = false)
        failure.suppressing { pending.close() }
        throw failure
    }
    val actual = resumable.lastMetrics
    val delta = actual - pending.reported
    pending.reported = actual
    if (step is LpSolveStep.Paused) {
        val bound = try {
            checkOrdinaryRootBound(relaxation, null, resumable, cancellation, recordContinued = false)
        } finally {
            observeRootWork(delta, finished = false)
        }
        retainPendingRootSolve(pending)
        rootRoundingWarmStart = RootRoundingWarmStart(objective, relaxation, sourceProblem = problem)
        return bound
    }
    val result = (step as LpSolveStep.Completed<FloatLpResult?>).value
    val termination = resumable.lastTermination
    try {
        observeRootWork(delta, finished = true)
    } finally {
        pending.close()
    }
    return conclude(result, termination)
}

// The working solves share the single root solve's work limit. Only a result whose point satisfies every omitted
// row is optimal, so an incomplete one bounds the relaxation without becoming a root point. As with a full
// assembly, a refutation or unbounded relaxation supplies no root bound.
private fun LpEngine.rowGenerationRootBound(
    relaxation: LpRelaxation,
    omissible: BooleanArray,
    workLimit: Long,
    cancellation: ExecutionControl,
): Double {
    val started = TimeSource.Monotonic.markNow()
    val before = totalSolveWork()
    val generation = LpRowGeneration(
        relaxation.model, omissible, cancellation, workLimit, pivotLimit = 0,
        newSolver = { model, work, pivots -> dualSimplex(model, cancellation, work, pivots) },
        chargeSolve = { observeRootSolve(it) },
        chargeWork = ::noteRootOverhead,
        feasibilityTolerance = solveContext.feasibilityTolerance,
        minBatch = boundingTuning.minRowGenerationBatch,
    )
    val outcome = generation.solve()
    val result = (outcome as? LpRowGenerationOutcome.Solved)?.result
    val bound = result?.let { checkedRootBound(relaxation, it) } ?: Double.NaN
    retainRootPrimalGuidance(relaxation, result, cancellation)
    val label = when {
        outcome is LpRowGenerationOutcome.Infeasible -> "INFEASIBLE"
        outcome is LpRowGenerationOutcome.Unbounded -> "UNBOUNDED"
        result == null -> "DECLINED"
        result.optimal -> "OPTIMAL"
        else -> "INCOMPLETE"
    }
    sink.lp.observeRootRowGeneration(label, generation.solves, generation.scans, generation.installedRows,
        relaxation.model.m, started.elapsedNow().inWholeNanoseconds, totalSolveWork() - before)
    return bound
}

private fun LpEngine.checkedRootBound(
    relaxation: LpRelaxation,
    result: FloatLpResult,
    charged: Boolean = false,
): Double {
    val lower = objectiveLowerBound(relaxation.model, result.duals, rootCertificationObserver(), charged)
    return projectCertifiedLowerBound(relaxation, lower)
}

internal fun LpEngine.checkOrdinaryRootBound(
    relaxation: LpRelaxation,
    result: FloatLpResult?,
    pausedSolver: LpSolver?,
    cancellation: ExecutionControl,
    recordContinued: Boolean,
): Double {
    if (cancellation.pollStop()) return Double.NaN
    val duals = result?.duals ?: run {
        val snapshotWork = 8L * relaxation.model.m
        if (lpWorkAllowanceSpent(snapshotWork)) return Double.NaN
        noteRootOverhead(snapshotWork)
        pausedSolver?.pausedDualProposal(cancellation) ?: return Double.NaN
    }
    if (duals.size != relaxation.model.m || cancellation.pollStop()) return Double.NaN
    val lower = objectiveLowerBound(relaxation.model, duals, rootCertificationObserver(), charged = false)
    val bound = if (cancellation.pollStop()) Double.NaN else projectCertifiedLowerBound(relaxation, lower)
    if (!bound.isFinite()) return Double.NaN
    recordOrdinaryRootLowerBound(bound)
    if (recordContinued && bound > (continuedRootLowerBound ?: Double.NEGATIVE_INFINITY)) {
        continuedRootLowerBound = bound
    }
    return bound
}

private fun LpEngine.projectCertifiedLowerBound(relaxation: LpRelaxation, lower: Double?): Double {
    if (numericalDeductions) {
        val value = lower ?: return Double.NaN
        return numericalSourceLowerBound(value, relaxation.objectiveConstant).takeIf { it.isFinite() } ?: Double.NaN
    }
    val full = lower?.let { BigFraction.ofDouble(it) }?.plus(BigFraction.ofLong(relaxation.objectiveConstant))
    val projected = full?.lowerBoundDouble() ?: return Double.NaN
    val integral = relaxation.model.hasIntegralObjective()
    return when {
        integral && sourceObjectiveRange(relaxation) == null -> Double.NaN
        integral && abs(projected) >= MAX_EXACT_INTEGER_DOUBLE -> projected.nextDown()
        else -> projected
    }
}

// Root separation alone does not make a cut global: a root box may close a source-open side. A 64-bit
// overflow keeps the global cuts already pooled.
@Suppress("LongParameterList", "TooGenericExceptionCaught") // root ownership must preserve arbitrary solver failures
internal fun LpEngine.harvestRootCuts(
    relaxer: CpToLpRelaxation,
    session: PropagationSession,
    separators: List<CutSeparator>,
    gomory: Boolean,
    mir: Boolean,
    cancellation: ExecutionControl = ExecutionControl.Never,
): List<Cut> {
    if (session.isUnsatAtRoot) return emptyList()
    val rootSeparators = if (problem.intBounds.hasOpenSides) {
        separators.filterNot { it.family == CutFamily.SCHEDULING_COMPLETION }
    } else separators
    if (rootSeparators.isEmpty() && !gomory && !mir) return emptyList()
    beginCutAttribution(LpRoute.ROOT)
    sink.lp.cutLifecycle.families = rootSeparators.mapTo(HashSet()) { it.family }.also {
        if (gomory) it.add(CutFamily.GOMORY)
        if (mir) it.add(CutFamily.MIR)
    }
    fun pool(limit: Int = cutTuning.cutPoolMaxCuts) = CutPool(
        maxCuts = limit,
        observe = { family, stage, outcome -> sink.lp.cutLifecycle.event(family, stage, outcome) },
        feasibilityTolerance = solveContext.feasibilityTolerance,
        tuning = cutTuning,
    )
    var pool = pool()
    try {
        var relaxation = sink.lp.cutLifecycle.measureShared("ASSEMBLY") {
            relaxer.build(session, cancellation = cancellation)
        }
        noteRootOverhead(relaxation.model.extent() * LpNodeOverhead.BUILD)
        if (relaxation.model.n == 0) return emptyList()
        if (!cutSeparationSupported(relaxation, cancellation, root = true)) return emptyList()
        if (ordinaryCutSeparation) {
            pool = pool(minOf(cutTuning.cutPoolMaxCuts, relaxation.model.m))
        }
        var simplex = dualSimplex(relaxation.model, cancellation)
        var ownedSimplex: TableauCutSolver? = simplex
        var primaryFailure: Throwable? = null
        try {
            val initial = try {
                simplex.solve()
            } finally {
                observeRootSolve(simplex)
            }
            var result = initial ?: return emptyList()
            var resultObserved = false
            var beforeScheduling = true
            var installedCutRows: List<CutRowKey<Int>>? = null
            var round = 0
            while (round++ < cutTuning.defaultRootCutRounds && !cancellation.pollStop()) {
                relaxation.sourceMap?.withCpBounds(relaxation.model, session, ::noteSourceWork)?.let(pool::remap)
                pool.observe(result.primal)
                resultObserved = true
                val ctx = CutContext(
                    problem, relaxation, result.primal, session, cancellation, ::noteRootOverhead,
                    solveContext.feasibilityTolerance, cutTuning, rootSeparatorWorkLimit(),
                )
                // Keep only cuts justified beyond the root box; open source sides can have invented endpoints.
                val structural = rootSeparators.flatMap { constructCuts(it, ctx) }.mapNotNull {
                    when {
                        it.provenance != null || it.tableau != null -> mapGlobalCut(it, relaxation)
                        it.global -> it
                        else -> null
                    }
                }
                val mappedTableau = constructTableauCuts(
                    simplex, gomory, mir, boundingTuning.gomoryCutsPerRound, cancellation,
                ).mapNotNull { mapGlobalCut(it, relaxation) }
                if (beforeScheduling && structural.any { it.family == CutFamily.SCHEDULING_COMPLETION }) {
                    beforeScheduling = false
                    val before = checkedRootBound(relaxation, result, charged = true)
                    if (before.isFinite()) rootBoundBeforeSchedulingCuts = relaxer to before
                }
                val candidates = structural + mappedTableau
                val added = candidates.count { pool.add(it, relaxation) }
                observeRootCutAccounting(candidates.size, 0, 0)
                if (added == 0) break
                if (ordinaryCutSeparation) {
                    pool.observe(result.primal)
                    pool.retainMostActive()
                } else if (!beforeScheduling) {
                    val limit = schedulingRootPoolLimit(pool.maxCuts)
                    pool.retainMostActive(limit)
                    if (pool.size == 0) break
                }
                val selected = pool.cuts()
                if (!beforeScheduling) {
                    val keys = selected.map(Cut::key)
                    if (keys == installedCutRows) break
                    installedCutRows = keys
                }
                sink.lp.cutLifecycle.families = selected.mapTo(HashSet()) { it.family }
                relaxation = observeRootCutBuild(selected.size) {
                    sink.lp.cutLifecycle.measureShared("ASSEMBLY") { relaxer.build(session, selected, cancellation) }
                }
                noteRootOverhead(relaxation.model.extent() * LpNodeOverhead.BUILD)
                activateCutAttribution(relaxation)
                val replacement = dualSimplex(relaxation.model, cancellation)
                ownedSimplex = replacement
                sink.lp.cutLifecycle.measureShared("RETIREMENT") { simplex.close() }
                simplex = replacement
                val next = try {
                    simplex.solve()
                } finally {
                    observeRootSolve(simplex)
                }
                if (next == null) break
                observeCutFill(next.luMaxFill, relaxation.model.m)
                result = next
                resultObserved = false
            }
            // Trim the inherited pool to the cuts most active at the final LP point.
            if (!resultObserved) pool.observe(result.primal)
            pool.retainMostActive()
        } catch (failure: Throwable) {
            primaryFailure = failure
            throw failure
        } finally {
            val owned = ownedSimplex
            ownedSimplex = null
            primaryFailure.suppressing { sink.lp.cutLifecycle.measureShared("RETIREMENT") { owned?.close() } }
        }
    } catch (_: CheckedLongOverflowException) {
        return pool.cuts()
    } catch (_: LpAssemblyCancelled) {
        return pool.cuts()
    } finally {
        sink.lp.cutLifecycle.families = emptySet()
        sink.lp.cutLifecycle.recipe = LpRoute.NODE
    }
    return pool.cuts()
}

private fun schedulingRootPoolLimit(maxCuts: Int): Int = maxCuts.coerceAtLeast(0)

internal fun objectiveCoefficients(model: LpModel): DoubleArray = DoubleArray(model.n) { model.costD(it) }
