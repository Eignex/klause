package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.cut.CutContext
import com.eignex.klause.lp.cut.SourceCut
import com.eignex.klause.lp.cut.orNull
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ComponentLpSolverCapability
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.FarkasRoute
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.FloatNodeView
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpCertifierCost
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpComponentRefutation
import com.eignex.klause.lp.engine.LpDeductionCertificate
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPhaseMetrics
import com.eignex.klause.lp.engine.LpSolvePhase
import com.eignex.klause.lp.engine.LpSolver
import com.eignex.klause.lp.engine.MixedCertificateMeter
import com.eignex.klause.lp.engine.TableauCutSolver
import com.eignex.klause.lp.engine.acceptNullable
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.certifiedTightObjectiveLowerBound
import com.eignex.klause.lp.engine.certifyLpFarkas
import com.eignex.klause.lp.engine.checkedLpConflict
import com.eignex.klause.lp.engine.checkedLpWitness
import com.eignex.klause.lp.engine.exactBits
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.engine.lowerBoundAsDouble
import com.eignex.klause.lp.engine.lpConditioning
import com.eignex.klause.lp.engine.newComponentTableauCutSolver
import com.eignex.klause.lp.engine.newPersistentLpSolver
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.engine.nodeDualCertificate
import com.eignex.klause.lp.engine.numericalRefutationRay
import com.eignex.klause.lp.engine.observeLpClaim
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.CutSourceWork
import com.eignex.klause.lp.relaxation.LpAssemblyCancelled
import com.eignex.klause.lp.relaxation.LpExplanation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.ConflictAnalyzer.AnalysisResult.LearnedConstraint
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.floorDouble
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.UNIT_ROUNDOFF
import com.eignex.klause.util.linearRowActivity
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.suppressing
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.addExactOrNull
import com.eignex.util.numbers.mulExact
import kotlin.math.abs
import kotlin.math.nextUp
import kotlin.math.round

internal fun LpEngine.linearLowerBound(obj: LinearObjective, session: PropagationSession): Long = try {
    val sp = session.problem
    val ni = minOf(sp.numIntVars, obj.intCoefficientValues.size)
    linearRowActivity(
        ni, addExact(obj.constant, boolLowerBoundPart(obj, session)), maximum = false,
        coefficient = { obj.intCoefficientValues[it] },
        bound = { index, upper ->
            val domain = session.intDomain(index)
            if (upper) domain.max else domain.min
        },
    ) { total, coefficient, endpoint ->
        addExact(total, mulExact(coefficient, endpoint))
    }
} catch (_: CheckedLongOverflowException) {
    // A wrapped accumulation could overshoot the incumbent and prune wrongly; no bound is the
    // sound fallback.
    Long.MIN_VALUE
}

// Once installed at the root the trail maintains this sum incrementally, avoiding an O(numBoolVars)
// rescan per node. The rescan path throws on overflow so the caller falls back to no bound.
private fun LpEngine.boolLowerBoundPart(obj: LinearObjective, session: PropagationSession): Long {
    if (session.installObjectiveBoolBound(obj.boolWeightValues)) return session.objectiveBoolLowerBound()
    var sum = 0L
    val nb = minOf(session.problem.numBoolVars, obj.boolWeightValues.size)
    for (b in 0 until nb) {
        val w = obj.boolWeightValues[b]
        val v = session.boolValue(b)
        sum = addExact(
            sum,
            when {
                v == true -> w
                v == false -> 0L
                w < 0L -> w
                else -> 0L
            },
        )
    }
    return sum
}

// The smallest value `≥ lb` congruent to `r` modulo `g` (`g ≥ 1`, `0 ≤ r < g`).
internal fun roundUpToResidue(lb: Long, g: Long, r: Long): Long? =
    addExactOrNull(lb, (r - lb.mod(g)).mod(g))

internal fun LpEngine.dualSimplex(
    model: LpModel,
    cancellation: ExecutionControl,
    workLimit: Long = nodeWorkBudget(),
    iterationLimit: Int = 0,
): TableauCutSolver {
    requireOpen()
    if (params.lpPlan.componentOwnership) return newComponentTableauCutSolver(
        model, cancellation, iterationLimit, workLimit, adaptiveWork, solveContext.engineFactory, pricingOptions,
        numericalDeductions = numericalDeductions,
        feasibilityTolerance = solveContext.feasibilityTolerance,
    )
    return newTableauCutSolver(
        model,
        cancellation,
        iterationLimit = iterationLimit,
        workLimit = workLimit,
        trackDegeneracy = adaptiveWork,
        pricing = pricingOptions,
        factory = solveContext.engineFactory,
        feasibilityTolerance = solveContext.feasibilityTolerance,
    )
}

// Source nodes use their retained scoped owner, which already has its basis factorized. An external
// model installs separate exact authority; other models use a bounded fresh solve, the only one that
// reads warm hints. Replacement cleanup must preserve arbitrary solve and close failures.
@Suppress("TooGenericExceptionCaught", "ThrowsCount")
internal fun LpEngine.solveNode(
    model: LpModel,
    warm: Basis?,
    cancellation: ExecutionControl,
    continuationWorkAllowance: (() -> Long?)? = null,
    queryAdmission: ((Boolean) -> Boolean)? = null,
): Pair<LpSolver, FloatLpResult?>? {
    val scopedAllowance = this::scopedNodeAllowance
    scopedAllowance()?.let { work ->
        propagator.resetSolveMetrics()
        if (work == 0L) return null
    }
    val queryAllowance = this::retainedNodeQueryAllowance
    nodeUsesTrail = cpAdapter.currentModel === model
    if (nodeUsesTrail) {
        return propagator.solveFloat(
            warm, cancellation, continuationWorkAllowance,
            queryAllowance = queryAllowance, queryAdmission = queryAdmission, preparationAllowance = scopedAllowance,
        )
    }
    model.authoritativeModel()?.let { exact ->
        nodeUsesTrail = true
        cpAdapter.localModel()
        if (!propagator.install(model, exact)) return null
        return propagator.solveFloat(
            warm, cancellation, continuationWorkAllowance,
            queryAllowance = queryAllowance, queryAdmission = queryAdmission, preparationAllowance = scopedAllowance,
        )
    }
    if (queryAdmission?.invoke(false) == false) return null
    noteNodeOverhead(model.extent() * LpNodeOverhead.SETUP)
    if (scopedAllowance() == 0L) return null
    val fresh = newPersistentLpSolver(
        model,
        cancellation,
        iterationLimit = 0,
        workLimit = nodeQueryWorkBudget() ?: nodeWorkBudget(),
        trackDegeneracy = adaptiveWork,
        pricing = pricingOptions,
        factory = solveContext.engineFactory,
        feasibilityTolerance = solveContext.feasibilityTolerance,
    )
    val displaced = nodeSimplex
    try {
        displaced?.close()
    } catch (closeFailure: Throwable) {
        nodeSimplex = null
        closeFailure.suppressing { fresh.close() }
        throw closeFailure
    }
    nodeSimplex = fresh
    return try {
        fresh to fresh.solve(warm)
    } catch (failure: Throwable) {
        nodeSimplex = null
        failure.suppressing { fresh.close() }
        throw failure
    }
}

// Reads the cost off the engine rather than the result: a dual-unbounded or non-convergent solve has
// no result, and every `observeSolve` must pair with exactly one charge.
internal fun LpEngine.observeSolveCost(sink: SolveStatsSink, solver: LpSolver) {
    sink.lp.observeEngineCost(LpRoute.NODE, solver.lastMetrics)
    noteSolveOps(solver.lastWorkOps)
}

// The explanation is null when learning is off or the prune has no expressible reason. An explanation that rests on
// the objective cutoff is not pooled, since pooled clauses assume no incumbent.
internal class LpNodeOutcome(
    val prune: Boolean,
    val basis: Basis?,
    val explanation: IntArray? = null,
    val queryDeferred: Boolean = false,
    val kind: LpPruneKind? = null,
    val restsOnCutoff: Boolean = false,
    val preparationMiss: Boolean = false,
)

// What refuted a pruned node, for the counters that split pruned nodes by whether they carry a reason.
internal enum class LpPruneKind { FARKAS, CUT_FARKAS, BOUND, COMPONENT_BOUND, TRIAL, PROPAGATION, FIXING, ROWS, STRICT }

// Bounded, restart-spanning dedup of LP clauses. Entries record whether the persistent CP session
// already holds the clause so restart sharing does not register it twice; retained keys outlive a drain.
internal class LpNogoodPool(private val cap: Int = 4096) {
    class Entry(val literals: IntArray, val registered: Boolean)

    private val seen = HashSet<String>()
    private val pending = ArrayList<Entry>()

    fun add(nogood: IntArray, registered: Boolean = false): Boolean {
        if (nogood.isEmpty() || seen.size >= cap) return false
        val key = nogood.sorted().joinToString(",")
        if (!seen.add(key)) return false
        pending.add(Entry(nogood, registered))
        return true
    }

    fun drain(): List<Entry> {
        if (pending.isEmpty()) return emptyList()
        val out = ArrayList(pending)
        pending.clear()
        return out
    }
}

@Suppress("LongParameterList")
internal fun LpEngine.lpBoundAndFix(
    relaxer: CpToLpRelaxation,
    session: PropagationSession,
    bound: Double,
    sink: SolveStatsSink,
    objectiveVar: Int,
    objectiveAscending: Boolean,
    cancellation: ExecutionControl,
    hints: LpHintSink? = null,
    learn: Boolean = false,
    warm: Basis? = null,
    cutsAllowed: Boolean = false,
): LpNodeOutcome = try {
    beginCutAttribution(LpRoute.NODE)
    sink.lp.cutLifecycle.families = cutPool.cuts().mapTo(HashSet()) { it.family }
    sink.lp.observeNodePass()
    sink.lp.clockStart()
    sparseSafePrune(
        relaxer, session, bound, sink, cancellation, objectiveVar, objectiveAscending, hints, learn, warm,
        cutsAllowed,
    )
} catch (_: CheckedLongOverflowException) {
    sparseCertifiedPrune(relaxer, session, bound, sink, cancellation)
} catch (_: LpAssemblyCancelled) {
    LpNodeOutcome(false, null, preparationMiss = true)
} finally {
    sink.lp.clockStop()
    sink.lp.cutLifecycle.families = emptySet()
}

// Loads only the pooled cuts `CutPool.select` picks for this point. A failed solve keeps the preceding
// model and result; infeasibility requires an exact certificate.
private fun LpEngine.foldSelectedCuts(
    session: PropagationSession,
    base: LpRelaxation,
    res: FloatLpResult,
    cancellation: ExecutionControl,
    sink: SolveStatsSink,
    learn: Boolean,
): LpCutOutcome {
    if (cutPool.size == 0) return LpCutOutcome.Solved(base, res)
    base.sourceMap?.let(cutPool::remap)
    cutPool.observe(res.primal)
    cutPool.retainMostActive()
    val selected = cutPool.select(res.primal, objectiveCoefficients(base.model), cutPool.maxCuts)
    return solveSelectedCuts(session, LpCutOutcome.Solved(base, res), selected, cancellation, sink, learn)
}

private sealed interface LpCutOutcome {
    class Solved(val relaxation: LpRelaxation, val result: FloatLpResult) : LpCutOutcome
    class Pruned(val explanation: IntArray?) : LpCutOutcome
}

private fun LpEngine.solveSelectedCuts(
    session: PropagationSession,
    previous: LpCutOutcome.Solved,
    selected: List<Cut>,
    cancellation: ExecutionControl,
    sink: SolveStatsSink,
    learn: Boolean,
): LpCutOutcome {
    if (selected.isEmpty() || cancellation.pollStop()) return previous
    val base = previous.relaxation
    val families = selected.mapTo(HashSet()) { it.family }
    sink.lp.cutLifecycle.families = sink.lp.cutLifecycle.families + families
    val tightened = sink.lp.observeCutBuild(selected.size) {
        sink.lp.cutLifecycle.measureShared("ASSEMBLY") { cpAdapter.cutRelaxation(base, session, selected) }
    }
        ?: return previous
    activateCutAttribution(tightened)
    if (tightened.model === base.model) return previous
    val attempt = try {
        solveNode(tightened.model, null, cancellation)
    } finally {
        sink.lp.observeSolve()
        sink.lp.observeEngineCost(LpRoute.NODE, propagator.lastMetrics)
        noteSolveOps(propagator.lastMetrics.workOps)
    }
    if (attempt == null || cancellation.pollStop()) return previous
    attempt.second?.let {
        observeCutFill(it.luMaxFill, tightened.model.m)
        return LpCutOutcome.Solved(tightened, it)
    }
    if (lpCounterResults.read(tightened.model, solveContext.certificationPolicy)?.witness != null) return previous
    val floatRay = attempt.first.infeasibleRay ?: return previous
    val ray = infeasibilityRay(tightened.model, floatRay, sink) ?: return previous
    recordPruneBound(Double.POSITIVE_INFINITY)
    sink.lp.observeInfeasiblePrune()
    observeCutRayUse(tightened, ray)
    LpClaim.CONTRADICTION.consumed(sink.lp.certificationObserver(LpRoute.NODE))
    return LpCutOutcome.Pruned(if (learn) learnedClause(tightened, ray, session, sink) else null)
}

private fun LpHintSink.recordPoint(engine: LpEngine, relaxation: LpRelaxation, result: FloatLpResult) {
    if (result.blocks > 1 && !engine.params.lpPlan.componentOwnership) {
        val permitted = engine.componentGuidanceEvidence.permitsPoint(
            engine.hasComponentHintIncumbent(), result.optimal,
        ) { points, refutations, use ->
            val observer = engine.sink.lp.certificationObserver(LpRoute.NODE)
            observer.observePhase(LpPhaseMetrics(LpSolvePhase.NODE_DEDUCTION, "COMPONENT_GUIDANCE_POINTS", 0L,
                steps = points))
            observer.observePhase(LpPhaseMetrics(LpSolvePhase.NODE_DEDUCTION, "COMPONENT_GUIDANCE_REFUTATIONS", 0L,
                steps = refutations))
            engine.sink.observeDeduction(if (use) "COMPONENT_GUIDANCE_ENABLED" else "COMPONENT_GUIDANCE_WITHHELD")
        }
        if (!permitted) return
        engine.noteNodeOverhead(1L)
        recordComponentValues(relaxation, result.primal)
        return
    }
    engine.noteNodeOverhead(relaxation.model.extent() * LpNodeOverhead.GUIDANCE)
    record(relaxation, result.primal, result.duals)
    if (result.optimal) recordObjective(relaxation, result.objective)
}

// Float duals feed the tighter of the safe bound and the certificate's integer-multiplier bound, both
// O(nnz) per node. Any solver failure keeps the node.
//
// Safe bound: A. Neumaier and O. Shcherbina, "Safe bounds in linear and mixed-integer linear
// programming", Mathematical Programming 99, 2004. https://doi.org/10.1007/s10107-003-0433-3
@Suppress("LongParameterList")
internal fun LpEngine.sparseSafePrune(
    relaxer: CpToLpRelaxation,
    session: PropagationSession,
    bound: Double,
    sink: SolveStatsSink,
    cancellation: ExecutionControl,
    objectiveVar: Int,
    objectiveAscending: Boolean,
    hints: LpHintSink? = null,
    learn: Boolean = false,
    warm: Basis? = null,
    cutsAllowed: Boolean = false,
): LpNodeOutcome {
    if (cancellation.pollStop()) return LpNodeOutcome(false, null)
    // Gated residual fast path: re-solve the persistent node-invariant gated model with its kept LU
    // factorization. Sound as a filter because the gated rows' inactive forms are implied by the box, so
    // both models share a feasible set; a feasible verdict deduces only "keep", hence satisfaction only.
    val satisfactionOnly = !bound.isFinite() && !(objectiveVar >= 0 && objectiveAscending)
    if (satisfactionOnly) {
        gatedResidual(session)?.let { filter ->
            // The gated model is a pure function of the enforcement, so the verdict is memoized.
            if (filter.lastFeasible && filter.enforced.contentEquals(filter.lastEnforced)) {
                return LpNodeOutcome(false, null)
            }
            filter.lastFeasible = false
            val gatedModel = filter.relaxation.model
            sink.lp.observeSolve()
            val gatedResult = try {
                filter.simplex.resolveGated(filter.enforced)
            } finally {
                observeSolveCost(sink, filter.simplex)
            }
            if (gatedResult != null) {
                filter.enforced.copyInto(filter.lastEnforced)
                filter.lastFeasible = true
                return LpNodeOutcome(false, null)
            }
            // The engine solves the closure of the strict rows. A Farkas proof restricted to the enforced rows is one
            // over the active submodel, so the refutation prunes without building the per-node model: under numerical
            // deductions the engine's infeasibility refutes, and in exact mode the ray must pass its check, else the
            // node falls through to the per-node path below.
            val gatedRay = filter.simplex.infeasibleRay?.copyOf()
            if (gatedRay != null && !cancellation.pollStop()) {
                for (i in 0 until gatedModel.m) if (!filter.enforced[i]) gatedRay[i] = 0.0
                val ray = infeasibilityRay(gatedModel, gatedRay, sink)
                if (ray != null) {
                    recordPruneBound(Double.POSITIVE_INFINITY)
                    sink.lp.observeInfeasiblePrune()
                    LpClaim.CONTRADICTION.consumed(sink.lp.certificationObserver(LpRoute.NODE))
                    hints?.recordInfeasible()
                    val clause = if (learn) {
                        learnedClause(filter.relaxation, ray, session, sink)
                    } else {
                        null
                    }
                    return LpNodeOutcome(true, null, clause, kind = LpPruneKind.FARKAS)
                }
            }
        }
    }
    val relaxation = nodeRelaxation(relaxer, session) ?: return LpNodeOutcome(false, null, preparationMiss = true)
    activateCutAttribution(relaxation)
    if (cancellation.pollStop()) return LpNodeOutcome(false, null, preparationMiss = true)
    if (relaxation.model.m == 0 && cutPool.size == 0 && (relaxation.model.n == 0 || satisfactionOnly)) {
        return LpNodeOutcome(false, null, queryDeferred = satisfactionOnly, preparationMiss = true)
    }
    val model = relaxation.model
    if (session.decisionLevel == 0 &&
        deferSettledRetainedRoot(session, model, bound, objectiveVar, objectiveAscending)
    ) {
        return LpNodeOutcome(false, null, queryDeferred = true)
    }
    // Nodes solve the root's matrix, so a deeper reading would repeat the O(nnz) pass for the same answer.
    if (session.decisionLevel == 0) {
        val spread = lpConditioning(model)
        sink.lp.observeRootConditioning(
            session.decisionLevel,
            spread.minValue,
            spread.maxValue,
            spread.rowRatio,
        )
    }
    val strictSource = !numericalDeductions && model.rowStrict.any { it }
    val strictSourceCheck = strictSource && scopedNodeAllowance() == null
    if (strictSourceCheck) {
        sink.lp.observeSolve()
        strictSourcePrune(relaxation, session, bound, sink, cancellation, learn)?.let { return it }
    }
    val attempted = solveNode(model, warm, cancellation,
        queryAdmission = queryAdmissionFor(session, strictSource))
    if (nodeQueryDeferred) return LpNodeOutcome(false, null, queryDeferred = true)
    if (!strictSourceCheck) sink.lp.observeSolve()
    if (attempted == null) {
        sink.lp.observeEngineCost(LpRoute.NODE, propagator.lastMetrics)
        noteSolveOps(propagator.lastMetrics.workOps)
        observeNodePause()
        return LpNodeOutcome(false, null)
    }
    val (simplex, floatResult) = attempted
    // Read the cost off the solver: a dual-unbounded solve, the kind that prunes, returns no result.
    if (nodeUsesTrail) {
        sink.lp.observeEngineCost(LpRoute.NODE, propagator.lastMetrics)
        noteSolveOps(propagator.lastMetrics.workOps)
    } else {
        observeSolveCost(sink, simplex)
    }
    if (cancellation.pollStop()) return LpNodeOutcome(false, null)
    // Candidate points supply degeneracy feedback; a missing point requires an explicit termination policy.
    floatResult?.let {
        observeNodeWork(it.optimal, simplex.lastDegenerateColumns, simplex.lastColumns, model.m, model.nonzeros())
    }
    if (floatResult == null) observeNodeWorkStop(simplex)
    val result = floatResult ?: run {
        if (pruneWithComponentBound(relaxation, simplex, bound, sink, cancellation)) {
            return LpNodeOutcome(true, null, kind = LpPruneKind.COMPONENT_BOUND)
        }
        if (lpCounterResults.read(model, solveContext.certificationPolicy)?.witness != null) {
            return LpNodeOutcome(false, null)
        }
        // A dual-unbounded termination is only a candidate infeasibility until its ray is confirmed.
        val localRay = if (numericalDeductions && simplex is ComponentLpSolverCapability) {
            model.exactState?.let {
                simplex.numericalFarkasRay(
                    it, cancellation,
                    canCheck = { work -> !lpWorkAllowanceSpent(work) },
                    onAdditionalWork = this::noteNodeOverhead,
                )
            }
        } else null
        if (cancellation()) return LpNodeOutcome(false, null)
        val ray = localRay?.ray ?: simplex.infeasibleRay?.let { infeasibilityRay(model, it, sink) }
        if (cancellation()) return LpNodeOutcome(false, null)
        if (ray != null) {
            if (localRay != null) {
                sink.observeDeduction("FARKAS_COMPONENT")
                if (!params.lpPlan.componentOwnership) {
                    componentGuidanceEvidence.recordRefutation(hasComponentHintIncumbent())
                }
            }
            observeCutRayUse(relaxation, ray)
            recordPruneBound(Double.POSITIVE_INFINITY)
            sink.lp.observeInfeasiblePrune()
            LpClaim.CONTRADICTION.consumed(sink.lp.certificationObserver(LpRoute.NODE))
            hints?.recordInfeasible()
            // A ray citing an auxiliary column or unbacked non-global row prunes reason-less.
            val clause = if (learn) learnedClause(relaxation, ray, session, sink, localRay) else null
            return LpNodeOutcome(true, null, clause, kind = LpPruneKind.FARKAS)
        }
        return LpNodeOutcome(false, null)
    }
    if (session.decisionLevel == 0) recordRootQueryBound(relaxation, result)
    sink.lp.observeLuFill(result.luMaxFill, result.luMaxDensity, result.luMaxDim)
    // The scoped owner carries appended-row bases itself; the hint is only for external fresh solves.
    var optimalBasis: Basis? = result.basis
    // Row projections exist only as exact certificates.
    val rowMeter = if (!numericalDeductions && problem.numRealVars > 0 &&
        (problem.numIntVars > 0 || problem.numBoolVars > 0)
    ) MixedCertificateMeter(cancellation) else null
    val canPrune = bound.isFinite()
    val canPropagate = objectiveVar >= 0 && objectiveAscending
    val objectiveCeiling = if (canPrune) null else singleObjectiveCeiling(relaxation, cancellation)
    val canFix = canPrune || objectiveCeiling != null
    if (!canFix && !canPropagate) {
        if (rowMeter != null && applyMixedRowBounds(relaxation, session, sink, learn, cancellation, rowMeter)) {
            return LpNodeOutcome(true, null, kind = LpPruneKind.ROWS)
        }
        if (cancellation.pollStop()) return LpNodeOutcome(false, optimalBasis)
        val constant = cutPool.constantContradiction()
        if (constant == null) {
            hints?.recordPoint(this, relaxation, result)
            if (session.decisionLevel == 0 && result.optimal && optimalBasis != null) {
                recordSettledRetainedRoot(session, model, bound, objectiveVar, objectiveAscending)
            }
            return LpNodeOutcome(false, optimalBasis)
        }
        val outcome = solveSelectedCuts(
            session, LpCutOutcome.Solved(relaxation, result), listOf(constant), cancellation, sink, learn,
        )
        if (cancellation.pollStop()) return LpNodeOutcome(false, null)
        return when (outcome) {
            is LpCutOutcome.Pruned -> {
                hints?.recordInfeasible()
                LpNodeOutcome(true, null, outcome.explanation, kind = LpPruneKind.CUT_FARKAS)
            }
            is LpCutOutcome.Solved -> {
                hints?.recordPoint(this, outcome.relaxation, outcome.result)
                LpNodeOutcome(false, outcome.result.basis)
            }
        }
    }
    // After the pooled cuts, a shallow node separates further: global cuts persist into the pool for
    // descendants; node-local cuts keep their source proof and follow the owner's row trail.
    val cutOutcome = foldSelectedCuts(session, relaxation, result, cancellation, sink, learn)
    if (cutOutcome is LpCutOutcome.Pruned) {
        hints?.recordInfeasible()
        return LpNodeOutcome(true, null, cutOutcome.explanation, kind = LpPruneKind.CUT_FARKAS)
    }
    val cutSolved = cutOutcome as LpCutOutcome.Solved
    if (cancellation.pollStop()) return LpNodeOutcome(false, null)
    var boundRel = cutSolved.relaxation
    var boundRes = cutSolved.result
    val cutCancellation = if (cutsAllowed && session.decisionLevel in 1..params.lpPlan.cutSearchMaxDepth &&
        lpSeparators.isNotEmpty()
    ) {
        cancellation or ExecutionControl { lpWorkAllowanceSpent() }
    } else {
        null
    }
    if (cutCancellation != null && cutSeparationSupported(boundRel, cutCancellation, root = false)) {
        val localCuts = ArrayList<SourceCut>()
        var rounds = 0
        while (rounds++ < SEARCH_CUT_ROUNDS && !cutCancellation.pollStop()) {
            val ctx = CutContext(
                problem, boundRel, boundRes.primal, session, cutCancellation, ::noteNodeOverhead,
                solveContext.feasibilityTolerance,
            )
            val fresh = ArrayList<Cut>()
            for (i in lpSeparators.indices) {
                if (cutCancellation()) break
                if (!lpSeparatorGate.shouldRun(i)) {
                    sink.lp.cutLifecycle.event(lpSeparators[i].family, "APPLICABILITY", "GATED")
                    continue
                }
                val produced = constructCuts(lpSeparators[i], ctx)
                lpSeparatorGate.record(i, produced.isNotEmpty())
                fresh.addAll(produced)
            }
            sink.lp.observeCutAccounting(fresh.size, 0, 0)
            if (fresh.isEmpty() || cutCancellation()) break
            recordSearchCuts(fresh, boundRes.primal, boundRel, session)
            for (c in fresh) {
                if (!c.global && c.family != CutFamily.SCHEDULING_COMPLETION) {
                    SourceCut.fromCut(c, boundRel).orNull()?.let(localCuts::add)
                }
            }
            val selectedCuts = cutPool.select(
                boundRes.primal,
                objectiveCoefficients(boundRel.model),
                cutPool.maxCuts,
            ) + localCuts.mapNotNull { source -> boundRel.sourceMap?.let { source.toCut(it).orNull() } }
            val previous = LpCutOutcome.Solved(boundRel, boundRes)
            val outcome = solveSelectedCuts(session, previous, selectedCuts, cutCancellation, sink, learn)
            when (outcome) {
                is LpCutOutcome.Pruned -> {
                    hints?.recordInfeasible()
                    return LpNodeOutcome(true, null, outcome.explanation, kind = LpPruneKind.CUT_FARKAS)
                }
                is LpCutOutcome.Solved -> {
                    if (outcome.relaxation.model === boundRel.model) break
                    boundRel = outcome.relaxation
                    boundRes = outcome.result
                }
            }
        }
    }
    // One certificate backs the prune bound, the objective-bound reason and reduced-cost fixing. A null
    // exact certificate sends each to its sound certificate-less path.
    if (cancellation.pollStop()) return LpNodeOutcome(false, null)
    hints?.recordPoint(this, boundRel, boundRes)
    if (cancellation.pollStop()) return LpNodeOutcome(false, null)
    activateCutAttribution(boundRel)
    val additionalCertificates = ArrayList<LpDeductionCertificate>(2)
    val nodeView = if (numericalDeductions) FloatNodeView(boundRel.model) else null
    val numerical = nodeView?.let {
        FloatDeductionCertificate.of(
            boundRel.model, boundRes.duals, sink.lp.certificationObserver(LpRoute.NODE), it,
            feasibilityTolerance = solveContext.feasibilityTolerance,
        )
    }
    numerical?.let { hints?.recordNumericalObjectiveBound(boundRel, it.lowerBound) }
    val cert = if (numericalDeductions) {
        // The objective box and half the LP duals fix columns the LP duals leave free, as the exact alternatives do.
        if (canFix) for (share in doubleArrayOf(0.0, 0.5)) {
            val duals = DoubleArray(boundRes.duals.size) { boundRes.duals[it] * share }
            val node = checkNotNull(nodeView)
            FloatDeductionCertificate.of(
                boundRel.model, duals, node = node, feasibilityTolerance = solveContext.feasibilityTolerance,
            )
                ?.let(additionalCertificates::add)
        }
        numerical
    } else if ((learn && canPropagate) || canFix) {
        val observer = sink.lp.certificationObserver(LpRoute.NODE)
        val componentObserver = object : LpCertificationObserver by observer {
            override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
                observer.observe(certifier, success, cost)
                if (cost is LpCertifierCost.Metered) noteNodeOverhead(cost.work)
            }
        }
        val component = (simplex as? ComponentLpSolverCapability)?.nodeDeductions(
            boundRes.duals, componentObserver, solveContext.certificationPolicy, cancellation,
            withAlternatives = canFix, sharedMeter = rowMeter,
        )?.takeIf { it.primary.belongsTo(boundRel.model) }
        if (component != null) additionalCertificates.addAll(component.alternatives)
        solveContext.certificationPolicy.acceptNullable(
            LpCertifier.INTEGER,
            component?.primary ?: nodeDualCertificate(
                boundRel.model, boundRes.duals, cancellation, sink.lp.certificationObserver(LpRoute.NODE),
                eliminateContinuousObjective = !canPrune && objectiveCeiling != null,
                onAdditionalCertificate = if (canFix) {
                    { additionalCertificates.add(it) }
                } else null,
                sharedMeter = rowMeter,
                preferredColumns = if (rowMeter != null && canFix && session.decisionLevel > 0) {
                    narrowedRowColumns(boundRel, session, cancellation)
                } else null,
            ),
        ).also {
            sink.lp.observeCertification(
                certified = it != null,
                continuousDecline = it == null && boundRel.model.hasContinuous,
                numericDecline = it == null && !boundRel.model.hasContinuous,
                rationalFallback = it?.usesRationalArithmetic() == true,
                rows = boundRel.model.m,
            )
        }
    } else {
        null
    }
    observeCutUse(boundRel, cert, "BINDING_CERTIFICATE")
    if (cancellation.pollStop()) return LpNodeOutcome(false, null)
    val full: BigFraction
    val sourceRange: LongRange?
    if (numericalDeductions) {
        if (numerical == null) {
            return LpNodeOutcome(false, optimalBasis)
        }
        if (canPrune) {
            numericalPruneBound(numerical, boundRel.objectiveConstant, bound)?.let { pruneBound ->
                recordPruneBound(pruneBound)
                observeCutUse(boundRel, numerical, "BOUND_PRUNE")
                sink.lp.observePrune()
                LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
                return boundPrune(boundRel, numerical, session, sink, learn)
            }
        }
        sourceRange = if (canPropagate) sourceObjectiveRange(boundRel) else null
        full = checkNotNull(BigFraction.ofDouble(numerical.roundedLowerBound)) +
            BigFraction.ofLong(boundRel.objectiveConstant)
    } else {
        val rationalCutoff = if (canPrune &&
            (cert?.let { permitsIntegralObjectiveCutoff(it) } == true || !boundRel.model.hasIntegralObjective())
        ) {
            BigFraction.ofDouble(bound.nextUp())
        } else {
            null
        }
        if (rationalCutoff != null && cert != null) {
            val lower = cert.exactObjectiveBound()
            val words = (maxOf(Long.SIZE_BITS, exactBits(listOf(lower, rationalCutoff))) + 63L) / 64L
            noteNodeOverhead(4L * words * words)
            val certFull = lower + BigFraction.ofLong(boundRel.objectiveConstant)
            val integralCutoff = if (permitsIntegralObjectiveCutoff(cert)) {
                enclosingCutoff(bound)?.ceilLongOrNull()
            } else {
                null
            }
            if ((integralCutoff != null && certFull.ceilLongOrNull()?.let { it >= integralCutoff } == true) ||
                certFull >= rationalCutoff
            ) {
                recordPruneBound(certFull.floorDouble())
                sink.lp.observePrune()
                observeCutUse(boundRel, cert, "BOUND_PRUNE")
                LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
                return boundPrune(boundRel, cert, session, sink, learn)
            }
        }
        // Neither the float safe bound nor the integer-multiplier bound dominates, so take the tighter.
        val lower = certifiedTightObjectiveLowerBound(
            boundRel.model.alsoCharged(this),
            boundRes.duals,
            cert,
            sink.lp.certificationObserver(LpRoute.NODE),
            solveContext.certificationPolicy,
        )
        if (lower == null) {
            val prune = rowMeter != null &&
                applyMixedRowBounds(boundRel, session, sink, learn, cancellation, rowMeter, relaxer) {
                    optimalBasis =
                        null
                }
            return LpNodeOutcome(prune, if (prune) null else optimalBasis)
        }
        full = checkNotNull(BigFraction.ofDouble(lower)) + BigFraction.ofLong(boundRel.objectiveConstant)
        sourceRange = sourceObjectiveRange(boundRel)
        val cutoff = if (canPrune) sourceObjectiveCutoff(boundRel, bound, sourceRange) else null
        if (cutoff != null && full >= cutoff) {
            recordPruneBound(full.floorDouble())
            observeAcceptedCutBoundUse(boundRel, cert, boundRes.duals, cutoff, "BOUND_PRUNE")
            sink.lp.observePrune()
            LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
            return boundPrune(boundRel, cert, session, sink, learn)
        }
    }
    // With learning, propagate the exact certified bound, the only one the reduced-cost reason proves;
    // otherwise tighten reason-less to the ceiling of the combined bound.
    if (canPropagate && sourceRange != null) {
        val exactFloor = if (learn && cert != null) {
            cert.objectiveBoundCeil(boundRel.objectiveConstant)
        } else {
            null
        }
        val sourceLower = exactFloor?.let(BigFraction::ofLong) ?: full
        val lpFloor = boundRel.objectiveVariableLowerBound(objectiveVar, sourceLower)
        // Round up to the residue `v ≡ r mod g` of the objective's defining equality. The reduced-cost
        // reason lacks the modular premise, so a strict lift is imposed reason-less.
        val mod = objectiveModulus?.takeIf { it.first == objectiveVar }
        val rounded = if (lpFloor != null && mod != null) {
            roundUpToResidue(lpFloor, mod.second, mod.third) ?: lpFloor
        } else {
            lpFloor
        }
        if (rounded != null) {
            val reason = if (learn && cert != null && exactFloor != null && rounded == lpFloor) {
                LpExplanation.objectiveBoundReason(boundRel, cert, session, sink.lp.certificationObserver(LpRoute.NODE))
                    .also { sink.observeReason("OBJECTIVE", it != null) }
            } else {
                null
            }
            val previousLower = session.intDomain(objectiveVar).min
            val res = if (reason != null) {
                session.implyIntAtLeastWithReason(objectiveVar, rounded, reason)
            } else {
                session.implyIntAtLeast(objectiveVar, rounded)
            }
            if (rounded > previousLower) {
                observeAcceptedCutBoundUse(boundRel, cert, boundRes.duals, sourceLower, "OBJECTIVE_PROPAGATION")
            }
            if (res is PropagationResult.Unsat) {
                nodeLearned = res.learnedClause as? LearnedConstraint
                recordPruneBound(Double.POSITIVE_INFINITY)
                sink.lp.observePrune()
                LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
                return LpNodeOutcome(true, null, kind = LpPruneKind.PROPAGATION)
            }
        }
    }
    // Fixings read the incumbent's own cutoff even when the prune reads a lower one, so they hold for every
    // improving point and never carry an optimality gap into retained root facts.
    val fixingBound = fixingCutoff.takeUnless { it.isNaN() || !canPrune || it < bound } ?: bound
    if (canFix && cert != null &&
        !cancellation.pollStop() &&
        observeNodeFixing(sink, LpSolvePhase.NODE_PRIMARY_FIXING) {
            applySparseReducedCostFixing(boundRel, cert, session, fixingBound, sink, objectiveVar,
                objectiveAscending, learn, cancellation, objectiveCeiling)
        }
    ) {
        recordPruneBound(fixingBound)
        return LpNodeOutcome(true, null, kind = LpPruneKind.FIXING)
    }
    if (canFix && cert != null) for ((index, candidate) in additionalCertificates.withIndex()) {
        if (cancellation.pollStop()) return LpNodeOutcome(false, optimalBasis)
        val additional = solveContext.certificationPolicy.acceptNullable(LpCertifier.INTEGER, candidate) ?: continue
        val phase = if (index == 0) LpSolvePhase.NODE_SECONDARY_FIXING else LpSolvePhase.NODE_TERTIARY_FIXING
        if (observeNodeFixing(sink, phase) {
                applySparseReducedCostFixing(boundRel, additional, session, fixingBound, sink, objectiveVar,
                    objectiveAscending, learn, cancellation, objectiveCeiling)
            }) {
            recordPruneBound(fixingBound)
            return LpNodeOutcome(true, null, kind = LpPruneKind.FIXING)
        }
    }
    if (rowMeter != null &&
        applyMixedRowBounds(boundRel, session, sink, learn, cancellation, rowMeter, relaxer) { optimalBasis = null }
    ) {
        return LpNodeOutcome(true, null, kind = LpPruneKind.ROWS)
    }
    if (session.decisionLevel == 0 && boundRes.optimal && optimalBasis != null) {
        recordSettledRetainedRoot(session, boundRel.model, bound, objectiveVar, objectiveAscending)
    }
    return LpNodeOutcome(false, optimalBasis)
}

private fun LpEngine.pruneWithComponentBound(
    relaxation: LpRelaxation,
    solver: LpSolver,
    cutoff: Double,
    sink: SolveStatsSink,
    cancellation: ExecutionControl,
): Boolean {
    val component = solver as? ComponentLpSolverCapability ?: return false
    if (!cutoff.isFinite() || cancellation.pollStop() || numericalDeductions) return false
    noteNodeOverhead(relaxation.model.extent() * LpNodeOverhead.EXACT)
    if (lpWorkAllowanceSpent() || cancellation.pollStop()) return false
    val observer = sink.lp.certificationObserver(LpRoute.NODE)
    val charged = object : LpCertificationObserver by observer {
        override fun observe(certifier: LpCertifier, success: Boolean, cost: LpCertifierCost) {
            observer.observe(certifier, success, cost)
            if (cost is LpCertifierCost.Metered) noteNodeOverhead(cost.work)
        }
    }
    val checked = observeLpClaim(LpClaim.BOUND, charged) {
        component.exactBound(it, solveContext.certificationPolicy)
    } ?: return false
    if (cancellation.pollStop()) return false
    val full = checked.value + BigFraction.ofLong(relaxation.objectiveConstant)
    val threshold = sourceObjectiveCutoff(relaxation, cutoff, sourceObjectiveRange(relaxation)) ?: return false
    if (full < threshold) return false
    recordPruneBound(full.floorDouble())
    sink.lp.observePrune()
    LpClaim.BOUND.consumed(charged)
    return true
}

// Recovery when the relaxation build overflowed on the safe-bound path. Any failure keeps the node.
internal fun LpEngine.sparseCertifiedPrune(
    relaxer: CpToLpRelaxation,
    session: PropagationSession,
    bound: Double,
    sink: SolveStatsSink,
    cancellation: ExecutionControl,
): LpNodeOutcome {
    if (!bound.isFinite()) return LpNodeOutcome(false, null)
    // Cuts are a common overflow source, so recovery uses the cut-free base relaxation.
    val relaxation = nodeRelaxation(relaxer, session) ?: return LpNodeOutcome(false, null)
    if (relaxation.model.n == 0 && relaxation.model.m == 0) return LpNodeOutcome(false, null)
    sink.lp.observeSolve()
    noteNodeOverhead(relaxation.model.extent() * LpNodeOverhead.SETUP)
    if (scopedNodeAllowance() == 0L) return LpNodeOutcome(false, null)
    val recoverySimplex = dualSimplex(
        relaxation.model, cancellation, workLimit = nodeQueryWorkBudget() ?: nodeWorkBudget(),
    )
    val result = try {
        recoverySimplex.solve()
    } finally {
        try {
            observeSolveCost(sink, recoverySimplex)
        } finally {
            recoverySimplex.close()
        }
    }
    if (result == null) return LpNodeOutcome(false, null)
    if (cancellation.pollStop()) return LpNodeOutcome(false, null)
    if (numericalDeductions) {
        val cert = FloatDeductionCertificate.of(
            relaxation.model, result.duals, sink.lp.certificationObserver(LpRoute.NODE),
            feasibilityTolerance = solveContext.feasibilityTolerance,
        ) ?: return LpNodeOutcome(false, null)
        val pruneBound = numericalPruneBound(cert, relaxation.objectiveConstant, bound)
            ?: return LpNodeOutcome(false, null)
        recordPruneBound(pruneBound)
        sink.lp.observePrune()
        LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
        return LpNodeOutcome(true, null, kind = LpPruneKind.BOUND)
    }
    val lb = objectiveLowerBound(
        relaxation.model, result.duals, sink.lp.certificationObserver(LpRoute.NODE), charged = true,
    )
        ?: return LpNodeOutcome(false, null)
    val cutoff = sourceObjectiveCutoff(relaxation, bound) ?: return LpNodeOutcome(false, null)
    val full = checkNotNull(BigFraction.ofDouble(lb)) + BigFraction.ofLong(relaxation.objectiveConstant)
    return if (full >= cutoff) {
        recordPruneBound(full.floorDouble())
        sink.lp.observePrune()
        LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
        LpNodeOutcome(true, null, kind = LpPruneKind.BOUND)
    } else {
        LpNodeOutcome(false, null)
    }
}

// Exact solve for a relaxation with strict rows: prunes on an exact infeasibility verdict or a lower bound
// reaching the cutoff; null defers to the float path.
private fun LpEngine.strictSourcePrune(
    relaxation: LpRelaxation,
    session: PropagationSession,
    bound: Double,
    sink: SolveStatsSink,
    cancellation: ExecutionControl,
    learn: Boolean,
): LpNodeOutcome? {
    val model = relaxation.model
    val exact = model.authoritativeModel() ?: return null
    if (cancellation.pollStop()) return LpNodeOutcome(false, null)
    nodeUsesTrail = true
    if (cpAdapter.currentModel !== model) {
        if (!propagator.install(model, exact)) return null
        cpAdapter.localModel()
    }
    val result = try {
        propagator.solve(cancellation, claim = LpClaim.BOUND)
    } finally {
        sink.lp.observeEngineCost(LpRoute.NODE, propagator.lastMetrics)
        noteSolveOps(propagator.lastMetrics.workOps)
    } ?: return null
    if (cancellation.pollStop()) return LpNodeOutcome(false, null)
    result.witness?.let { witness ->
        checkedLpWitness(model, witness.primal)?.let {
            lpCounterResults.remember(
                model,
                CertifiedLpResult(null, null, it, null, null, false, { null }),
                solveContext.certificationPolicy,
            )
        }
    }
    if (result.verdict == com.eignex.klause.lp.engine.LpVerdict.INFEASIBLE) {
        // Every original row and live bound remains a premise when transformed support is unavailable.
        val conflict = result.rationalConflict
        if (conflict != null && !checkedLpConflict(model, conflict)) return null
        recordPruneBound(Double.POSITIVE_INFINITY)
        sink.lp.observeInfeasiblePrune()
        LpClaim.CONTRADICTION.consumed(sink.lp.certificationObserver(LpRoute.NODE))
        return LpNodeOutcome(
            true,
            null,
            if (learn) {
                LpExplanation.premiseClauseForRows(relaxation, IntArray(model.m) { it }, session)
            } else {
                null
            },
            kind = LpPruneKind.STRICT,
        )
    }
    val lower = result.lowerBound
    val cutoff = if (sourceObjectiveRange(relaxation) != null) enclosingCutoff(bound) else null
    if (lower != null && cutoff != null && lower + BigFraction.ofLong(relaxation.objectiveConstant) >= cutoff) {
        recordPruneBound((lower + BigFraction.ofLong(relaxation.objectiveConstant)).floorDouble())
        sink.lp.observePrune()
        LpClaim.BOUND.consumed(sink.lp.certificationObserver(LpRoute.NODE))
        return LpNodeOutcome(true, null, kind = LpPruneKind.STRICT)
    }
    return null
}

// Charges an exact pass over the model to `engine`: the certificates below work in rationals.
internal fun LpModel.alsoCharged(engine: LpEngine): LpModel =
    also { engine.noteNodeOverhead(extent() * LpNodeOverhead.EXACT) }

internal val LpEngine.numericalDeductions: Boolean get() = solveContext.numericalDeductions

internal fun LpEngine.objectiveLowerBound(
    model: LpModel,
    duals: DoubleArray,
    observer: LpCertificationObserver?,
    charged: Boolean = false,
): Double? = if (numericalDeductions) {
    FloatDeductionCertificate.of(
        model, duals, observer, feasibilityTolerance = solveContext.feasibilityTolerance,
    )?.roundedLowerBound
} else {
    certifiedTightObjectiveLowerBound(
        if (charged) model.alsoCharged(this) else model, duals, observer, solveContext.certificationPolicy,
    )
}

private fun numericalPruneBound(
    cert: FloatDeductionCertificate,
    objectiveConstant: Long,
    bound: Double,
): Double? {
    if (!bound.isFinite()) return null
    if (cert.isIntegralObjective()) {
        val integralBound = cert.objectiveBoundCeil(objectiveConstant)
        val integralCutoff = enclosingIntegralCutoff(bound)
        if (integralBound != null && integralCutoff != null) {
            return if (integralBound >= integralCutoff) lowerBoundAsDouble(integralBound) else null
        }
    }
    val full = numericalSourceLowerBound(cert.lowerBound, objectiveConstant)
    return if (full >= bound.nextUp()) full else null
}

private fun numericalCutoff(bound: Double, integral: Boolean): BigFraction? {
    if (!bound.isFinite()) return null
    return if (integral) enclosingCutoff(bound) else BigFraction.ofDouble(bound.nextUp())
}

internal fun numericalSourceLowerBound(lower: Double, objectiveConstant: Long): Double {
    if (objectiveConstant == 0L) return lower
    val constant = lowerBoundAsDouble(objectiveConstant)
    val sum = lower + constant
    if (!sum.isFinite()) return sum
    if (lower == round(lower) && abs(lower) < MAX_EXACT_INTEGER_DOUBLE &&
        abs(objectiveConstant.toDouble()) < MAX_EXACT_INTEGER_DOUBLE &&
        abs(sum) < MAX_EXACT_INTEGER_DOUBLE
    ) return sum
    return sum - 2 * UNIT_ROUNDOFF * (abs(lower) + abs(constant))
}

// The relaxation bound refutes the node through the held cutoff row only when the certificate itself reaches the value
// the row refutes; a bound that needed an external cutoff or the optimality gap prunes without a reason. The row is a
// root fact, so the clause is the certificate's premises alone, and the objective is integral wherever a row is held,
// so the certificate's bound rounds up.
private fun LpEngine.boundPrune(
    relaxation: LpRelaxation,
    cert: LpDeductionCertificate?,
    session: PropagationSession,
    sink: SolveStatsSink,
    learn: Boolean,
): LpNodeOutcome {
    val held = heldObjectiveCutoff
    if (!learn || held.isNaN()) return LpNodeOutcome(true, null, kind = LpPruneKind.BOUND)
    val observer = sink.lp.certificationObserver(LpRoute.NODE)
    val proved = cert?.objectiveBoundCeil(relaxation.objectiveConstant)
    val reason = when {
        cert == null -> null.also { sink.observeDeduction("BOUND_REASON_UNCERTIFIED") }
        proved == null || proved < held.toLong() -> null.also { sink.observeDeduction("BOUND_REASON_BELOW_ROW") }
        else -> LpExplanation.objectiveBoundReason(relaxation, cert, session, observer)
            .also { sink.observeReason("BOUND", it != null) }
    }
    return LpNodeOutcome(true, null, reason, kind = LpPruneKind.BOUND, restsOnCutoff = true)
}

// An empty numerical ray refutes the node without a combination a learned clause can cite.
internal fun LpEngine.infeasibilityRay(model: LpModel, floatRay: DoubleArray, sink: SolveStatsSink): LongArray? {
    if (numericalDeductions) return numericalRefutationRay(
        model, floatRay, feasibilityTolerance = solveContext.feasibilityTolerance,
    )
    return solveContext.certificationPolicy.acceptNullable(
        LpCertifier.EXACT_FARKAS,
        certifyLpFarkas(model.alsoCharged(this), floatRay, onRoute = {
            sink.lp.observeFarkasRoute(
                it == FarkasRoute.RECONSTRUCTED,
                it == FarkasRoute.EXACT_BASIS,
                it == FarkasRoute.ROUNDED,
                it == FarkasRoute.NONE,
            )
        }, observer = sink.lp.certificationObserver(LpRoute.NODE)),
    )
}

private fun SolveStatsSink.observeDeduction(outcome: String) =
    lp.certificationObserver(LpRoute.NODE).observePhase(LpPhaseMetrics(LpSolvePhase.NODE_DEDUCTION, outcome, 0L))

internal fun SolveStatsSink.observeReason(kind: String, kept: Boolean) =
    observeDeduction("${kind}_REASON_${if (kept) "KEPT" else "WITHHELD"}")

private fun learnedClause(
    relaxation: LpRelaxation,
    ray: LongArray,
    session: PropagationSession,
    sink: SolveStatsSink,
    component: LpComponentRefutation? = null,
): IntArray? {
    val clause = if (component != null) LpExplanation.infeasibilityClause(relaxation, component, session)
    else LpExplanation.infeasibilityClause(relaxation, ray, session)
    sink.observeDeduction(if (clause != null) "FARKAS_CITABLE" else "FARKAS_CLAUSELESS")
    return clause
}

internal fun LpEngine.noteSourceWork(work: CutSourceWork) {
    noteNodeOverhead(work.structural * LpNodeOverhead.BUILD)
    noteNodeOverhead(work.exact * LpNodeOverhead.EXACT)
}
