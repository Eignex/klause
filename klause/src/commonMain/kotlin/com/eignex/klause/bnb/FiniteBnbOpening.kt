package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.importVarBounds
import com.eignex.klause.backtrack.timed
import com.eignex.klause.bnb.FiniteBnbAdapter.OpenOutcome
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bnb.BnbConditionalRows
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpNodeOverhead
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LeafRealSolver
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.SessionDomains
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.leafLinearEncodingProvider
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.selectedEncoderProjections
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCursor
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul

// Attempt to open a `FiniteBnbAdapter` for `problem` + `objective`. Distinguishes proven root
// infeasibility from models whose LP relaxation cannot be emitted.
@Suppress("LongParameterList", "LongMethod", "CyclomaticComplexMethod")
internal fun FiniteBnbAdapter.Companion.opening(
    problem: BakedProblem,
    objective: LinearObjective?,
    params: BacktrackParams,
    lpConfig: LpConfig,
    solveContext: LpSolveContext,
    sink: SolveStatsSink,
    boundSupplier: () -> Double,
    onLocalIncumbent: (Sample, Double) -> Unit,
    onDualBound: (Double) -> Unit,
    stop: ExecutionControl,
    tuning: BnbTuning = BnbTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
    primalTuning: LpPrimalTuning = LpPrimalTuning.DEFAULT,
): WorkCursor<OpenOutcome> = WorkCursor {
    if (params.componentFactory != null ||
        problem.requiresRealCompletionSearch() ||
        problem.statesRealChoices()
    ) {
        return@WorkCursor OpenOutcome.Unsupported
    }
    var resolved: LpPlan? = null
    val planning = sequence<Unit> {
        resolved = with(LpAutoConfig) {
            prepare(problem, lpConfig, params.lpPlan, objective, tuning = lpTuning)
        }
    }
    planning.forEach {
        if (stop()) return@WorkCursor OpenOutcome.Unsupported
        checkpoint(work)
    }
    val plan = checkNotNull(resolved)
    if (!plan.bounding) return@WorkCursor OpenOutcome.Unsupported
    val session = PropagationSession(problem, stop)
    var transferred = false
    try {
        fun decline(outcome: OpenOutcome): OpenOutcome {
            params.variableSelector.onSessionCreated(session)
            return outcome
        }
        if (session.isUnsatAtRoot || session.seed(params.assumptions) is PropagationResult.Unsat) {
            return@WorkCursor decline(OpenOutcome.Infeasible)
        }
        checkpoint(work)
        val rootCpLevel = session.decisionLevel
        val hasAssumptions = !params.assumptions.isEmpty || !params.assumptions.deductions.isEmpty
        val lastPublishedLo = LongArray(problem.numIntVars) { problem.rootIntDomain(it).min }
        val lastPublishedHi = LongArray(problem.numIntVars) { problem.rootIntDomain(it).max }
        var rootUnsat = false
        val peerDeductions = importGlobalVarBounds(
            problem, session, params, lastPublishedLo, lastPublishedHi,
        ) {
            rootUnsat = true
        }
        if (rootUnsat || session.fixpointCancelled || stop()) {
            val ext = if (!stop()) boundSupplier() else Double.POSITIVE_INFINITY
            return@WorkCursor decline(
                if (rootUnsat && ext.isFinite()) OpenOutcome.ExhaustedByExternalCutoff(ext)
                else OpenOutcome.Infeasible,
            )
        }
        if (!hasAssumptions && session.decisionLevel == 0) {
            publishGlobalVarBounds(problem, session, params, lastPublishedLo, lastPublishedHi)
        }
        checkpoint(work)
        val relaxer = CpToLpRelaxation(
            problem = problem,
            objective = objective,
            elementHull = plan.element,
            tableHull = plan.table,
            cumulative = plan.cumulative,
            diffn = plan.diffn,
            cumulativeTimeIndexed = plan.cumulativeTimeIndexed,
            nValueHull = plan.nValue,
            mddHull = plan.mdd,
            gccCountHull = plan.gccCount,
            circuitArcs = plan.circuit,
            realResidual = plan.realResidual,
            linMaxTightFace = plan.linMaxTightFace,
            productMcCormick = plan.productMcCormick,
            booleanRlt = plan.booleanRlt,
            coveredFactors = problem.factors.indices.filter { id ->
                (problem.factors[id] as? Linear)?.let(BnbConditionalRows::isConditional) == true
            }.toIntArray(),
            lpTuning = lpTuning,
        )
        checkpoint(work)
        var built: LpRelaxation? = null
        var charged = 0L
        val assembly = relaxer.prepareBuild(SessionDomains(session), stop, onWork = { units ->
            charged = saturatedAdd(charged, saturatedMul(units, LpNodeOverhead.BUILD))
        }) { built = it }
        while (true) {
            val more = try {
                assembly.hasNext()
            } catch (_: Throwable) {
                return@WorkCursor OpenOutcome.Unsupported
            }
            checkpoint(charged)
            if (!more) break
            assembly.next()
        }
        val relaxation = checkNotNull(built)
        if (relaxation.model.n == 0 || relaxation.model.m == 0) {
            return@WorkCursor OpenOutcome.Unsupported
        }
        val exactModel = relaxation.model.authoritativeModel()
            ?: return@WorkCursor OpenOutcome.Unsupported
        checkpoint(work)
        val conditionalRows = BnbConditionalRows.of(problem, relaxation, stop)
            ?: return@WorkCursor OpenOutcome.Unsupported
        checkpoint(work)
        val pricing = LpPricingOptions()
        val driver = BnbNodeLpDriver.open(exactModel, solveContext, stop, tuning, pricing)
        val createLeafSolver: (() -> LeafRealSolver)? = if (problem.numRealVars > 0) {
            {
                LeafRealSolver(
                    problem,
                    objective,
                    sink.lp,
                    solveContext,
                    pricing,
                    encodingProvider = problem.selectedEncoderProjections().leafLinearEncodingProvider(),
                )
            }
        } else null
        val adapter = FiniteBnbAdapter(
            problem = problem,
            objective = objective,
            params = params,
            plan = plan,
            lpConfig = lpConfig,
            solveContext = solveContext,
            sink = sink,
            session = session,
            rootCpLevel = rootCpLevel,
            relaxation = relaxation,
            driver = driver,
            createLeafRealSolver = createLeafSolver,
            conditionalRows = conditionalRows,
            boundSupplier = boundSupplier,
            onLocalIncumbent = onLocalIncumbent,
            onDualBound = onDualBound,
            tuning = tuning,
            lpTuning = lpTuning,
            primalTuning = primalTuning,
            lastPublishedLo = lastPublishedLo,
            lastPublishedHi = lastPublishedHi,
            initialPeerDeductions = peerDeductions,
        )
        params.variableSelector.onSessionCreated(session)
        adapter.exchangeCuts(stop)
        adapter.primal.pollPooledIncumbent()
        transferred = true
        return@WorkCursor OpenOutcome.Ready(adapter)
    } finally {
        if (!transferred) session.releaseRetainedState()
    }
}

internal fun importGlobalVarBounds(
    problem: BakedProblem,
    session: PropagationSession,
    params: BacktrackParams,
    lastPublishedLo: LongArray,
    lastPublishedHi: LongArray,
    onUnsat: () -> Unit,
): Boolean {
    if (session.fixpointCancelled) return false
    var tightened = false
    params.timed(SharingChannel.Bounds) {
        params.importVarBounds(session, problem.numIntVars) { v, lower, bound, result ->
            if (lower) lastPublishedLo[v] = maxOf(lastPublishedLo[v], bound)
            else lastPublishedHi[v] = minOf(lastPublishedHi[v], bound)
            tightened = true
            if (result is PropagationResult.Unsat) onUnsat()
            result !is PropagationResult.Unsat && !session.fixpointCancelled
        }
    }
    return tightened
}

internal fun publishGlobalVarBounds(
    problem: BakedProblem,
    session: PropagationSession,
    params: BacktrackParams,
    lastPublishedLo: LongArray,
    lastPublishedHi: LongArray,
) {
    val sink = params.globalVarBoundSink ?: return
    if (session.decisionLevel != 0) return
    params.timed(SharingChannel.Bounds) {
        for (v in 0 until problem.numIntVars) {
            val d = session.intDomain(v)
            if (d.min > lastPublishedLo[v] || d.max < lastPublishedHi[v]) {
                lastPublishedLo[v] = maxOf(lastPublishedLo[v], d.min)
                lastPublishedHi[v] = minOf(lastPublishedHi[v], d.max)
                sink(v, d.min, d.max)
            }
        }
    }
}
