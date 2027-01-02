package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.backtrack.BacktrackCompletion
import com.eignex.klause.backtrack.BacktrackCompletionRequest
import com.eignex.klause.backtrack.BacktrackLeafRequest
import com.eignex.klause.backtrack.BacktrackRealLeaf
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.backtrack.ClausePrimalEliminator
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.RealLeafCompletion
import com.eignex.klause.lp.ResidualRealCompletion
import com.eignex.klause.lp.backtrack.LpBacktrackRelaxationProvider
import com.eignex.klause.lp.certificationObserver
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.FarkasRoute
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpCounterResults
import com.eignex.klause.lp.engine.LpDeductionCertificate
import com.eignex.klause.lp.engine.LpExactSupport
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpSolveSession
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.acceptNullable
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.certifiedTightObjectiveLowerBound
import com.eignex.klause.lp.engine.certifyLpFarkas
import com.eignex.klause.lp.engine.checkedLpConflict
import com.eignex.klause.lp.engine.checkedLpWitness
import com.eignex.klause.lp.engine.integerFarkasRay
import com.eignex.klause.lp.engine.nodeDualCertificate
import com.eignex.klause.lp.engine.solve
import com.eignex.klause.lp.engine.solvePartialConflict
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.primal.snapshotDiscreteAssignment
import com.eignex.klause.lp.relaxation.LeafRealResult
import com.eignex.klause.lp.relaxation.LpExplanation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.floatReals
import com.eignex.klause.lp.relaxation.leafPoint
import com.eignex.klause.lp.relaxation.observeConsumption
import com.eignex.klause.lp.relaxation.openLeafInteriorPoint
import com.eignex.klause.lp.relaxation.solvePreparedLeaf
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.floatingOptimumAcceptance
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.floorDouble
import com.eignex.klause.util.work.WorkCursor
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntHashSet
import com.eignex.util.numbers.BigFraction

/** Construct a [BacktrackSolver] equipped with exact LP relaxation and continuous leaf completion. */
fun BacktrackSolver.Companion.withExactLp(problem: BakedProblem): BacktrackSolver = BacktrackSolver(
    problem,
    relaxation = exactLpBacktrackRelaxationProvider(LpSolveContext.Production),
)

@InternalKlauseApi
fun BacktrackSolver.Companion.withLp(
    problem: BakedProblem,
    solveContext: LpSolveContext,
    nativeProjection: PropagationProblem? = null,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
    clauseEliminator: ClausePrimalEliminator? = null,
    realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
): BacktrackSolver = BacktrackSolver(
    problem,
    nativeProjection = nativeProjection,
    tuning = tuning,
    relaxation = exactLpBacktrackRelaxationProvider(solveContext, lpTuning, realArithmetic),
    clauseEliminator = clauseEliminator,
)

@InternalKlauseApi
fun exactLpBacktrackRelaxationProvider(
    solveContext: LpSolveContext,
    lpTuning: LpTuning = LpTuning.DEFAULT,
    realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
): LpBacktrackRelaxationProvider = LpBacktrackRelaxationProvider(
    solveContext = solveContext,
    lpTuning = lpTuning,
    exact = ExactLpBacktrackSupport(solveContext, realArithmetic),
)

private class ExactLpBacktrackSupport(
    private val solveContext: LpSolveContext,
    private val realArithmetic: (ExecutionControl) -> ExactRationalArithmetic,
) : LpBacktrackExactSupport {
    override fun createCertifier(): LpExactCertifier = ExactLpCertifier(solveContext)

    override fun openCompletion(request: BacktrackCompletionRequest, lpTuning: LpTuning): BacktrackCompletion =
        ResidualRealCompletion(request, solveContext, lpTuning, realArithmetic)

    override fun openRealLeaf(request: BacktrackLeafRequest): BacktrackRealLeaf =
        RealLeafCompletion(request, solveContext, realArithmetic)
}

@InternalKlauseApi
class ExactLpCertifier(val solveContext: LpSolveContext) : LpExactCertifier {
    internal val lpCounterResults = LpCounterResults()
    private var leafSolver: LpSolveSession? = null

    internal fun leafSession(pricingOptions: LpPricingOptions): LpSolveSession =
        leafSolver ?: LpSolveSession(solveContext, pricingOptions).also { leafSolver = it }

    override fun hasCounterWitness(model: LpModel): Boolean =
        lpCounterResults.read(model, solveContext.certificationPolicy)?.witness != null

    override fun strictSourcePrune(
        engine: LpEngine,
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
        engine.nodeUsesTrail = true
        if (engine.cpAdapter.currentModel !== model) {
            if (!engine.propagator.install(model, exact)) return null
            engine.cpAdapter.localModel()
        }
        val result = try {
            engine.propagator.solve(cancellation, claim = LpClaim.BOUND)
        } finally {
            engine.observeNodeCost(sink, engine.propagator.lastMetrics)
        } ?: return null
        if (cancellation.pollStop()) return LpNodeOutcome(false, null)
        result.witness?.let { witness ->
            checkedLpWitness(model, witness.primal)?.let {
                lpCounterResults.remember(
                    model,
                    CertifiedLpResult(null, null, it),
                    solveContext.certificationPolicy,
                )
            }
        }
        if (result.verdict == LpVerdict.INFEASIBLE) {
            val conflict = result.rationalConflict
            if (conflict != null && !checkedLpConflict(model, conflict)) return null
            engine.recordPruneBound(Double.POSITIVE_INFINITY)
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
        val cutoff = if (engine.sourceObjectiveRange(relaxation) != null) enclosingCutoff(bound) else null
        if (lower != null && cutoff != null && lower + BigFraction.ofLong(relaxation.objectiveConstant) >= cutoff) {
            engine.recordPruneBound((lower + BigFraction.ofLong(relaxation.objectiveConstant)).floorDouble())
            sink.observeBoundPrune()
            return LpNodeOutcome(true, null, kind = LpPruneKind.STRICT)
        }
        return null
    }

    override fun nodeDualCertificate(
        model: LpModel,
        duals: DoubleArray,
        cancellation: ExecutionControl,
        eliminateContinuousObjective: Boolean,
        requireIntegerPrimary: Boolean,
        additionalOut: MutableList<LpDeductionCertificate>?,
        sink: SolveStatsSink,
    ): LpDeductionCertificate? = solveContext.certificationPolicy.acceptNullable(
        LpCertifier.INTEGER,
        nodeDualCertificate(
            model, duals, cancellation, sink.lp.certificationObserver(LpRoute.NODE),
            eliminateContinuousObjective = eliminateContinuousObjective,
            onAdditionalCertificate = additionalOut?.let { out -> { out.add(it) } },
            requireIntegerPrimary = requireIntegerPrimary, tuning = solveContext.tuning,
        ),
    ).also {
        sink.lp.observeCertification(
            certified = it != null,
            continuousDecline = it == null && model.hasContinuous,
            numericDecline = it == null && !model.hasContinuous,
            rationalFallback = it?.usesRationalArithmetic() == true,
            rows = model.m,
        )
    }

    override fun acceptAdditionalCertificate(candidate: LpDeductionCertificate): LpDeductionCertificate? =
        solveContext.certificationPolicy.acceptNullable(LpCertifier.INTEGER, candidate)

    override fun tightObjectiveLowerBound(
        model: LpModel,
        duals: DoubleArray,
        cert: LpDeductionCertificate?,
        sink: SolveStatsSink,
        route: LpRoute,
    ): Double? {
        val observer = sink.lp.certificationObserver(route)
        return if (cert != null) {
            certifiedTightObjectiveLowerBound(model, duals, cert, observer, solveContext.certificationPolicy)
        } else {
            certifiedTightObjectiveLowerBound(model, duals, observer, solveContext.certificationPolicy)
        }
    }

    override fun certifyFarkas(
        engine: LpEngine,
        model: LpModel,
        floatRay: DoubleArray,
        sink: SolveStatsSink,
    ): LongArray? = solveContext.certificationPolicy.acceptNullable(
        LpCertifier.EXACT_FARKAS,
        certifyLpFarkas(
            model.alsoCharged(engine),
            floatRay,
            onRoute = {
                sink.lp.observeFarkasRoute(
                    it == FarkasRoute.RECONSTRUCTED,
                    it == FarkasRoute.ROUNDED,
                    it == FarkasRoute.NONE,
                )
            },
            observer = sink.lp.certificationObserver(LpRoute.NODE),
            tuning = solveContext.tuning,
        ),
    )

    override fun certifyRootFarkas(
        model: LpModel,
        floatRay: DoubleArray,
        sink: SolveStatsSink,
    ): Boolean = solveContext.certificationPolicy.acceptNullable(
        LpCertifier.EXACT_FARKAS,
        integerFarkasRay(
            model,
            floatRay,
            scaleBits = solveContext.tuning.defaultDualScaleBits,
            observer = sink.lp.certificationObserver(LpRoute.ROOT),
            tuning = solveContext.tuning,
        ),
    ) != null

    override fun releasePersistentSolvers() {
        leafSolver?.releaseSolvers()
    }

    override fun close() {
        leafSolver?.close()
        leafSolver = null
    }
}

// Exact residual verdict at a full-assignment leaf. An infeasible leaf pools a theory lemma over the
// activating literals. FEASIBLE and ATTAINED_OPTIMUM reals complete the assignment exactly;
// TOLERANCE_OPTIMUM reals are the float optimum toleranceCheck accepted.
@InternalKlauseApi
fun LpEngine.leafCertify(
    session: PropagationSession,
    toleranceCheck: ((Sample) -> Boolean)? = null,
): LeafRealResult =
    openLeafCertify(session, toleranceCheck, snapshotDiscreteAssignment(session, problem)).complete()

internal fun LpEngine.openLeafCertify(
    session: PropagationSession,
    toleranceCheck: ((Sample) -> Boolean)?,
    discrete: Sample,
): WorkCursor<LeafRealResult> = WorkCursor {
    requireOpen()
    clearBackjump()
    val certifier = exactCertifier as? ExactLpCertifier
        ?: return@WorkCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    val relaxation = leafRelaxation(session)
        ?: return@WorkCursor LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
    val baseSample = discrete.copy(reals = DoubleArray(problem.numRealVars))
    solvePreparedLeaf(
        certifier.leafSession(pricingOptions), relaxation, problem, objective, baseSample, params.cancellation,
        toleranceCheck, sink.lp, counterResults = certifier.lpCounterResults,
    ) { certified, refused, polished ->
        certified.float?.let { sink.lp.observeComponentSplit(it.blocks) }
        polished ?: when (certified.verdict) {
            LpVerdict.TOLERANCE_OPTIMUM, LpVerdict.FEASIBLE, LpVerdict.ATTAINED_OPTIMUM, LpVerdict.UNBOUNDED ->
                relaxation.leafPoint(certified, problem, objective, discrete)

            LpVerdict.INFEASIBLE -> {
                val floatInfeasibility = certified.floatInfeasibility
                val clause = if (floatInfeasibility != null) {
                    floatInfeasibility.takeIf { it.isNotEmpty() }
                        ?.let { LpExplanation.infeasibilityClause(relaxation, it, session, numericalMode = true) }
                } else {
                    certified.farkasRay
                        ?.let { LpExplanation.infeasibilityClause(relaxation, it, session) }
                        ?: certified.infeasibleRows?.let {
                            LpExplanation.premiseClauseForRows(relaxation, it, session)
                        } ?: activePremiseClause(relaxation, session)
                }
                if (clause != null) addNogood(clause)
                LeafRealResult(LpVerdict.INFEASIBLE, emptyDoubleArray())
            }

            LpVerdict.INDETERMINATE, LpVerdict.CERTIFIED_BOUND -> {
                val interior = (toleranceCheck as? FiniteSourceAcceptance)?.leafInteriorModel
                val point = if (refused && interior != null && certifier.solveContext.numericalDeductions &&
                    !params.cancellation()
                ) {
                    await(openLeafInteriorPoint(
                        interior, baseSample, toleranceCheck,
                        params.cancellation, certifier.solveContext, pricingOptions, sink.lp,
                        onSetupWork = ::noteNodeOverhead,
                    ))
                } else null
                if (point == null) LeafRealResult(LpVerdict.INDETERMINATE, emptyDoubleArray())
                else LeafRealResult(LpVerdict.FEASIBLE, point, toleranceCompletion = true)
            }
        }
    }.also { it.observeConsumption(sink.lp) }
}

// A refusal starts no exact work.
internal fun LpEngine.openLeafFloatCompletion(
    session: PropagationSession,
    toleranceCheck: (Sample) -> Boolean,
    discrete: Sample,
): WorkCursor<Sample?> = WorkCursor {
    requireOpen()
    val certifier = exactCertifier as? ExactLpCertifier ?: return@WorkCursor null
    val check = toleranceCheck.floatingOptimumAcceptance() ?: return@WorkCursor null
    val relaxation = leafRelaxation(session) ?: return@WorkCursor null
    val float = await(certifier.leafSession(pricingOptions).openSolveFloat(
        relaxation.model,
        params.cancellation,
        sink.lp.certificationObserver(LpRoute.STANDALONE),
        { result -> check(discrete.copy(reals = relaxation.floatReals(result.primal, problem))) },
    )) ?: return@WorkCursor null
    sink.lp.observeComponentSplit(float.blocks)
    discrete.copy(reals = relaxation.floatReals(float.primal, problem))
}

private fun activePremiseClause(relaxation: LpRelaxation, session: PropagationSession): IntArray? {
    val lits = IntArrayList()
    val seen = IntHashSet()
    val rows = IntArray(relaxation.model.m) { it }
    return if (LpExplanation.addRowPremiseLits(lits, seen, relaxation, rows, session) && lits.size > 0) {
        lits.toIntArray()
    } else null
}

@InternalKlauseApi
fun LpPropagator.explainConflict(support: LpExactSupport?, context: SearchContext): SearchExplanation? {
    val current = state ?: return null
    if (support == null || support.state !== current || proofContext !== context || context.cancelled()) return null
    val leaves = ArrayList<SearchAtomPremise>()
    for ((row, metadata) in support.rows) {
        if (row !in 0 until current.model.m || current.model.row(row) != metadata ||
            !current.rows.row(row).active
        ) return null
        if (!metadata.global) leaves += premisesOf(metadata.premises)
    }
    for (cited in support.sides) {
        if (cited.column !in 0 until current.model.numVars) return null
        val active = current.activeSide(cited.column, cited.upper) ?: return null
        if (active.side != cited.side || active.witness != cited.witness) return null
        leaves += if (active.witness < 0L) SearchAtomPremise.All(emptyList()) else boundPremise(active.witness)
        cited.side.premises?.let { leaves += premisesOf(it) }
    }
    return context.explainAtoms(SearchAtomPremise.All(leaves))
}

@InternalKlauseApi
fun LpPropagator.solve(
    token: ExecutionControl = cancellation,
    claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
    boundTarget: BigFraction? = null,
    strictMarginColumn: Int = -1,
    allowBoundReconstruction: Boolean = true,
    continuationLimits: ExactContinuationLimits =
        (solveContext as? LpSolveContext)?.continuationLimits ?: ExactContinuationLimits(),
): CertifiedLpResult? = solveOwnedExact {
    it.solve(
        token = if (token === cancellation) cancellation else cancellation or token,
        continuationLimits = continuationLimits,
        observer = certificationObserver as? LpCertificationObserver,
        claim = claim,
        boundTarget = boundTarget,
        strictMarginColumn = strictMarginColumn,
        allowBoundReconstruction = allowBoundReconstruction,
    )
}

@InternalKlauseApi
fun LpPropagator.solvePartialConflict(
    token: ExecutionControl = cancellation,
    strictMarginColumn: Int = -1,
    allowBoundReconstruction: Boolean = true,
): CertifiedLpResult? = solveOwnedExact {
    it.solvePartialConflict(
        token = if (token === cancellation) cancellation else cancellation or token,
        strictMarginColumn = strictMarginColumn,
        observer = certificationObserver as? LpCertificationObserver,
        allowBoundReconstruction = allowBoundReconstruction,
    )
}
