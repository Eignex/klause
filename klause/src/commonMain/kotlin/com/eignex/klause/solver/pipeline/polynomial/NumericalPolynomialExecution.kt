package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.transcendental.approximate
import com.eignex.klause.arithmetic.transcendental.inverseNear
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbSolve
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.ExternalBnbIncumbent
import com.eignex.klause.bnb.NumericalSpatialBnbSearch
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialBnbGraphBuild
import com.eignex.klause.bnb.SpatialBnbGraphBuilder
import com.eignex.klause.bnb.SpatialBnbGraphResult
import com.eignex.klause.bnb.SpatialNumericalPresolve
import com.eignex.klause.bnb.SpatialNumericalPresolveResult
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.bnb.closedBound
import com.eignex.klause.bnb.linear.NumericalSourceRays
import com.eignex.klause.bnb.trySolveDirectNumericalConvexQp
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.objective.objectiveBoundOverlay
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceLogarithmFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.ir.Term
import com.eignex.klause.localsearch.FixedCadenceRestart
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.localSearchSupports
import com.eignex.klause.localsearch.strategy.FeasibleDescent
import com.eignex.klause.lp.relaxation.LpContinuousLocalSupport
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioTerminalCheck
import com.eignex.klause.portfolio.PortfolioTerminalPublication
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerDescriptor
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.neighborhoodAlnsWorker
import com.eignex.klause.portfolio.problemProfileOf
import com.eignex.klause.portfolio.routePortfolioPolicy
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.IncumbentExchange
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.resolvedModel
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.plan.finiteFactorPeer
import com.eignex.klause.solver.plan.hasFinitePeer
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.PreparedFactorQuadratic
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.source.workingLinearObjective
import com.eignex.klause.solver.validation.CheckedLogisticSourceRay
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.solver.validation.NumericalLogisticRecession
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.checkPointRestrictions
import com.eignex.klause.solver.validation.compareSourceWitnessObjectives
import com.eignex.klause.solver.validation.publishableSample
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.NO_SCALING_MAX_MAGNITUDE
import com.eignex.klause.util.stoppedAfter
import com.eignex.klause.util.toOutwardUpperDouble
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.Mutex
import com.eignex.util.concurrent.executionScope
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.exp
import kotlin.math.ln
import kotlin.math.ln1p

internal fun executeNumericalPolynomial(
    invocation: PreparedSourceInvocation,
    polynomial: PolynomialTheoryRequest,
    prepared: PreparedSource,
    params: PolynomialTheoryParams,
    cores: Int,
    nodeBudget: NodeBudget?,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): NumericalPolynomialResult {
    val objective = invocation.workingLinearObjective
    val engine = invocation.request.engine
    if (invocation.operation == ExecutionOperation.OPTIMIZE && objective == null) {
        return NumericalPolynomialResult.Unsupported
    }

    val model = polynomial.resolvedModel()
    require(prepared.source === model.source) { "prepared numerical polynomial must match the resolved source" }
    val backtrack = params.strategy.backtrack.withAssumptions(params.strategy.assumptions)
    val budget = nodeBudget ?: when (engine) {
        FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> params.strategy.localSearch.nodeBudget ?: backtrack.nodeBudget
        else -> params.strategy.nodeBudget
    }
    val effectiveCores = if (engine == FiniteEngine.FIXED) 1 else maxOf(1, cores)
    val concurrent = effectiveCores > 1
    val native = QuadraticNativeScope(params, concurrent = concurrent)
    val engineCancellation = when (engine) {
        FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> params.strategy.localSearch.cancellation
        else -> backtrack.cancellation
    }
    val stop = native.numerical or engineCancellation
    val sink = SolveStatsSink("numerical-polynomial", LpRoute.STANDALONE).apply { start() }
    val publication = SourcePublicationObserver(onAccepted)
    val numerical = NumericalPolynomialExecution(
        invocation, polynomial.preparedPlan, objective, polynomial.gapTolerance, engine, effectiveCores, concurrent,
        budget, stop, model, prepared, sink, params, native, publication, tuning,
    )
    return publication.execute {
        val spent = try {
            numerical.traverse(backtrack.copy(nodeBudget = budget, cancellation = stop))
        } catch (_: PolynomialInterrupted) {
            false
        } catch (failure: PolynomialResourceLimit) {
            native.decline(failure.resource)
            false
        }
        sink.timedOut = params.timeout() || stop.deadline()?.hasPassedNow() == true
        sink.stop()
        numerical.result(spent)
    }
}

private class NumericalPolynomialExecution(
    private val invocation: PreparedSourceInvocation,
    private val preparedPlan: PreparedSourcePlan,
    private val objective: LinearObjective?,
    private val tolerance: OptimalityTolerance?,
    private val engine: FiniteEngine,
    private val cores: Int,
    concurrent: Boolean,
    private val budget: NodeBudget?,
    private val stop: ExecutionControl,
    private val model: SharedPolynomialModel,
    private val prepared: PreparedSource,
    private val sink: SolveStatsSink,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
    private val publication: SourcePublicationObserver,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
) {
    private val reducedSource = prepared.problem
    private val sign = if (invocation.maximizeSourceObjective) -1.0 else 1.0
    private val costs = objective?.realCoefficientValues?.let { values ->
        DoubleArray(values.size) { sign * values[it] }
    } ?: DoubleArray(0)
    private val quadraticSource = invocation.linearSource?.takeIf { it.quadratic != null }
    private val factorQuadratic = invocation.factorQuadratic

    // The walk needs the reduced coordinates, including auxiliary products that the published witness omits.
    // Its exchange ranks restart points only. All source bounds still come from consider.
    private val walkSeeds = if (engine == FiniteEngine.MIXED && objective != null) {
        IncumbentExchange<Sample, Double>(
            improves = { candidate, standing -> candidate < standing },
            verifier = { candidate ->
                when {
                    !candidate.objective.isFinite() -> Verification.Rejected("non-finite walk score")
                    !checkedCoordinates(candidate.assignment) -> Verification.Indeterminate("adjusted source point")
                    else -> Verification.Accepted(candidate)
                }
            },
        )
    } else null

    private val logisticRecession = quadraticSource?.quadratic?.takeIf { objective != null }?.let {
        NumericalLogisticRecession.prepare(it, stop)
    }
    private val incumbentLock = Mutex(concurrent = concurrent)
    private var unbounded: Pair<Sample, CheckedLogisticSourceRay>? = null
    private var unboundedSource: CheckedQuadraticSourceRay? = null
    private var unboundedFactor: Pair<Sample, BigFraction>? = null
    private val acceptance = if (quadraticSource == null) {
        RealToleranceScope.of(factorQuadratic?.original ?: model.source)
    } else null
    private val feasibility = requireNotNull(model.source.semantics.effective.feasibilityTolerance)
    private val absoluteFeasibility: Double = feasibility.absolute.toDouble()
    private val relativeFeasibility: Double = feasibility.relative.toDouble()
    private var incumbent: Sample? = null
    private var incumbentReduced: Sample? = null
    private var value = Double.POSITIVE_INFINITY
    private var exactValue: BigFraction? = null
    private var checkedSourcePoint: LinearSourceWitness? = null
    private var closedBound = Double.POSITIVE_INFINITY
    private var portfolioStats: SolveStats? = null
    private var spatialHelperStats = SolveStats.EMPTY

    // An analytic completion may have passed only after changing a coordinate. Never share its uncorrected input.
    private fun checkedCoordinates(raw: Sample): Boolean {
        val source = quadraticSource ?: return true
        if (source.analyticFunctions.isEmpty() && source.functionReals.isEmpty() &&
            source.quadratic?.hasSourceAnalyticFunction != true
        ) return true
        val sample = reconstruct(raw) ?: return false
        return source.check(sample, stop) is LinearSourceCheck.Accepted
    }

    private fun reconstruct(sample: Sample): Sample? {
        if (!prepared.changed) return sample
        return try {
            prepared.mapping.reconstructFrom(reducedSource, sample)
        } catch (_: IllegalArgumentException) {
            null
        }
    }

    fun traverse(backtrack: BacktrackParams): Boolean {
        if (stop() || budget?.exhausted() == true || costs.any { !it.isFinite() }) return false
        val originalSelected = invocation.preparedPlan?.finiteFactorProjections?.forEngineView(model.finite)
        val relaxesDiscreteRows = quadraticSource != null && model.source.semantics.relaxesRows(0)
        val pureContinuous = reducedSource.numBoolVars == 0 && reducedSource.numIntVars == 0 &&
            model.finite.factors.isEmpty()
        val baked = if (pureContinuous) {
            null
        } else {
            val needsReducedBake = prepared.changed || (relaxesDiscreteRows && model.finite.factors.any {
                it is Linear && linearAdmitsIntegerSlack(it, absoluteFeasibility, relativeFeasibility)
            })
            if (!needsReducedBake) {
                originalSelected?.let { model.finite.bake(it, stop) } ?: model.finite.bake(stop)
            } else {
                val providers = invocation.preparedPlan?.factorProjections?.providers
                    ?: FactorProjectionProviders.default()
                val reducedProjections = providers.prepare(reducedSource)
                val view = quadraticSource?.view
                val sourceIds = prepared.sourceFactorIds
                val finiteIndices = reducedSource.factors.indices.filter { idx ->
                    if (!reducedProjections.hasFinitePeer(idx)) return@filter false
                    val factor = reducedSource.factors[idx]
                    if (!relaxesDiscreteRows || factor !is Linear) return@filter true
                    val origIdx = if (sourceIds != null) sourceIds[idx] else if (!prepared.changed) idx else -1
                    if (view != null && origIdx >= 0 && view.sourceRowIndex(origIdx) < 0) return@filter true
                    !linearAdmitsIntegerSlack(factor, absoluteFeasibility, relativeFeasibility)
                }
                if (finiteIndices.isEmpty() && reducedSource.numBoolVars == 0 && reducedSource.numIntVars == 0) {
                    null
                } else {
                    val reducedFinite = reducedSource.finiteFactorPeer(finiteIndices)
                    reducedFinite.bake(reducedProjections.forEngineView(reducedFinite), stop)
                }
            }
        }
        val discrete = if (pureContinuous || relaxesDiscreteRows) null else {
            model.finitePointCheck(originalSelected, stop)
        }
        val reducedObjective = if (objective != null && objective.boolWeightValues.size < reducedSource.numBoolVars) {
            objective.copy(boolWeights = objective.boolWeightValues.copyOf(reducedSource.numBoolVars))
        } else {
            objective
        }
        val lsObjective = reducedObjective?.let { minimizedSearchObjective(it, invocation.maximizeSourceObjective) }
        val hasRebuilds = prepared.changed && !prepared.rebuild.isEmpty
        val retained = if (hasRebuilds) prepared.mapping.retainedCoordinates(stop) else null
        val lsAssumptions = params.strategy.localSearch.withAssumptions(params.strategy.assumptions).assumptions
        val graphAssumptions = if (engine.isWitnessOnly) lsAssumptions else backtrack.assumptions
        // Primary path: shared spatial branch-and-bound in BnbEngine (interleaves real-bound splits
        // with Boolean/integer splits without waiting for finite coordinates to be pinned).
        when (val built = SpatialBnbGraphBuilder.build(
            problem = reducedSource,
            objective = reducedObjective,
            maximize = invocation.maximizeSourceObjective,
            assumptions = graphAssumptions,
            view = quadraticSource?.view,
            quadratic = quadraticSource?.quadratic,
            functionReals = quadraticSource?.functionReals,
            stop = stop,
            toleranceSource = factorQuadratic?.original ?: model.source,
            sourceFactorIds = prepared.sourceFactorIds,
            retainedCoordinates = retained,
            hasCoordinateRebuilds = hasRebuilds,
        )) {
            SpatialBnbGraphResult.Infeasible -> return !engine.isWitnessOnly
            is SpatialBnbGraphResult.Ready -> {
                val rawBuild = built.build
                val discreteSource = quadraticSource == null &&
                    (factorQuadratic?.original ?: model.source).numRealVars == 0
                val config = SpatialBnbConfig(
                    numericalMode = true,
                    feasibilityTolerance = absoluteFeasibility,
                    operatorResidualAbsTol = if (quadraticSource == null) absoluteFeasibility else 0.0,
                    operatorResidualRelTol = if (quadraticSource == null) relativeFeasibility else 0.0,
                    optimalityTolerance = tolerance,
                    satisfactionOnly = objective == null,
                    discreteSource = discreteSource,
                    tuning = tuning.bnb,
                    lpEngineTuning = tuning.lp.engine,
                    cutTuning = tuning.lp.cut,
                )
                fun makeChecker(
                    targetBuild: SpatialBnbGraphBuild,
                    checkAssumptions: Assumptions = backtrack.assumptions,
                ) = SpatialWitnessChecker { point, _, checkStop ->
                    val rawSample = targetBuild.toSample(point, config.integralityTolerance)
                        ?: return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                    val sample = reconstruct(rawSample)
                        ?: return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                    if (discrete != null) {
                        when (discrete.check(Candidate(sample, Unit), checkStop, checkAssumptions)) {
                            is Verification.Accepted -> Unit
                            is Verification.Rejected -> return@SpatialWitnessChecker if (discreteSource) {
                                SpatialWitnessOutcome.Refuted
                            } else {
                                SpatialWitnessOutcome.Rejected
                            }
                            is Verification.Indeterminate ->
                                return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                        }
                    } else if (!assumptionsAdmit(checkAssumptions, sample)) {
                        return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                    }
                    val reals = DoubleArray(model.source.numRealVars) { sample.approximateRealValue(it) }
                    val outcome = consider(sample, reals, discreteSource, verifyNonImproving = false, checkStop)
                    if (outcome.accepted) {
                        incumbentLock.withLock { incumbentReduced = rawSample }
                        if (reducedObjective != null) {
                            walkSeeds?.offer(
                                rawSample,
                                lsObjective?.evaluate(rawSample) ?: (sign * reducedObjective.evaluate(rawSample)),
                            )
                        }
                        SpatialWitnessOutcome.Accepted(
                            objective = if (objective == null) 0.0 else outcome.objective,
                            exactObjective = outcome.exactObjective,
                            witness = outcome.witness ?: sample,
                        )
                    } else if (outcome.kind == ConsiderOutcome.REFUTED && discreteSource) {
                        SpatialWitnessOutcome.Refuted
                    } else {
                        SpatialWitnessOutcome.Rejected
                    }
                }

                fun makeLsCompletion(): CandidateCompletion = CandidateCompletion { rawSample, checkStop ->
                    val sample = reconstruct(rawSample) ?: return@CandidateCompletion Completion.Refuted()
                    if (discrete != null) {
                        when (discrete.check(Candidate(sample, Unit), checkStop, lsAssumptions)) {
                            is Verification.Accepted -> Unit
                            is Verification.Rejected -> return@CandidateCompletion Completion.Refuted()
                            is Verification.Indeterminate -> return@CandidateCompletion Completion.Undecided()
                        }
                    } else if (!assumptionsAdmit(lsAssumptions, sample)) {
                        return@CandidateCompletion Completion.Refuted()
                    }
                    val reals = DoubleArray(model.source.numRealVars) { sample.approximateRealValue(it) }
                    val outcome = consider(sample, reals, discreteSource, verifyNonImproving = true, checkStop)
                    if (outcome.accepted) {
                        incumbentLock.withLock { incumbentReduced = rawSample }
                    }
                    if (outcome.accepted || outcome.feasible) {
                        Completion.Witness(rawSample)
                    } else {
                        Completion.Refuted()
                    }
                }

                val hasOpSlack = config.operatorResidualAbsTol > 0.0 || config.operatorResidualRelTol > 0.0

                fun tryDirectConvexQp(targetBuild: SpatialBnbGraphBuild): Boolean {
                    if (engine.isWitnessOnly || objective == null || stop()) return false
                    val directQp = trySolveDirectNumericalConvexQp(
                        targetBuild.graph, absoluteFeasibility, stop, hasOperatorSlack = hasOpSlack,
                    ) ?: return false
                    val directOutcome = makeChecker(targetBuild).check(directQp.fullPoint, null, stop)
                    val dual = directQp.certifiedDualBound
                    if (directOutcome is SpatialWitnessOutcome.Accepted && dual != null && dual.isFinite()) {
                        if (closesDirectQpGap(directOutcome.objective, directOutcome.exactObjective, dual)) {
                            val bound = if (dual < directOutcome.objective) dual else directOutcome.objective
                            closedBound = minOf(closedBound, bound)
                            return true
                        }
                    }
                    return false
                }

                // Direct pure-binary64 convex QP fast path (zero exact arithmetic): closes continuous
                // convex QPs (including open-variable QPs such as HS52) before presolve or spatial B&B.
                if (tryDirectConvexQp(rawBuild)) return true

                val presolvedBuild = when (
                    val pre = SpatialNumericalPresolve.presolve(
                        graph = rawBuild.graph,
                        integralityTol = config.integralityTolerance,
                        operatorAbsTol = config.operatorResidualAbsTol,
                        operatorRelTol = config.operatorResidualRelTol,
                        stop = stop,
                        tuning = tuning.bnb,
                    )
                ) {
                    SpatialNumericalPresolveResult.Infeasible -> return !engine.isWitnessOnly
                    is SpatialNumericalPresolveResult.Reduced ->
                        if (pre.graph === rawBuild.graph) rawBuild else rawBuild.copy(graph = pre.graph)
                }

                // Re-try direct convex QP if presolve eliminated linear aliases (e.g. turning Product into Square).
                if (presolvedBuild.graph.eliminatedLinearDefs.size > rawBuild.graph.eliminatedLinearDefs.size &&
                    tryDirectConvexQp(presolvedBuild)
                ) {
                    return true
                }

                if (engine == FiniteEngine.LOCAL_SEARCH) {
                    return runPortfolio(
                        scope = null,
                        presolvedBuild = presolvedBuild,
                        reducedObjective = reducedObjective,
                        bnbBuild = null,
                        bakedFinite = null,
                        backtrack = backtrack,
                        config = config,
                        lsCompletion = makeLsCompletion(),
                        bnbChecker = null,
                        rayChecker = null,
                    )
                }

                val build = presolvedBuild.withNumericalQuadraticReformulation(
                    stop, tuning.bnb.spatialQuadraticReformulationMaxEigenDim, hasOperatorSlack = hasOpSlack,
                )
                if (engine == FiniteEngine.ALNS) {
                    return runPortfolio(
                        scope = null,
                        presolvedBuild = presolvedBuild,
                        reducedObjective = reducedObjective,
                        bnbBuild = null,
                        bakedFinite = baked,
                        backtrack = backtrack.copy(assumptions = lsAssumptions),
                        config = config,
                        lsCompletion = makeLsCompletion(),
                        bnbChecker = null,
                        rayChecker = null,
                        alnsBuild = build,
                        alnsChecker = { sub -> makeChecker(sub, lsAssumptions) },
                        includeLs = false,
                    )
                }
                val checker = makeChecker(build)
                val quadraticRays = if (quadraticSource != null && objective != null) {
                    val quad = checkNotNull(quadraticSource.quadratic)
                    NumericalQuadraticRays(
                        source = quadraticSource,
                        quadratic = quad,
                        build = build,
                        policy = feasibility,
                        lpTuning = tuning.lp,
                        integralityTolerance = config.integralityTolerance,
                        canMapDirectRay = !prepared.changed,
                        assumptions = backtrack.assumptions,
                        reconstruct = ::reconstruct,
                        admitsAnchor = { candidate, checkStop ->
                            if (discrete != null) {
                                discrete.check(
                                    Candidate(candidate, Unit), checkStop, backtrack.assumptions,
                                ) is Verification.Accepted
                            } else {
                                assumptionsAdmit(backtrack.assumptions, candidate)
                            }
                        },
                    ).takeIf { it.mayDescend }
                } else null
                val factorRays = if (quadraticSource == null && objective != null) {
                    NumericalSourceRays.forObjective(
                        model.source,
                        objective,
                        invocation.maximizeSourceObjective,
                        feasibility,
                        tuning.lp,
                    ) { id -> backtrack.assumptions.intValueOrNull(id) != null }
                } else null
                val rayChecker: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)? = when {
                    logisticRecession != null || quadraticRays != null -> { primal, direction, checkStop ->
                        var confirmed: Any? = null
                        val plan = logisticRecession
                        val realCount = model.source.numRealVars
                        if (plan != null && build.realOffset + realCount <= primal.size &&
                            build.realOffset + realCount <= direction.size
                        ) {
                            val leaf = build.toSample(primal, config.integralityTolerance)?.let(::reconstruct)
                            if (leaf != null) {
                                val rayPoint = DoubleArray(realCount) { leaf.approximateRealValue(it) }
                                val rayDir = DoubleArray(realCount) { direction[build.realOffset + it] }
                                if (considerRay(leaf, rayPoint, rayDir, plan)) {
                                    confirmed = incumbentLock.withLock { unbounded }
                                }
                            }
                        }
                        if (confirmed == null && quadraticRays != null) {
                            val standing = incumbentLock.withLock { incumbent }
                            quadraticRays.check(primal, direction, standing, checkStop)?.let { checked ->
                                incumbentLock.withLock { unboundedSource = checked }
                                confirmed = checked
                            }
                        }
                        confirmed
                    }
                    factorRays != null -> { primal, _, checkStop ->
                        val raw = build.roundedPoint(primal, checkStop)
                            ?.let { build.toSample(it, config.integralityTolerance) }
                            ?.let(::reconstruct)
                        val anchor = if (raw != null && factorQuadratic != null) {
                            factorQuadratic.completeLoweredSample(factorQuadratic.projectSample(raw), checkStop)
                        } else raw
                        if (anchor != null && factorRays.admits(anchor) &&
                            (discrete == null || discrete.check(Candidate(anchor, Unit), checkStop,
                                backtrack.assumptions) is Verification.Accepted) &&
                            (discrete != null || assumptionsAdmit(backtrack.assumptions, anchor)) &&
                            considerFactorRay(anchor, factorRays, checkStop)
                        ) {
                            incumbentLock.withLock { unboundedFactor }
                        } else null
                    }
                    else -> null
                }
                val hasDiscreteDecisions = presolvedBuild.graph.columns.any {
                    it.kind != BnbColumnKind.REAL && it.lower < it.upper
                }

                fun runSpatial(scope: ExecutionScope?): Boolean {
                    if (engine == FiniteEngine.MIXED) {
                        return runPortfolio(
                            scope = scope,
                            presolvedBuild = presolvedBuild,
                            reducedObjective = reducedObjective,
                            bnbBuild = build,
                            bakedFinite = baked,
                            backtrack = backtrack,
                            config = config,
                            lsCompletion = makeLsCompletion(),
                            bnbChecker = checker,
                            rayChecker = rayChecker,
                            alnsBuild = build.takeIf { objective != null },
                            alnsChecker = { sub -> makeChecker(sub, backtrack.assumptions) },
                        )
                    }
                    val terminal = NumericalSpatialBnbSearch(
                        scope = scope,
                        build = build,
                        bakedFinite = baked,
                        backtrack = backtrack,
                        sink = sink,
                        config = config,
                        witnessChecker = checker,
                        checkUnboundedRay = rayChecker,
                        extraPrimalProposals = null,
                        lifetimeStop = stop,
                        externalCutoff = ::currentCutoff,
                        externalExactCutoff = ::currentExactCutoff,
                    ).use { search ->
                        search.runToEnd().also { spatialHelperStats = search.helperSnapshot }
                    }
                    return recordBnbTerminal(terminal)
                }

                // Lifted products alone do not make a discrete source a continuous search.
                val realSource = quadraticSource?.view?.sourceRealCoordinates?.isNotEmpty() ?: !discreteSource
                val roomToPlunge = !hasDiscreteDecisions || budget == null ||
                    budget.limit / cores >= BnbConfig().plungeLimit
                return if (cores > 1 && realSource && roomToPlunge) {
                    executionScope(cores, ::runSpatial)
                } else runSpatial(null)
            }
            SpatialBnbGraphResult.Unsupported -> return false
        }
    }

    private fun hasContinuousSourceCoordinates(): Boolean =
        quadraticSource?.quadratic?.affine?.variableValues?.any { !it.integer }
            ?: ((factorQuadratic?.original ?: model.source).numRealVars > 0)

    private fun currentCutoff(): Double = incumbentLock.withLock { value }

    private fun currentExactCutoff(): BigFraction? = incumbentLock.withLock { exactValue }

    private fun currentIncumbentWithObjective(): Pair<Sample, Double>? = incumbentLock.withLock {
        incumbent?.let { it to value }
    }

    private fun currentReducedIncumbentSample(): Sample? = incumbentLock.withLock { incumbentReduced }

    private fun currentExternalIncumbent(): ExternalBnbIncumbent? = incumbentLock.withLock {
        val sample = incumbent
        if (sample != null && value.isFinite()) ExternalBnbIncumbent(value, exactValue, sample) else null
    }

    private fun recordBnbTerminal(terminal: BnbTerminal?): Boolean {
        val bound = terminal?.closedBound ?: return false
        if (bound.isFinite()) incumbentLock.withLock { closedBound = minOf(closedBound, bound) }
        return true
    }

    @Suppress("LongParameterList", "LongMethod")
    private fun runPortfolio(
        scope: ExecutionScope?,
        presolvedBuild: SpatialBnbGraphBuild,
        reducedObjective: LinearObjective?,
        bnbBuild: SpatialBnbGraphBuild?,
        bakedFinite: BakedProblem?,
        backtrack: BacktrackParams,
        config: SpatialBnbConfig,
        lsCompletion: CandidateCompletion,
        bnbChecker: SpatialWitnessChecker?,
        rayChecker: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)?,
        alnsBuild: SpatialBnbGraphBuild? = null,
        alnsChecker: ((SpatialBnbGraphBuild) -> SpatialWitnessChecker)? = null,
        includeLs: Boolean = true,
    ): Boolean {
        val sourceAssumptions = params.strategy.assumptions
        val lsAssumptions = params.strategy.localSearch.withAssumptions(sourceAssumptions).assumptions
        val quadObjective = preparedPlan.quadraticObjective
        val quadSense = preparedPlan.quadraticSense
            ?: if (invocation.maximizeSourceObjective) ObjectiveSense.MAXIMIZE else ObjectiveSense.MINIMIZE
        val identity = if (quadObjective != null) {
            ModelIdentity.of(preparedPlan.originalSource, quadObjective)
        } else {
            ModelIdentity.of(model.source, objective)
        }
        fun invocation(assumptions: Assumptions): EngineInvocation? = if (quadObjective != null) null else {
            EngineInvocation(preparedPlan, identity, objective, sourceAssumptions, assumptions)
        }
        fun binding(invocation: EngineInvocation?, assumptions: Assumptions, provesResults: Boolean) =
            if (invocation != null) SourceWorkerBinding(invocation, provesResults = provesResults)
            else SourceWorkerBinding(
                model = identity,
                provesResults = provesResults,
                preparedPlan = preparedPlan,
                quadraticInvocation = preparedPlan.quadraticEngineInvocation(
                    checkNotNull(quadObjective), quadSense, assumptions,
                ),
            )
        val bnbInvocation = invocation(backtrack.assumptions)
        val bnbBinding = binding(bnbInvocation, backtrack.assumptions, provesResults = true)
        val lsBinding = binding(invocation(lsAssumptions), lsAssumptions, provesResults = false)
        val baseSeed = params.strategy.localSearch.randomSeed ?: params.strategy.backtrack.randomSeed ?: 1L
        val factories = ArrayList<PortfolioArmFactory>()
        var armId = 0

        // Adds an arm whose retained search runs only by slice. A tree search proves its result; local search does not.
        fun <S : ResumableSearch> addFactory(
            label: String,
            family: ArmFamily,
            assumptions: Assumptions,
            binding: SourceWorkerBinding,
            solve: (S) -> ResumableSolve,
            create: (PortfolioWorkerSlot) -> () -> S,
        ) {
            val arm = armId++
            val proves = family == ArmFamily.Backtrack
            val descriptor = PortfolioWorkerDescriptor(
                label, arm, family, withInstructions = !proves, permitsSourceProofs = proves,
                evidenceModel = identity, executionAssumptions = assumptions,
            )
            factories += PortfolioArmFactory(preparedPlan, arm, family, { binding }, descriptor) { slot ->
                val open = create(slot)
                if (objective != null) {
                    PortfolioWorker.ofMinimize(label, arm, countsInstructions = !proves, resumable = { _ -> open() },
                    ) { _, _, _, _ -> error("$label runs by slice") }
                } else {
                    PortfolioWorker.ofSolve(label, arm, countsInstructions = !proves, resumable = { solve(open()) },
                    ) { _, _ -> error("$label runs by slice") }
                }.bindSource(binding)
            }
        }

        fun addBnbFactory() {
            if (bnbBuild == null || bnbChecker == null) return
            val label = "bt/spatial-bnb"
            addFactory<NumericalSpatialBnbSearch>(
                label, ArmFamily.Backtrack, backtrack.assumptions, bnbBinding, solve = ::BnbSolve,
            ) { _ ->
                val workerSink = SolveStatsSink(label, LpRoute.STANDALONE)
                return@addFactory {
                    NumericalSpatialBnbSearch(
                        scope = scope,
                        build = bnbBuild,
                        bakedFinite = bakedFinite,
                        backtrack = backtrack.copy(cancellation = stop),
                        sink = workerSink,
                        config = config,
                        witnessChecker = bnbChecker,
                        checkUnboundedRay = rayChecker,
                        extraPrimalProposals = null,
                        lifetimeStop = stop,
                        externalCutoff = ::currentCutoff,
                        externalExactCutoff = ::currentExactCutoff,
                        readExternalIncumbent = ::currentExternalIncumbent,
                    )
                }
            }
        }

        val sequentialMixed = bnbBuild != null && cores == 1
        // A continuous completion gives the walk a feasible point to polish. Purely discrete and parallel
        // walks keep independent starts and can consult the pool on later restarts.
        val seedOpening = sequentialMixed && hasContinuousSourceCoordinates()
        val lsProblem = buildLocalSearchProblem(reducedSource, presolvedBuild, quadraticSource)
        val lsObjective = reducedObjective?.let { minimizedSearchObjective(it, invocation.maximizeSourceObjective) }
        val lsProviders = preparedPlan.factorProjections?.providers ?: FactorProjectionProviders.default()
        val lsSelection = lsProviders.prepare(lsProblem)
        val lsSupported = (reducedObjective == null || lsObjective != null) && localSearchSupports(
            LocalSearchModel.open(lsProblem, lsSelection),
            completes = lsProblem.numRealVars > 0,
        )

        fun addLsFactories() {
            if (!includeLs || !lsSupported) return
            val kind = if (lsObjective != null) Kind.COP else Kind.CSP
            val ranked = LocalSearchCatalog.nonlinearArms(kind)
            val lsCount = if (bnbBuild == null) {
                maxOf(LocalSearchCatalog.nonlinearLeadArms(kind).size, cores)
            } else if (cores <= 1) {
                1
            } else {
                cores - 1
            }
            val lsConfig = params.strategy.localSearch
            val configuredMaxMoves = lsConfig.moveLimit
            for (i in 0 until lsCount) {
                val arm = ranked[i % ranked.size]
                val lsLabel = "ls/${arm.label}" + if (i >= ranked.size) "-${i + 1}" else ""
                val armIndex = armId++
                val descriptor = PortfolioWorkerDescriptor(
                    lsLabel, armIndex, ArmFamily.LocalSearch, withInstructions = true, permitsSourceProofs = false,
                    evidenceModel = identity, executionAssumptions = lsAssumptions,
                )
                factories += PortfolioArmFactory(
                    preparedPlan, armIndex, ArmFamily.LocalSearch, { lsBinding }, descriptor,
                ) { slot ->
                    val recipe = LocalSearchCatalog.recipe(arm)
                    val (armProblem, boundHandle) = if (lsObjective != null &&
                        recipe.feasibleDescent == FeasibleDescent.RatchetAsConstraint
                    ) {
                        objectiveBoundOverlay(lsProblem, lsObjective) ?: (lsProblem to null)
                    } else {
                        lsProblem to null
                    }
                    val armSelection = if (armProblem === lsProblem) lsSelection else lsProviders.prepare(armProblem)
                    val lsEngine = LocalSearchEngine(
                        LocalSearchModel.open(armProblem, armSelection),
                        strategy = recipe.strategy,
                        optimizeStrategy = recipe.optimizeStrategy,
                        restartPolicy = recipe.strategy.schedule.restart ?: FixedCadenceRestart(),
                        completion = lsCompletion,
                        tuning = tuning.localSearch,
                        continuousSupport = LpContinuousLocalSupport,
                    ).also { it.objectiveBound = boundHandle }
                    val slotMaxMoves = if (configuredMaxMoves == Long.MAX_VALUE) {
                        Long.MAX_VALUE
                    } else {
                        slot.heuristicAllowance(configuredMaxMoves)
                    }
                    val lsBudget = if (bnbBuild != null && budget != null) {
                        budget.trackedChild(slot.nativeAllowance(budget.limit))
                    } else {
                        budget
                    }
                    val runParams = LocalSearchParams(
                        maxFlips = slotMaxMoves,
                        nodeBudget = lsBudget,
                        randomSeed = if (sequentialMixed) baseSeed else slot.seed,
                        assumptions = lsAssumptions,
                        cancellation = stop,
                    )
                    if (lsObjective != null) {
                        lateinit var worker: PortfolioWorker
                        worker = PortfolioWorker.ofMinimize(
                            lsLabel,
                            armIndex,
                            countsInstructions = true,
                            resumable = {
                                val seeds = walkSeeds?.takeIf {
                                    lsAssumptions.isEmpty && lsAssumptions.deductions.isEmpty
                                }
                                val seed = if (seedOpening) seeds?.current() else null
                                if (seed != null) {
                                    worker.observeLifecycle(PortfolioLifecycleKind.INCUMBENT_READ, seed.version)
                                }
                                val handle = lsEngine.resumable(
                                    lsObjective,
                                    runParams.copy(initialAssignment = seed?.assignment, pooledIncumbents = seeds),
                                )
                                if (seed == null) handle else SeededWalk(handle, worker, seed.version)
                            },
                        ) { _, _, _, _ -> error("$lsLabel runs by slice") }
                        worker
                    } else {
                        PortfolioWorker.ofSolve(
                            lsLabel,
                            armIndex,
                            countsInstructions = true,
                            resumable = { lsEngine.resumableSolve(runParams) },
                        ) { _, _ -> error("$lsLabel runs by slice") }
                    }.bindSource(lsBinding)
                }
            }
        }

        fun addAlnsFactories() {
            if (alnsBuild == null || alnsChecker == null) return
            val deferUntilIncumbent = bnbBuild != null
            val alnsCount = if (bnbBuild == null) cores else 1
            val lsConfig = params.strategy.localSearch
            val configuredMaxMoves = minOf(lsConfig.moveLimit, params.strategy.alnsIterations.toLong())
            val configuredMaxInstructions = lsConfig.maxInstructions ?: Long.MAX_VALUE
            for (i in 0 until alnsCount) {
                val alnsLabel = if (i == 0) "alns/spatial-neighborhood" else "alns/spatial-neighborhood-${i + 1}"
                val armIndex = armId++
                val descriptor = PortfolioWorkerDescriptor(
                    alnsLabel, armIndex, ArmFamily.Lns, withInstructions = true,
                    startAfterIncumbent = deferUntilIncumbent,
                    permitsSourceProofs = false,
                    evidenceModel = identity,
                    executionAssumptions = lsAssumptions,
                )
                factories += PortfolioArmFactory(
                    preparedPlan, armIndex, ArmFamily.Lns, { lsBinding }, descriptor,
                ) { slot ->
                    val alnsBudget = if (bnbBuild != null && budget != null) {
                        budget.trackedChild(slot.nativeAllowance(budget.limit))
                    } else {
                        budget
                    }
                    val slotMaxMoves = if (configuredMaxMoves == Long.MAX_VALUE) {
                        Long.MAX_VALUE
                    } else {
                        slot.heuristicAllowance(configuredMaxMoves)
                    }
                    val slotMaxInstructions = if (configuredMaxInstructions == Long.MAX_VALUE) {
                        Long.MAX_VALUE
                    } else {
                        slot.heuristicAllowance(configuredMaxInstructions)
                    }
                    val neighborhood = NumericalSpatialNeighborhood(
                        build = alnsBuild,
                        bakedFinite = bakedFinite,
                        backtrack = backtrack,
                        config = config,
                        budget = alnsBudget,
                        stop = stop,
                        makeChecker = alnsChecker,
                        readIncumbentWithObjective = ::currentIncumbentWithObjective,
                        readReducedIncumbent = ::currentReducedIncumbentSample,
                        readCutoff = ::currentCutoff,
                        readExactCutoff = ::currentExactCutoff,
                    )
                    neighborhoodAlnsWorker(
                        alnsLabel,
                        armIndex,
                        ArmFamily.Lns,
                        lsObjective,
                        stop,
                        timeout = params.timeout,
                        exhausted = { neighborhood.exhausted || alnsBudget?.exhausted() == true },
                        objectiveValue = neighborhood::objectiveOf,
                        open = {
                            neighborhood.open(
                                seed = if (sequentialMixed) baseSeed else slot.seed,
                                maximumMoves = slotMaxMoves,
                                maximumInstructions = slotMaxInstructions,
                                stopOnFirstWitness = objective == null,
                            )
                        },
                    ).bindSource(lsBinding).also {
                        if (deferUntilIncumbent) it.startAfterIncumbent = true
                    }
                }
            }
        }

        addBnbFactory()
        addLsFactories()
        addAlnsFactories()
        if (factories.isEmpty()) return false

        val defaults = PortfolioInvocationControls(
            parallelism = cores,
            executionScope = scope,
            seed = baseSeed,
            cancellation = stop,
            nodeBudget = budget,
            probeSliceMillis = tuning.bnb.spatialPortfolioProbeSliceMillis,
            reseedStaleThreshold = 0,
        )
        // Give the tree one opening plunge before the walk gets its probe. Both retain their state for later turns.
        val controls = if (sequentialMixed && lsSupported) {
            defaults.copy(probeSliceWork = tuning.bnb.spatialPreIncumbentPlungeLimit.toLong().coerceAtLeast(1L))
        } else defaults
        val evidence = PortfolioEvidence(identity, CandidateVerifier.trusting()).also { ev ->
            if (bnbInvocation != null) ev.bindInvocation(bnbInvocation, stop)
        }
        val profile = problemProfileOf(lsProblem, optimizing = lsObjective != null)
        val portfolio = PortfolioInvocation(preparedPlan, factories, controls, evidence) { workers ->
            routePortfolioPolicy(workers, profile)
        }
        return portfolio.use { exec ->
            if (objective == null) {
                val solved = exec.solve(stop)
                portfolioStats = solved.stats
                bnbBuild != null && solved is SolveResult.Unsat
            } else {
                var acceptedTerminal: BnbTerminal? = null
                val terminalCheck = PortfolioTerminalCheck { worker, search ->
                    if (!worker.permitsSourceProofs) return@PortfolioTerminalCheck null
                    val bnb = search as? NumericalSpatialBnbSearch ?: return@PortfolioTerminalCheck null
                    val term = bnb.terminal ?: return@PortfolioTerminalCheck null
                    when (term) {
                        is BnbTerminal.Optimal,
                        BnbTerminal.Infeasible,
                        is BnbTerminal.ExhaustedByCutoff,
                        is BnbTerminal.Unbounded,
                        -> PortfolioTerminalPublication(Verification.Accepted(Candidate(Unit, Unit))) {
                            if (acceptedTerminal == null) acceptedTerminal = term
                        }
                        is BnbTerminal.Stopped -> null
                    }
                }
                val minimized = exec.minimize(
                    stop,
                    onImprovement = null,
                    incumbents = PortfolioIncumbents.floating(),
                    terminalCheck = terminalCheck,
                )
                portfolioStats = minimized.stats
                recordBnbTerminal(acceptedTerminal)
            }
        }
    }

    private fun closesDirectQpGap(
        incumbentObj: Double,
        exactIncumbent: BigFraction?,
        dualBound: Double,
    ): Boolean {
        val inc = exactIncumbent ?: BigFraction.ofDouble(incumbentObj) ?: return false
        val bnd = BigFraction.ofDouble(dualBound) ?: return false
        return tolerance.closesGap(inc, bnd)
    }

    private fun considerRay(
        leaf: Sample,
        rayPoint: DoubleArray,
        rayDir: DoubleArray,
        plan: NumericalLogisticRecession,
    ): Boolean {
        val source = checkNotNull(quadraticSource)
        val columns = source.view.columns
        if (stop.stoppedAfter(2L * columns.size)) return false
        val point = DoubleArray(columns.size)
        val direction = DoubleArray(columns.size)
        for ((column, term) in columns.withIndex()) {
            when {
                Term.isReal(term) -> {
                    val id = Term.realVar(term)
                    point[column] = rayPoint[id]
                    direction[column] = rayDir[id]
                }
                Term.isInt(term) -> point[column] = leaf.intValue(Term.intVar(term)).toDouble()
                else -> {
                    val lit = Term.lit(term)
                    point[column] = if (Lit.evaluate(lit, leaf.boolValue(Lit.variable(lit)))) 1.0 else 0.0
                }
            }
        }
        fun candidate(anchor: DoubleArray): Sample {
            val reals = rayPoint.copyOf(model.source.numRealVars)
            for ((column, term) in columns.withIndex()) {
                if (Term.isReal(term)) reals[Term.realVar(term)] = anchor[column]
            }
            return leaf.copy(reals = reals, exactReals = null)
        }
        val checked = plan.check(point, direction, { source.check(candidate(it), stop) }, stop) ?: return false
        val sample = source.originalNumericalSample(candidate(checked.anchor))
        if (stop()) return false
        incumbentLock.withLock { unbounded = sample to checked }
        return true
    }

    private fun considerFactorRay(
        anchor: Sample,
        directions: NumericalSourceRays,
        checkStop: ExecutionControl,
    ): Boolean {
        val factor = factorQuadratic
        val projected = factor?.projectSample(anchor) ?: anchor
        val checkProblem = factor?.original ?: model.source
        val scope = requireNotNull(acceptance)
        if (scope.verify(checkProblem, projected, feasibility, checkStop, integerRows = false)
                !is Verification.Accepted
        ) {
            return false
        }
        val published = scope.publishableSample(checkProblem, projected, feasibility, checkStop) ?: return false
        if (!directions.descendFrom(anchor, checkStop)) return false
        val sourceValue = factor?.evaluateExact(published, checkStop) ?: objective?.evaluateExact(published)
            ?: return false
        val minimized = if (invocation.maximizeSourceObjective) sourceValue.negated() else sourceValue
        val upper = minimized.toOutwardUpperDouble()
        if (!upper.isFinite()) return false
        incumbentLock.withLock {
            acceptLocked(published, minimized, upper)
            unboundedFactor = published to sourceValue
        }
        return true
    }

    private enum class ConsiderOutcome { ACCEPTED, REJECTED, REFUTED }

    private class ConsiderResult(
        val kind: ConsiderOutcome,
        val accepted: Boolean,
        val objective: Double = Double.POSITIVE_INFINITY,
        val exactObjective: BigFraction? = null,
        val witness: Sample? = null,
        val feasible: Boolean = accepted,
    )

    private fun consider(
        leaf: Sample,
        point: DoubleArray,
        discreteSource: Boolean,
        verifyNonImproving: Boolean,
        checkStop: ExecutionControl,
    ): ConsiderResult {
        val activeStop = stop or checkStop
        val sample = leaf.copy(reals = point.copyOf(model.source.numRealVars), exactReals = null)
        val source = quadraticSource
        if (source != null) {
            fun settle(candidate: Sample?): ConsiderResult? {
                if (candidate == null) return null
                val checked = source.check(candidate, activeStop) as? LinearSourceCheck.Accepted ?: return null
                return acceptSource(candidate, checked, source, activeStop)
            }
            return settle(sample)
                ?: settle(analyticCandidate(sample, source, inverse = true)
                    ?: nominalAnalyticCandidate(sample, source))
                ?: settle(analyticCandidate(sample, source, inverse = false))
                ?: settle(centerFunctionResults(leaf, point, source))
                ?: ConsiderResult(ConsiderOutcome.REJECTED, false)
        }
        val factor = factorQuadratic
        if (factor !=
            null) return considerFactorQuadratic(sample, factor, discreteSource, verifyNonImproving, activeStop)
        val rawGoal = (objective?.evaluate(sample) ?: 0.0) * sign
        if (!rawGoal.isFinite()) return ConsiderResult(ConsiderOutcome.REJECTED, false)
        if (!verifyNonImproving && rawGoal >= currentCutoff()) return ConsiderResult(ConsiderOutcome.REJECTED, false)
        val scope = requireNotNull(acceptance)
        if (scope.verify(model.source, sample, feasibility, activeStop, integerRows = false)
                !is Verification.Accepted
        ) {
            return ConsiderResult(ConsiderOutcome.REJECTED, false)
        }
        val published = scope.publishableSample(model.source, sample, feasibility, activeStop)
            ?: return ConsiderResult(ConsiderOutcome.REJECTED, false)
        val goal = if (published === sample) rawGoal else (objective?.evaluate(published) ?: 0.0) * sign
        if (!goal.isFinite()) return ConsiderResult(ConsiderOutcome.REJECTED, false)
        if (!verifyNonImproving && goal >= currentCutoff()) {
            return ConsiderResult(ConsiderOutcome.REJECTED, false, feasible = true)
        }
        val exact =
            BigFraction.ofDouble(goal) ?: return ConsiderResult(ConsiderOutcome.REJECTED, false, feasible = true)
        return incumbentLock.withLock {
            if (goal >= value) {
                ConsiderResult(ConsiderOutcome.REJECTED, false, feasible = true)
            } else {
                acceptLocked(published, exact, goal)
                ConsiderResult(ConsiderOutcome.ACCEPTED, true, value, exactValue, incumbent)
            }
        }
    }

    private fun considerFactorQuadratic(
        sample: Sample,
        factor: PreparedFactorQuadratic,
        discreteSource: Boolean,
        verifyNonImproving: Boolean,
        checkStop: ExecutionControl,
    ): ConsiderResult {
        val projected = factor.projectSample(sample)
        val originalValue = factor.evaluateExact(projected, checkStop)
            ?: return ConsiderResult(ConsiderOutcome.REJECTED, false)
        val minimized = if (invocation.maximizeSourceObjective) originalValue.negated() else originalValue
        val upper = minimized.toOutwardUpperDouble()
        if (!upper.isFinite()) return ConsiderResult(ConsiderOutcome.REJECTED, false)
        val standing = currentExactCutoff()
        val worse = standing != null && minimized >= standing
        if (worse && !discreteSource && !verifyNonImproving) return ConsiderResult(ConsiderOutcome.REJECTED, false)
        val scope = requireNotNull(acceptance)
        val checked = scope.verify(
            factor.original, projected, feasibility, checkStop, integerRows = false,
        )
        when (checked) {
            is Verification.Accepted -> Unit
            is Verification.Rejected -> return ConsiderResult(ConsiderOutcome.REFUTED, false)
            is Verification.Indeterminate -> return ConsiderResult(ConsiderOutcome.REJECTED, false)
        }
        val published = scope.publishableSample(factor.original, projected, feasibility, checkStop)
            ?: return ConsiderResult(ConsiderOutcome.REJECTED, false)
        val publishedOriginal = if (published === projected) originalValue
        else factor.evaluateExact(published, checkStop) ?: return ConsiderResult(ConsiderOutcome.REJECTED, false)
        val publishedMinimized =
            if (invocation.maximizeSourceObjective) publishedOriginal.negated() else publishedOriginal
        val publishedUpper = publishedMinimized.toOutwardUpperDouble()
        if (!publishedUpper.isFinite()) return ConsiderResult(ConsiderOutcome.REJECTED, false)
        return incumbentLock.withLock {
            val latest = exactValue
            if (latest != null && publishedMinimized >= latest) {
                ConsiderResult(
                    if (discreteSource) ConsiderOutcome.REFUTED else ConsiderOutcome.REJECTED,
                    false,
                    feasible = true,
                )
            } else {
                acceptLocked(published, publishedMinimized, publishedUpper)
                ConsiderResult(ConsiderOutcome.ACCEPTED, true, value, exactValue, incumbent)
            }
        }
    }

    private fun analyticCandidate(sample: Sample, source: PreparedLinearSource, inverse: Boolean): Sample? {
        if (source.analyticFunctions.isEmpty() || stop()) return null
        val reals = DoubleArray(sample.numRealVars, sample::approximateRealValue)
        var changed = false
        for (function in source.analyticFunctions) {
            if (stop.stoppedAfter()) return null
            val target = source.view.columns[if (inverse) function.input else function.result]
            if (!Term.isReal(target)) continue
            val id = Term.realVar(target)
            val pinned = source.view.columns[if (inverse) function.result else function.input]
            val value = if (Term.isReal(pinned)) sample.approximateRealValue(Term.realVar(pinned))
            else sample.intValue(Term.intVar(pinned)).toDouble()
            val scale = function.base?.let { base ->
                val difference = (base - BigFraction.ONE).toDouble()
                if (abs(difference) < 0.5) ln1p(difference) else ln(base.toDouble())
            } ?: 1.0
            val proposed = when (function) {
                is SourceExponentialFunction -> if (inverse) {
                    ln(if (value > 0.0) value else (value + absoluteFeasibility) * 0.5) / scale
                } else exp(value * scale)
                is SourceLogarithmFunction -> if (inverse) exp(value * scale) else ln(value) / scale
                is SourceLogisticFunction -> if (inverse) {
                    val interior = when {
                        value <= 0.0 -> (value + absoluteFeasibility) * 0.5
                        value >= 1.0 -> 1.0 + (value - 1.0 - absoluteFeasibility) * 0.5
                        else -> value
                    }
                    ln(interior) - ln1p(-interior)
                } else {
                    val decay = exp(-abs(value))
                    (if (value < 0.0) decay else 1.0) / (1.0 + decay)
                }
                is SourceCircularFunction -> if (inverse) function.function.inverseNear(value, reals[id])
                else function.function.approximate(value)
                is SourceRationalPower -> function.approximateCoordinate(value, inverse)
            }
            if (!proposed.isFinite()) continue
            val halfSlack = absoluteFeasibility * 0.5
            val candidate = if (inverse) proposed else reals[id].coerceIn(proposed - halfSlack, proposed + halfSlack)
            if (candidate == reals[id]) continue
            reals[id] = candidate
            changed = true
        }
        return if (changed) sample.copy(reals = reals, exactReals = null) else null
    }

    private fun nominalAnalyticCandidate(sample: Sample, source: PreparedLinearSource): Sample? {
        if (source.quadratic?.hasSourceAnalyticFunction != true || stop()) return null
        val reals = DoubleArray(sample.numRealVars, sample::approximateRealValue)
        var changed = false
        for ((column, reference) in source.view.columns.withIndex()) {
            if (stop.stoppedAfter()) return null
            if (!Term.isReal(reference)) continue
            val variable = source.view.source.variableValues[column]
            val bound = variable.lower ?: continue
            if (bound != variable.upper) continue
            val value = bound.toDouble()
            val id = Term.realVar(reference)
            if (!value.isFinite() || value == reals[id]) continue
            reals[id] = value
            changed = true
        }
        return if (changed) sample.copy(reals = reals, exactReals = null) else null
    }

    private fun centerFunctionResults(leaf: Sample, point: DoubleArray, source: PreparedLinearSource): Sample? {
        if (source.functionReals.isEmpty() || stop()) return null
        val reals = point.copyOf(model.source.numRealVars)
        var changed = false
        for ((result, expected) in source.functionReals) {
            if (stop.stoppedAfter()) return null
            val midpoint = point[result] * 0.5 + point[expected] * 0.5
            if (!midpoint.isFinite() || midpoint == point[result]) continue
            reals[result] = midpoint
            changed = true
        }
        return if (changed) leaf.copy(reals = reals, exactReals = null) else null
    }

    private fun acceptSource(
        sample: Sample,
        checked: LinearSourceCheck.Accepted,
        source: PreparedLinearSource,
        checkStop: ExecutionControl,
    ): ConsiderResult {
        val witness = checked.witness
        val interval = witness.nonrationalObjectiveBounds
        val rational = witness.objective ?: BigFraction.ZERO
        val sourceValue = if (invocation.maximizeSourceObjective) {
            (interval?.lower ?: rational).negated()
        } else interval?.upper ?: rational
        val actual = sourceValue * source.view.objectiveScale
        val upper = actual.toOutwardUpperDouble()
        if (!upper.isFinite()) return ConsiderResult(ConsiderOutcome.REJECTED, false, feasible = true)
        val originalSample = source.originalNumericalSample(sample)
        return incumbentLock.withLock {
            checkedSourcePoint?.let { previous ->
                val comparison = compareSourceWitnessObjectives(witness, previous, checkStop)
                    ?: return@withLock ConsiderResult(ConsiderOutcome.REJECTED, false, feasible = true)
                if (if (invocation.maximizeSourceObjective) comparison <= 0 else comparison >= 0) {
                    return@withLock ConsiderResult(ConsiderOutcome.REJECTED, false, feasible = true)
                }
            }
            checkedSourcePoint = witness
            acceptLocked(originalSample, actual, upper)
            ConsiderResult(ConsiderOutcome.ACCEPTED, true, value, exactValue, incumbent)
        }
    }

    private fun acceptLocked(sample: Sample, actual: BigFraction, upper: Double) {
        incumbent = sample
        exactValue = actual
        value = upper
        if (objective != null) {
            val original = if (invocation.maximizeSourceObjective) actual.negated() else actual
            val sourceUnits = quadraticSource?.let { original * it.view.objectiveScale.reciprocal() } ?: original
            val exact = checkedSourcePoint?.checkedObjective ?: SourceValue.Rational(sourceUnits)
            publication.accepted(sample, exact)
        }
    }

    fun result(complete: Boolean): NumericalPolynomialResult {
        val semantics = invocation.source.semantics
        val stats = portfolioStats ?: sink.snapshot().mergedWith(spatialHelperStats)
        val point = incumbent?.let { OpenTheoryAssignment.Sampled(it.withSourceSemantics(semantics)) }
        val reason = when {
            sink.timedOut -> TerminationReason.Timeout
            native.stopped -> native.reason()
            stop() -> TerminationReason.Cancelled
            budget?.exhausted() == true -> TerminationReason.BudgetExhausted
            engine == FiniteEngine.LOCAL_SEARCH -> TerminationReason.BudgetExhausted
            else -> TerminationReason.RepresentationDeclined
        }
        if (objective == null) {
            val result = when {
                point != null -> OpenTheoryResult.Sat(point, stats, semantics)
                complete -> OpenTheoryResult.Unsat(stats, semantics)
                else -> OpenTheoryResult.Unknown(reason, stats, semantics)
            }
            return NumericalPolynomialResult.Satisfaction(
                PolynomialTheoryExecution(result, PolynomialTheoryStats(workSpent = native.work),
                    nativeWorkScope = "numerical-polynomial"))
        }
        val goal = exactValue
        val nonrational = checkedSourcePoint?.nonrationalObjectiveBounds != null
        val gapBound = closedBound.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(it) }
            ?.takeIf { goal != null && it < goal }
        val nonrationalBound = if (complete && nonrational) BigFraction.ofDouble(closedBound) else null
        val recession = unbounded?.takeUnless { stop() }
        val sourceRay = unboundedSource?.takeUnless { stop() }
        val factorRay = unboundedFactor?.takeUnless { stop() }
        val descent = recession?.let { (sample, ray) -> sample to checkNotNull(ray.base.objective) }
            ?: sourceRay?.let { it.sample to it.objective } ?: factorRay
        val result = when {
            descent != null -> OpenTheoryOptimum.Unbounded(
                OpenTheoryAssignment.Sampled(descent.first.withSourceSemantics(semantics)),
                descent.second, stats, semantics = semantics,
            )
            complete && point != null && goal != null && !nonrational ->
                OpenTheoryOptimum.Optimal(point, goal, stats, semantics = semantics, gapBound = gapBound)
            complete && point == null -> OpenTheoryOptimum.Infeasible(stats, semantics = semantics)
            else -> OpenTheoryOptimum.Bounded(point, goal.takeUnless { nonrational },
                if (nonrationalBound == null) reason else TerminationReason.SearchExhausted, stats,
                semantics = semantics)
        }
        return NumericalPolynomialResult.Optimization(OpenTheoryExecution.Optimize(result, OpenEvidence(
            publication = publication.latest,
            logisticRay = recession?.second,
            recessionDirection = sourceRay?.direction,
            nonrationalGapBound = nonrationalBound,
        )))
    }
}

// Opening a resumable walk only stores its seed. A short slice can stop before it initializes the assignment.
private class SeededWalk(
    private val handle: InstructionSlicedSearch,
    private val worker: PortfolioWorker,
    private val version: Long,
) : InstructionSlicedSearch by handle {
    private var consumed = false

    init {
        worker.observeLifecycle(PortfolioLifecycleKind.INCUMBENT_IMPORTED, version)
    }

    override fun runSlice(
        allowance: SliceAllowance,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? {
        val result = handle.runSlice(allowance, onIncumbent)
        if (!consumed && !handle.preparationPending &&
            (!handle.isDone || handle.chargedInstructions > 0 || result is MinimizeResult.WithSample)
        ) {
            consumed = true
            worker.observeLifecycle(PortfolioLifecycleKind.INCUMBENT_CONSUMED, version)
        }
        return result
    }

    override fun runSlice(
        global: ExecutionControl,
        sliceMillis: Long,
        sliceNodes: Long,
        onIncumbent: (MinimizeResult.WithSample) -> Unit,
    ): MinimizeResult? = runSlice(SliceAllowance(global, sliceMillis, sliceNodes), onIncumbent)
}

private fun linearAdmitsIntegerSlack(factor: Linear, absTol: Double, relTol: Double): Boolean {
    if (absTol >= 0.5 || relTol > 0.0) return true
    val storage = factor.storage as? LinearStorage.Int64 ?: return true
    if (storage.lowerDivisor != BIG_ONE || storage.upperDivisor != BIG_ONE) return true
    var maxAbs = NO_SCALING_MAX_MAGNITUDE
    for (k in 0 until storage.coefficients.size) {
        val a = abs(storage.coefficients.at(k).toDouble())
        if (a > maxAbs) maxAbs = a
    }
    return absTol * (2.0 * maxAbs) >= 0.5
}

private fun assumptionsAdmit(assumptions: Assumptions, sample: Sample): Boolean =
    checkPointRestrictions(sample, assumptions, ExecutionControl.Never) == null

private fun SourceRationalPower.approximateCoordinate(value: Double, inverse: Boolean): Double {
    val power = exponent.toDouble()
    if (value == 0.0 && power > 0.0) return 0.0
    if (value <= 0.0) return Double.NaN
    val logarithm = ln(value)
    return exp(if (inverse) logarithm / power else logarithm * power)
}

private fun buildLocalSearchProblem(
    reducedSource: Problem,
    presolvedBuild: SpatialBnbGraphBuild,
    quadraticSource: PreparedLinearSource?,
): Problem {
    val cols = presolvedBuild.graph.columns
    // Spatial presolve pins eliminated alias/product placeholder columns to [0, 0] after substituting them out;
    // never copy those placeholder pins back onto the uneliminated local-search problem.
    val eliminated = presolvedBuild.graph.eliminatedColumns()
    var tightenedReals = false
    val realLo = reducedSource.realLower.copyOf()
    val realHi = reducedSource.realUpper.copyOf()
    val realOffset = presolvedBuild.realOffset
    for (r in 0 until reducedSource.numRealVars) {
        val colIdx = realOffset + r
        if (colIdx !in cols.indices || eliminated[colIdx]) continue
        val col = cols[colIdx]
        val nextLo = maxOf(realLo[r], col.lower)
        val nextHi = minOf(realHi[r], col.upper)
        if (nextLo <= nextHi && (nextLo != realLo[r] || nextHi != realHi[r])) {
            realLo[r] = nextLo
            realHi[r] = nextHi
            tightenedReals = true
        }
    }
    var problem = if (tightenedReals) reducedSource.withRealBounds(realLo, realHi) else reducedSource
    val view = quadraticSource?.view ?: return problem
    val extra = ArrayList<Factor>()
    val nReals = problem.numRealVars
    for (expDef in view.exponentialCoordinates) {
        if (expDef.argument in 0 until nReals && expDef.result in 0 until nReals) {
            extra += RealFunction(RealFunction.Kind.EXP, expDef.argument, expDef.result)
        }
    }
    for (circDef in view.circularCoordinates) {
        if (circDef.argument in 0 until nReals && circDef.result in 0 until nReals) {
            val kind = when (circDef.function) {
                CircularFunction.SIN -> RealFunction.Kind.SIN
                CircularFunction.COS -> RealFunction.Kind.COS
                CircularFunction.TAN -> RealFunction.Kind.TAN
                CircularFunction.ASIN -> RealFunction.Kind.ASIN
                CircularFunction.ACOS -> RealFunction.Kind.ACOS
                CircularFunction.ATAN -> RealFunction.Kind.ATAN
            }
            extra += RealFunction(kind, circDef.argument, circDef.result)
        }
    }
    for (elemDef in view.elementaryCoordinates) {
        if (elemDef.argument in 0 until nReals && elemDef.result in 0 until nReals) {
            val kind = when (elemDef.function) {
                SourceElementaryFunction.LOGISTIC -> RealFunction.Kind.LOGISTIC
                SourceElementaryFunction.SINH -> RealFunction.Kind.SINH
                SourceElementaryFunction.COSH -> RealFunction.Kind.COSH
                SourceElementaryFunction.TANH -> RealFunction.Kind.TANH
                SourceElementaryFunction.ASINH -> RealFunction.Kind.ASINH
                SourceElementaryFunction.ACOSH -> RealFunction.Kind.ACOSH
                SourceElementaryFunction.ATANH -> RealFunction.Kind.ATANH
            }
            extra += RealFunction(kind, elemDef.argument, elemDef.result)
        }
    }
    val terms = view.columns
    for (fn in quadraticSource.quadratic?.functions.orEmpty()) {
        if (fn is SourceLogisticFunction && fn.input in terms.indices && fn.result in terms.indices) {
            val inTerm = terms[fn.input]
            val outTerm = terms[fn.result]
            if (Term.isReal(inTerm) && Term.isReal(outTerm)) {
                val inR = Term.realVar(inTerm)
                val outR = Term.realVar(outTerm)
                if (inR in 0 until nReals && outR in 0 until nReals) {
                    extra += RealFunction(RealFunction.Kind.LOGISTIC, inR, outR)
                }
            }
        }
    }
    return if (extra.isEmpty()) problem else problem.withAppendedFactors(extra)
}

private fun minimizedSearchObjective(objective: LinearObjective, maximize: Boolean): LinearObjective? =
    if (!maximize) {
        objective
    } else {
        objective.negatedOrNull() ?: objective.copy(constant = 0L).negatedOrNull()
    }
