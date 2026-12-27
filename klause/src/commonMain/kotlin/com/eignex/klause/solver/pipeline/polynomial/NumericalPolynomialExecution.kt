package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.transcendental.approximate
import com.eignex.klause.arithmetic.transcendental.inverseNear
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.SpatialBnbConfig
import com.eignex.klause.bnb.SpatialBnbGraphBuild
import com.eignex.klause.bnb.SpatialBnbGraphBuilder
import com.eignex.klause.bnb.SpatialBnbGraphResult
import com.eignex.klause.bnb.SpatialNumericalPresolve
import com.eignex.klause.bnb.SpatialNumericalPresolveResult
import com.eignex.klause.bnb.SpatialWitnessChecker
import com.eignex.klause.bnb.SpatialWitnessOutcome
import com.eignex.klause.bnb.linear.NumericalSourceRays
import com.eignex.klause.bnb.runNumericalSpatialBnb
import com.eignex.klause.bnb.toOutwardUpperDouble
import com.eignex.klause.bnb.trySolveDirectNumericalConvexQp
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.LinearStorage
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.ir.SourceExponentialFunction
import com.eignex.klause.ir.SourceLogarithmFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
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
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.finiteFactorPeer
import com.eignex.klause.solver.plan.hasFinitePeer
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
import com.eignex.klause.solver.validation.compareSourceWitnessObjectives
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.NO_SCALING_MAX_MAGNITUDE
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.exp
import kotlin.math.ln
import kotlin.math.ln1p
import kotlin.math.nextUp

internal fun executeNumericalPolynomial(
    invocation: PreparedSourceInvocation,
    polynomial: PolynomialTheoryRequest,
    prepared: PreparedSource,
    params: PolynomialTheoryParams,
    nodeBudget: NodeBudget?,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): NumericalPolynomialResult {
    val objective = invocation.workingLinearObjective
    if (invocation.request.engine in listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS) ||
        (invocation.operation == ExecutionOperation.OPTIMIZE && objective == null)
    ) return NumericalPolynomialResult.Unsupported

    val model = polynomial.resolvedModel()
    require(prepared.source === model.source) { "prepared numerical polynomial must match the resolved source" }
    val backtrack = params.strategy.backtrack.withAssumptions(params.strategy.assumptions)
    val budget = nodeBudget ?: backtrack.nodeBudget
    val native = QuadraticNativeScope(params, concurrent = false)
    val stop = native.numerical or backtrack.cancellation
    val sink = SolveStatsSink("numerical-polynomial", LpRoute.STANDALONE).apply { start() }
    val publication = SourcePublicationObserver(onAccepted)
    val numerical = NumericalPolynomialExecution(
        invocation, objective, polynomial.gapTolerance, budget, stop,
        model, prepared, sink, params, native, publication, bnbTuning, lpTuning,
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
    private val objective: LinearObjective?,
    private val tolerance: OptimalityTolerance?,
    private val budget: NodeBudget?,
    private val stop: ExecutionControl,
    private val model: SharedPolynomialModel,
    private val prepared: PreparedSource,
    private val sink: SolveStatsSink,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
    private val publication: SourcePublicationObserver,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
) {
    private val reducedSource = prepared.problem
    private val sign = if (invocation.maximizeSourceObjective) -1.0 else 1.0
    private val costs = objective?.realCoefficientValues?.let { values ->
        DoubleArray(values.size) { sign * values[it] }
    } ?: DoubleArray(0)
    private val absoluteGap = tolerance?.absolute?.let {
        BigFraction.of(it.numerator, it.denominator).toDouble()
    } ?: 0.0
    private val relativeGap = tolerance?.relative?.let {
        BigFraction.of(it.numerator, it.denominator).toDouble()
    } ?: 0.0
    private val quadraticSource = invocation.linearSource?.takeIf { it.quadratic != null }
    private val factorQuadratic = invocation.factorQuadratic
    private val logisticRecession = quadraticSource?.quadratic?.takeIf { objective != null }?.let {
        NumericalLogisticRecession.prepare(it, stop)
    }
    private var unbounded: Pair<Sample, CheckedLogisticSourceRay>? = null
    private var unboundedSource: CheckedQuadraticSourceRay? = null
    private var unboundedFactor: Pair<Sample, BigFraction>? = null
    private val acceptance = if (quadraticSource == null) {
        RealToleranceScope.of(factorQuadratic?.original ?: model.source)
    } else null
    private val feasibility = requireNotNull(model.source.semantics.effective.feasibilityTolerance)
    private val absoluteFeasibility by lazy(LazyThreadSafetyMode.NONE) {
        BigFraction.of(feasibility.absolute.numerator, feasibility.absolute.denominator).toDouble()
    }
    private val relativeFeasibility by lazy(LazyThreadSafetyMode.NONE) {
        BigFraction.of(feasibility.relative.numerator, feasibility.relative.denominator).toDouble()
    }
    private var incumbent: Sample? = null
    private var value = Double.POSITIVE_INFINITY
    private var exactValue: BigFraction? = null
    private var checkedSourcePoint: LinearSourceWitness? = null
    private var closedBound = Double.POSITIVE_INFINITY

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
                    ?: FactorProjectionProviders.Default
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
        val hasRebuilds = prepared.changed && !prepared.rebuild.isEmpty
        val retained = if (hasRebuilds) prepared.mapping.retainedCoordinates(stop) else null
        // Primary path: shared spatial branch-and-bound in BnbEngine (interleaves real-bound splits
        // with Boolean/integer splits without waiting for finite coordinates to be pinned).
        when (val built = SpatialBnbGraphBuilder.build(
            problem = reducedSource,
            objective = reducedObjective,
            maximize = invocation.maximizeSourceObjective,
            assumptions = backtrack.assumptions,
            view = quadraticSource?.view,
            quadratic = quadraticSource?.quadratic,
            functionReals = quadraticSource?.functionReals,
            stop = stop,
            toleranceSource = factorQuadratic?.original ?: model.source,
            sourceFactorIds = prepared.sourceFactorIds,
            retainedCoordinates = retained,
            hasCoordinateRebuilds = hasRebuilds,
        )) {
            SpatialBnbGraphResult.Infeasible -> return true
            is SpatialBnbGraphResult.Ready -> {
                val rawBuild = built.build
                val discreteSource = quadraticSource == null &&
                    (factorQuadratic?.original ?: model.source).numRealVars == 0
                val config = SpatialBnbConfig(
                    numericalMode = true,
                    feasibilityTolerance = absoluteFeasibility,
                    operatorResidualAbsTol = if (quadraticSource == null) absoluteFeasibility else 0.0,
                    operatorResidualRelTol = if (quadraticSource == null) relativeFeasibility else 0.0,
                    absoluteGap = absoluteGap,
                    relativeGap = relativeGap,
                    optimalityTolerance = tolerance,
                    satisfactionOnly = objective == null,
                    discreteSource = discreteSource,
                    tuning = bnbTuning,
                    lpEngineTuning = lpTuning.engine,
                    cutTuning = lpTuning.cut,
                )
                fun makeChecker(targetBuild: SpatialBnbGraphBuild) =
                    SpatialWitnessChecker { point, _, checkStop ->
                        val rawSample = targetBuild.toSample(point, config.integralityTolerance)
                            ?: return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                        val sample = reconstruct(rawSample)
                            ?: return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                        if (discrete != null) {
                            when (discrete.check(Candidate(sample, Unit), checkStop, backtrack.assumptions)) {
                                is Verification.Accepted -> Unit
                                is Verification.Rejected -> return@SpatialWitnessChecker if (discreteSource) {
                                    SpatialWitnessOutcome.Refuted
                                } else {
                                    SpatialWitnessOutcome.Rejected
                                }
                                is Verification.Indeterminate ->
                                    return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                            }
                        } else if (!assumptionsAdmit(backtrack.assumptions, sample)) {
                            return@SpatialWitnessChecker SpatialWitnessOutcome.Rejected
                        }
                        val reals = DoubleArray(model.source.numRealVars) { sample.approximateRealValue(it) }
                        val before = incumbent
                        val beforeVal = value
                        val outcome = consider(sample, reals, discreteSource)
                        if (outcome == ConsiderOutcome.ACCEPTED || incumbent !== before || value < beforeVal) {
                            val best = incumbent ?: sample
                            SpatialWitnessOutcome.Accepted(
                                objective = if (objective == null) 0.0 else value,
                                exactObjective = exactValue,
                                witness = best,
                            )
                        } else if (outcome == ConsiderOutcome.REFUTED && discreteSource) {
                            SpatialWitnessOutcome.Refuted
                        } else {
                            SpatialWitnessOutcome.Rejected
                        }
                    }

                val hasOpSlack = config.operatorResidualAbsTol > 0.0 || config.operatorResidualRelTol > 0.0

                fun tryDirectConvexQp(targetBuild: SpatialBnbGraphBuild): Boolean {
                    if (objective == null || stop()) return false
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
                        tuning = bnbTuning,
                    )
                ) {
                    SpatialNumericalPresolveResult.Infeasible -> return true
                    is SpatialNumericalPresolveResult.Reduced ->
                        if (pre.graph === rawBuild.graph) rawBuild else rawBuild.copy(graph = pre.graph)
                }

                // Re-try direct convex QP if presolve eliminated linear aliases (e.g. turning Product into Square).
                if (presolvedBuild.graph.eliminatedLinearDefs.size > rawBuild.graph.eliminatedLinearDefs.size &&
                    tryDirectConvexQp(presolvedBuild)
                ) {
                    return true
                }

                val build = presolvedBuild.withNumericalQuadraticReformulation(
                    stop, bnbTuning.spatialQuadraticReformulationMaxEigenDim, hasOperatorSlack = hasOpSlack,
                )
                val checker = makeChecker(build)
                val quadraticRays = if (quadraticSource != null && objective != null) {
                    val quad = checkNotNull(quadraticSource.quadratic)
                    NumericalQuadraticRays(
                        source = quadraticSource,
                        quadratic = quad,
                        build = build,
                        policy = feasibility,
                        lpTuning = lpTuning,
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
                    val minimized = if (invocation.maximizeSourceObjective) objective.negated() else objective
                    NumericalSourceRays(model.source, minimized, feasibility, lpTuning) { id ->
                        backtrack.assumptions.intValueOrNull(id) != null
                    }.takeIf { it.mayDescend }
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
                                    confirmed = unbounded
                                }
                            }
                        }
                        if (confirmed == null && quadraticRays != null) {
                            quadraticRays.check(primal, direction, incumbent, checkStop)?.let { checked ->
                                unboundedSource = checked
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
                            unboundedFactor
                        } else null
                    }
                    else -> null
                }
                val terminal = runNumericalSpatialBnb(
                    build = build,
                    bakedFinite = baked,
                    backtrack = backtrack,
                    sink = sink,
                    config = config,
                    witnessChecker = checker,
                    checkUnboundedRay = rayChecker,
                    extraPrimalProposals = null,
                    stop = stop,
                    externalCutoff = { value },
                    externalExactCutoff = { exactValue },
                )
                if (terminal != null) {
                    return when (terminal) {
                        is BnbTerminal.Optimal -> {
                            val bound = if (terminal.gapClosed && terminal.dualBound.isFinite()) {
                                terminal.dualBound
                            } else if (terminal.dualBound.isFinite() && terminal.dualBound < terminal.objective) {
                                terminal.dualBound
                            } else {
                                terminal.objective
                            }
                            if (bound.isFinite()) closedBound = minOf(closedBound, bound)
                            true
                        }
                        BnbTerminal.Infeasible -> true
                        is BnbTerminal.ExhaustedByCutoff -> {
                            if (terminal.dualBound.isFinite()) closedBound = minOf(closedBound, terminal.dualBound)
                            true
                        }
                        is BnbTerminal.Unbounded -> false
                        is BnbTerminal.Stopped -> false
                    }
                }
                return false
            }
            SpatialBnbGraphResult.Unsupported -> return false
        }
    }

    private fun closesDirectQpGap(
        incumbentObj: Double,
        exactIncumbent: BigFraction?,
        dualBound: Double,
    ): Boolean {
        val inc = exactIncumbent ?: BigFraction.ofDouble(incumbentObj) ?: return false
        val bnd = BigFraction.ofDouble(dualBound) ?: return false
        val tol = tolerance
        if (tol != null) return tol.closesGap(inc, bnd)
        if (bnd >= inc) return true
        val absGap = BigFraction.ofDouble(absoluteGap) ?: BigFraction.ZERO
        val relGap = BigFraction.ofDouble(relativeGap) ?: BigFraction.ZERO
        if (absGap.isZero && relGap.isZero) return false
        val incMag = if (inc.signum() < 0) inc.negated() else inc
        val relTerm = relGap * incMag
        val gap = if (absGap >= relTerm) absGap else relTerm
        return bnd >= inc - gap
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
        unbounded = sample to checked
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
        if (requireNotNull(acceptance).verify(checkProblem, projected, feasibility, checkStop, integerRows = false)
                !is Verification.Accepted
        ) {
            return false
        }
        if (!directions.descendFrom(anchor, checkStop)) return false
        val sourceValue = factor?.evaluateExact(projected, checkStop) ?: objective?.evaluateExact(anchor)
            ?: return false
        val minimized = if (invocation.maximizeSourceObjective) sourceValue.negated() else sourceValue
        val upper = minimized.toOutwardUpperDouble()
        if (!upper.isFinite()) return false
        accept(projected, minimized, upper)
        unboundedFactor = projected to sourceValue
        return true
    }

    private enum class ConsiderOutcome { ACCEPTED, REJECTED, REFUTED }

    private fun consider(leaf: Sample, point: DoubleArray, discreteSource: Boolean): ConsiderOutcome {
        val sample = leaf.copy(reals = point.copyOf(model.source.numRealVars), exactReals = null)
        val source = quadraticSource
        if (source != null) {
            val checked = source.check(sample, stop) as? LinearSourceCheck.Accepted
            if (checked != null) {
                return if (acceptSource(sample, checked, source)) ConsiderOutcome.ACCEPTED else ConsiderOutcome.REJECTED
            }
            val guided = analyticCandidate(sample, source, inverse = true)
                ?: nominalAnalyticCandidate(sample, source)
            if (guided != null) {
                val candidate = source.check(guided, stop) as? LinearSourceCheck.Accepted
                if (candidate != null) {
                    return if (acceptSource(guided, candidate, source)) ConsiderOutcome.ACCEPTED
                    else ConsiderOutcome.REJECTED
                }
            }
            val forward = analyticCandidate(sample, source, inverse = false)
            if (forward != null) {
                val candidate = source.check(forward, stop) as? LinearSourceCheck.Accepted
                if (candidate != null) {
                    return if (acceptSource(forward, candidate, source)) ConsiderOutcome.ACCEPTED
                    else ConsiderOutcome.REJECTED
                }
            }
            val centered = centerFunctionResults(leaf, point, source) ?: return ConsiderOutcome.REJECTED
            val centeredCheck = source.check(centered, stop) as? LinearSourceCheck.Accepted
                ?: return ConsiderOutcome.REJECTED
            return if (acceptSource(centered, centeredCheck, source)) ConsiderOutcome.ACCEPTED
            else ConsiderOutcome.REJECTED
        }
        val factor = factorQuadratic
        if (factor != null) return considerFactorQuadratic(sample, factor, discreteSource)
        val goal = (objective?.evaluate(sample) ?: 0.0) * sign
        if (!goal.isFinite() || goal >= value) return ConsiderOutcome.REJECTED
        if (requireNotNull(acceptance).verify(model.source, sample, feasibility, stop, integerRows = false)
                !is Verification.Accepted
        ) {
            return ConsiderOutcome.REJECTED
        }
        return if (accept(sample, requireNotNull(BigFraction.ofDouble(goal)), goal)) ConsiderOutcome.ACCEPTED
        else ConsiderOutcome.REJECTED
    }

    private fun considerFactorQuadratic(
        sample: Sample,
        factor: PreparedFactorQuadratic,
        discreteSource: Boolean,
    ): ConsiderOutcome {
        val projected = factor.projectSample(sample)
        val originalValue = factor.evaluateExact(projected, stop) ?: return ConsiderOutcome.REJECTED
        val minimized = if (invocation.maximizeSourceObjective) originalValue.negated() else originalValue
        val upper = minimized.toOutwardUpperDouble()
        if (!upper.isFinite()) return ConsiderOutcome.REJECTED
        val standing = exactValue
        val worse = standing != null && minimized >= standing
        if (worse && !discreteSource) return ConsiderOutcome.REJECTED
        val checked = requireNotNull(acceptance).verify(
            factor.original, projected, feasibility, stop, integerRows = false,
        )
        when (checked) {
            is Verification.Accepted -> Unit
            is Verification.Rejected -> return ConsiderOutcome.REFUTED
            is Verification.Indeterminate -> return ConsiderOutcome.REJECTED
        }
        if (worse) return ConsiderOutcome.REFUTED
        return if (accept(projected, minimized, upper)) ConsiderOutcome.ACCEPTED else ConsiderOutcome.REJECTED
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
            val value = BigFraction.of(bound.numerator, bound.denominator).toDouble()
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
    ): Boolean {
        val witness = checked.witness
        checkedSourcePoint?.let { previous ->
            val comparison = compareSourceWitnessObjectives(witness, previous, stop) ?: return false
            if (if (invocation.maximizeSourceObjective) comparison <= 0 else comparison >= 0) return false
        }
        val interval = witness.nonrationalObjectiveBounds
        val rational = witness.objective ?: BigFraction.ZERO
        val sourceValue = if (invocation.maximizeSourceObjective) {
            (interval?.lower ?: rational).negated()
        } else interval?.upper ?: rational
        val actual = sourceValue * source.view.objectiveScale
        val rounded = actual.toDouble()
        val dyadic = BigFraction.ofDouble(rounded) ?: return false
        val upper = if (dyadic < actual) rounded.nextUp() else rounded
        if (!upper.isFinite()) return false
        checkedSourcePoint = witness
        return accept(source.originalNumericalSample(sample), actual, upper)
    }

    private fun accept(sample: Sample, actual: BigFraction, upper: Double): Boolean {
        incumbent = sample
        exactValue = actual
        value = upper
        if (objective != null) {
            val original = if (invocation.maximizeSourceObjective) actual.negated() else actual
            val sourceUnits = quadraticSource?.let { original * it.view.objectiveScale.reciprocal() } ?: original
            val exact = checkedSourcePoint?.checkedObjective ?: SourceValue.Rational(sourceUnits)
            publication.accepted(sample, exact)
        }
        return objective == null
    }

    fun result(complete: Boolean): NumericalPolynomialResult {
        val semantics = invocation.source.semantics
        val stats = sink.snapshot()
        val point = incumbent?.let { OpenTheoryAssignment.Sampled(it.withSourceSemantics(semantics)) }
        val reason = when {
            sink.timedOut -> TerminationReason.Timeout
            native.stopped -> native.reason()
            stop() -> TerminationReason.Cancelled
            budget?.exhausted() == true -> TerminationReason.BudgetExhausted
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
        val result = when {
            recession != null -> OpenTheoryOptimum.Unbounded(
                OpenTheoryAssignment.Sampled(recession.first.withSourceSemantics(semantics)),
                checkNotNull(recession.second.base.objective), stats, semantics = semantics,
            )
            sourceRay != null -> OpenTheoryOptimum.Unbounded(
                OpenTheoryAssignment.Sampled(sourceRay.sample.withSourceSemantics(semantics)),
                sourceRay.objective, stats, semantics = semantics,
            )
            factorRay != null -> OpenTheoryOptimum.Unbounded(
                OpenTheoryAssignment.Sampled(factorRay.first.withSourceSemantics(semantics)),
                factorRay.second, stats, semantics = semantics,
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

private fun assumptionsAdmit(assumptions: Assumptions, sample: Sample): Boolean {
    for (i in assumptions.boolKeys.indices) {
        if (sample.boolValue(assumptions.boolKeys[i]) != assumptions.boolValues[i]) return false
    }
    for (i in assumptions.intKeys.indices) {
        if (sample.intValue(assumptions.intKeys[i]) != assumptions.intValues[i]) return false
    }
    if (!assumptions.deductions.isEmpty) {
        for (i in 0 until sample.numIntVars) {
            if (!assumptions.deductions.admitsInt(i, sample.intValue(i))) return false
        }
    }
    return true
}

private fun SourceRationalPower.approximateCoordinate(value: Double, inverse: Boolean): Double {
    val power = exponent.toDouble()
    if (value == 0.0 && power > 0.0) return 0.0
    if (value <= 0.0) return Double.NaN
    val logarithm = ln(value)
    return exp(if (inverse) logarithm / power else logarithm * power)
}
