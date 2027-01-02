package com.eignex.klause.solver.source
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceAnalyticFunction
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.semantic
import com.eignex.klause.lowering.LinearSourceView
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lp.finiteRelaxationSupported
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.theory.PolynomialTheoryRequest
import com.eignex.klause.source.SourceAttachment
import com.eignex.klause.stats.LpStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

internal class PreparedLinearSource(
    val view: LinearSourceView,
    val objective: LinearObjective?,
    val independentChecks: IndependentLinearSourceChecks? = null,
    // The user requested the exact tolerance envelope, and the solve decides that widened model exactly.
    val acceptedModelExact: Boolean = false,
    val quadratic: QuadraticSourceProblem? = null,
    val functionReals: List<Pair<Int, Int>> = emptyList(),
) {
    val analyticFunctions = quadratic?.functions.orEmpty().filterIsInstance<SourceAnalyticFunction>().filter {
        it !is SourceRationalPower || it.logarithmic
    }

    internal val hasNumericalAuxiliaries =
        view.columns.count(Term::isBool) != view.model.numBoolVars ||
            view.columns.count(Term::isInt) != view.model.numIntVars ||
            view.columns.count(Term::isReal) != view.model.numRealVars ||
            !quadratic?.functions.isNullOrEmpty() ||
            quadratic?.hasSourceRoot == true ||
            view.source.extensions.any { it is LinearSourceExtension.NonzeroCount }

    fun originalNumericalSample(sample: Sample): Sample {
        if (!hasNumericalAuxiliaries) return sample
        // Declarations use the leading IDs of each coordinate type, before selectors and lifted terms.
        val boolCount = view.columns.count(Term::isBool)
        val integerCount = view.columns.count(Term::isInt)
        val realCount = view.columns.size - boolCount - integerCount
        val exactInts = sample.exactInts?.take(integerCount)
        val integers = when {
            exactInts == null -> LongArray(integerCount, sample::intValue)
            exactInts.all { it.fitsLong() } -> LongArray(integerCount) { exactInts[it].toLongExact() }
            else -> LongArray(0)
        }
        return Sample(BooleanArray(boolCount, sample::boolValue), integers,
            DoubleArray(realCount, sample::approximateRealValue), sample.exactReals?.take(realCount), exactInts)
    }
}

internal class IndependentLinearSourceChecks(
    val projections: PreparedFactorProjections,
    val components: List<IndependentOpenComponent>,
)

internal fun PreparedLinearSource.workingGapTolerance(): OptimalityTolerance? {
    val policy = view.source.semantics.effective.optimalityTolerance ?: return null
    val absolute = policy.absolute.fraction() * view.objectiveScale
    return policy.copy(absolute = absolute.semantic())
}

internal fun prepareLinearSource(
    request: SourceSetupRequest,
    source: LinearSourceProblem,
    stop: ExecutionControl,
    onLpStats: ((LpStats) -> Unit)?,
    quadratic: QuadraticSourceProblem? = null,
): PreparedSourceInvocation {
    if (request.objective != null || request.quadraticObjective != null) {
        throw PipelineConfigException("a linear source binds its original affine objective in the source snapshot")
    }
    if (stop()) return request.declinedInvocation(stop)
    val semantics = source.semantics.effective
    val tolerance = semantics.feasibilityTolerance
    val explicitWorking = if (request.linearToleranceEnvelope) {
        require(semantics.format == SourceFormat.MPS && tolerance != null) {
            "linear tolerance envelopes require an MPS source"
        }
        require(source.extensions.isEmpty()) {
            "linear tolerance envelopes require a source without ordered sets or semi-ranges"
        }
        source.absoluteToleranceEnvelope(stop) ?: return request.declinedInvocation(stop)
    } else null
    val numerical = tolerance?.isExact == false
    val envelope = numerical && explicitWorking != null
    val binary64Text = numerical && semantics.format.hasLinearTextTolerance &&
        semantics.numericAuthority == NumericAuthority.BINARY64_LITERALS
    var consumedSlack = false
    val working = when {
        explicitWorking != null -> explicitWorking
        // Integer rounding reads binary64 numerals exactly, so it allows for their error first.
        binary64Text || (numerical && source.hasTypedIntegerRows) -> {
            val rounded = when {
                tolerance.relative == SemanticRational.ZERO -> source.withAbsoluteToleranceOnIntegers(stop)
                source.variableValues.any { it.integer } -> source.withRelativeToleranceOnIntegers(stop)
                else -> source.withRelativeToleranceOnConstantRows(stop)
            }
            consumedSlack = rounded != null && rounded !== source && tolerance.relative == SemanticRational.ZERO &&
                source.extensions.isEmpty() && source.variableValues.all { it.integer }
            (if (consumedSlack) rounded?.withConsumedSlack() else rounded) ?: return request.declinedInvocation(stop)
        }
        else -> source
    }
    val lowered = lowerLinearSource(
        working, request.source.settings, numerical && !envelope && !consumedSlack, stop,
        allowIntegralRealBounds = !binary64Text || envelope,
    ) ?: return request.declinedInvocation(stop)
    val baseView = lowered.retainOriginalSource(source)
    val view = baseView.withLinearAssumptions(request.linearAssumptions)
        ?: return PreparedSourceInvocation(request, SourceProblemRoute.Refuted, stop)
    val objective = view.objective?.toLinearObjective()
    val supported = view.model.finiteRowsSupported(exactIntegerRows = numerical)
    val finiteHeuristic = request.engine == FiniteEngine.LOCAL_SEARCH || request.engine == FiniteEngine.ALNS
    val mayRefute = !numerical && !finiteHeuristic
    val model = if (!supported && mayRefute) {
        view.model.withFactors(view.model.factors.take(view.constraintFactorCount))
    } else view.model
    val projections = if (supported || mayRefute) request.providers.prepare(model) else null
    val components = if (!supported && mayRefute) {
        requireNotNull(projections).independentOpenComponents(stop) { model.factors[it].finiteRowSupported() }
    } else emptyList()
    if (stop()) return request.declinedInvocation(stop)
    val prepared = PreparedLinearSource(view, objective,
        components?.takeIf { it.isNotEmpty() }?.let { IndependentLinearSourceChecks(requireNotNull(projections), it) },
        acceptedModelExact = envelope, quadratic = quadratic)
    if (!supported) {
        val reason = if (components == null) TerminationReason.BudgetExhausted else TerminationReason.Unsupported
        return request.declinedInvocation(stop, reason, linearSource = prepared)
    }
    val sense = source.objective?.sense ?: ObjectiveSense.MINIMIZE
    val openRealCounts = numerical && !finiteHeuristic && source.variableValues.any { !it.integer } &&
        source.extensions.any { it is LinearSourceExtension.NonzeroCount }
    // The lowered view takes the same route as any factor source; the source overlay only maps its results.
    val route = view.model.pipelineRoute(requireNotNull(projections), objective,
        sense == ObjectiveSense.MAXIMIZE, request.boundCancellation, stop, onLpStats = onLpStats,
        routePureRealToTheory = openRealCounts, numericalLp = numerical && !prepared.acceptedModelExact,
        routeLinearToTheory = openRealCounts)
    if (stop()) return request.declinedInvocation(stop)
    return PreparedSourceInvocation(request, prepared.bind(route), stop, prepared)
}

private val LinearSourceProblem.hasTypedIntegerRows: Boolean
    get() = semantics.effective.floats != null && variableValues.all { it.integer }

internal fun LinearSourceView.retainOriginalSource(
    original: LinearSourceProblem,
    count: Int = original.variableValues.size,
): LinearSourceView {
    if (source === original && count == columns.size) return this
    val hasPrivateColumns = count != columns.size
    val integerCount = if (hasPrivateColumns) (0 until count).count { original.variableValues[it].integer } else 0
    return LinearSourceView(
        original, model, objective,
        if (hasPrivateColumns) columns.copyOf(count) else columns,
        if (hasPrivateColumns) sourceIntegerCoordinates.take(integerCount) else sourceIntegerCoordinates,
        if (hasPrivateColumns) sourceRealCoordinates.take(count - integerCount) else sourceRealCoordinates,
        false, false, objectiveScale, constraintFactorCount, exponentialCoordinates, circularCoordinates,
        atan2Coordinates, elementaryCoordinates, sourceRowByFactor, sourceRowScaleByFactor,
        fixedConstantAuxIndex, fixedConstantAuxValue,
    )
}

internal fun PreparedLinearSource.bind(route: SourceProblemRoute): SourceProblemRoute {
    fun bound(plan: PreparedSourcePlan): PreparedSourcePlan =
        plan.withLinearSource(view.source, view.sourceIntegerCoordinates, view.sourceRealCoordinates, objective,
            identity = quadratic ?: view.source)
    return when (route) {
        is SourceProblemRoute.Finite -> route.copy(preparedPlan = bound(route.preparedPlan))

        is SourceProblemRoute.OpenTheory ->
            SourceProblemRoute.OpenTheory(route.request.withPreparedPlan(bound(route.request.preparedPlan)))

        is SourceProblemRoute.Polynomial -> route.copy(
            request = PolynomialTheoryRequest(
                route.request.problemOrNull,
                bound(route.preparedPlan),
            ),
        )

        is SourceProblemRoute.UnsupportedOpen -> route.copy(preparedPlan = bound(route.preparedPlan))

        is SourceProblemRoute.IntegerPolynomial, is SourceProblemRoute.Functions, is SourceProblemRoute.NativeSession,
        is SourceProblemRoute.Declined, SourceProblemRoute.Refuted -> route
    }
}

internal fun Problem.finiteRowsSupported(exactIntegerRows: Boolean): Boolean = factors.all {
    // Discrete tolerance rows have an exact finite check even when their optional LP projection underflows.
    (exactIntegerRows && it.variables.reals.isEmpty()) || it.finiteRowSupported()
}

private fun Factor.finiteRowSupported(): Boolean = when (this) {
    is Linear -> isReifiedIntegerRow || isImpliedIntegerRow || finiteRelaxationSupported()
    else -> true
}

internal val SourceFormat.hasLinearTextTolerance: Boolean
    get() = this == SourceFormat.MPS || this == SourceFormat.LP || this == SourceFormat.AMPL_NL
