package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.arithmetic.ExactLinear
import com.eignex.klause.factor.arithmetic.ExactLinearInterval
import com.eignex.klause.factor.arithmetic.LinearIndicator
import com.eignex.klause.factor.arithmetic.LinearIntervalIndicator
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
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
import com.eignex.klause.lowering.LinearSourceView
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lp.finiteRelaxationSupported
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.result.LpStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact

internal class PreparedLinearSource(
    val view: LinearSourceView,
    val objective: LinearObjective?,
    val claimsCoverTolerance: Boolean,
    val acceptedObjectiveBound: BigFraction?,
    val independentChecks: IndependentLinearSourceChecks? = null,
    // A requested envelope is the exact model the solve decides. One the tolerance alone implies is a widening the
    // numerical solve reads within its tolerances like any other working model.
    val acceptedModelExact: Boolean = false,
    val toleranceEnvelope: Boolean = false,
    val quadratic: QuadraticSourceProblem? = null,
    val functionReals: List<Pair<Int, Int>> = emptyList(),
    val workingToleranceDeclarations: List<LinearSourceVariable>? = null,
    val recoverNumericalBoundary: Boolean = false,
) {
    val analyticFunctions = quadratic?.functions.orEmpty().filterIsInstance<SourceAnalyticFunction>().filter {
        it !is SourceRationalPower || it.logarithmic
    }

    private val hasNumericalAuxiliaries =
        workingToleranceDeclarations != null || !quadratic?.functions.isNullOrEmpty() ||
            quadratic?.hasSourceRoot == true || view.source.extensions.any { it is LinearSourceExtension.NonzeroCount }

    fun originalNumericalSample(sample: Sample): Sample {
        if (!hasNumericalAuxiliaries) return sample
        // Declarations use the leading IDs of each coordinate type, before selectors and lifted terms.
        val integerCount = view.columns.count(Term::isInt)
        val realCount = view.columns.size - integerCount
        val exactInts = sample.exactInts?.take(integerCount)
        val integers = when {
            exactInts == null -> LongArray(integerCount, sample::intValue)
            exactInts.all { it.fitsLong() } -> LongArray(integerCount) { exactInts[it].toLongExact() }
            else -> LongArray(0)
        }
        return Sample(BooleanArray(0), integers, DoubleArray(realCount, sample::approximateRealValue),
            sample.exactReals?.take(realCount), exactInts)
    }
}

internal class IndependentLinearSourceChecks(
    val projections: PreparedFactorProjections,
    val components: List<IndependentOpenComponent>,
)

internal fun PreparedLinearSource.workingGapTolerance(): OptimalityTolerance? {
    val policy = view.source.semantics.effective.optimalityTolerance ?: return null
    val absolute = BigFraction.of(policy.absolute.numerator, policy.absolute.denominator) * view.objectiveScale
    return policy.copy(absolute = SemanticRational.of(absolute.num, absolute.den))
}

internal fun prepareLinearSource(
    request: SourceSetupRequest,
    source: LinearSourceProblem,
    stop: ExecutionControl,
    onLpStats: ((LpStats) -> Unit)?,
    quadratic: QuadraticSourceProblem? = null,
): SourceRouteSelection {
    if (request.objective != null || request.quadraticObjective != null) {
        throw PipelineConfigException("a linear source binds its original affine objective in the source snapshot")
    }
    fun interrupted(): SourceRouteSelection =
        SourceRouteSelection(request, SourceProblemRoute.NativeFormula(null), stop)
    if (stop()) return interrupted()
    val semantics = source.semantics.effective
    val tolerance = semantics.feasibilityTolerance
    val explicitWorking = if (request.linearToleranceEnvelope) {
        require(semantics.format == SourceFormat.MPS && tolerance != null) {
            "linear tolerance envelopes require an MPS source"
        }
        require(source.extensions.isEmpty()) {
            "linear tolerance envelopes require a source without ordered sets or semi-ranges"
        }
        source.absoluteToleranceEnvelope(stop) ?: return interrupted()
    } else null
    val numerical = tolerance?.isExact == false
    val qualification = if (numerical) source.toleranceQualification(stop) else null
    val covers = !numerical || qualification?.verify() == true
    val acceptedBound = if (covers || source.objective == null) null else qualification?.objectiveBound()
    if (stop()) return interrupted()
    val binary64Text = semantics.format.hasLinearTextTolerance &&
        semantics.numericAuthority == NumericAuthority.BINARY64_LITERALS
    val integerEnvelope = source.extensions.isEmpty() && !covers && tolerance.relative == SemanticRational.ZERO &&
        (source.hasTypedIntegerRows || (binary64Text && source.variableValues.all { it.integer }))
    val relativeIntegerRows = binary64Text && !covers && tolerance.relative != SemanticRational.ZERO &&
        source.variableValues.any { it.integer }
    val needsSemiBands = numerical && source.extensions.any { extension ->
        stop.charge(1L)
        if (stop()) return interrupted()
        extension is LinearSourceExtension.SemiRange && !source.variableValues[extension.column].integer
    }
    val needsExtensionBands = needsSemiBands || (source.countNeedsSourceBands(tolerance, stop) ?: return interrupted())
    val envelope = numerical && (explicitWorking != null || integerEnvelope)
    val working = when {
        explicitWorking != null -> explicitWorking
        needsExtensionBands -> source.numericalSourceBands(source, stop) ?: return interrupted()
        integerEnvelope -> source.absoluteToleranceEnvelope(stop) ?: return interrupted()
        relativeIntegerRows -> source.withRelativeToleranceOnIntegers(stop) ?: return interrupted()
        binary64Text && !covers -> {
            val projected = if (tolerance.relative == SemanticRational.ZERO) {
                source.withAbsoluteToleranceOnIntegers(stop)
            } else source.withRelativeToleranceOnConstantRows(stop)
            projected ?: return interrupted()
        }
        else -> source
    }
    val lowered = lowerLinearSource(
        working, request.source.settings, numerical && !envelope, stop,
        allowIntegralRealBounds = !binary64Text || covers || envelope,
    ) ?: return interrupted()
    val view = lowered.retainOriginalSource(source)
    val objective = view.objective?.toLinearObjective()
    val supported = view.model.finiteRowsSupported(integerEnvelope || relativeIntegerRows)
    val finiteHeuristic = request.engine == FiniteEngine.LOCAL_SEARCH || request.engine == FiniteEngine.ALNS
    val mayRefute = !numerical && !finiteHeuristic
    val model = if (!supported && mayRefute) {
        view.model.withFactors(view.model.factors.take(view.constraintFactorCount))
    } else view.model
    val projections = if (supported || mayRefute) request.providers.prepare(model) else null
    val components = if (!supported && mayRefute) {
        requireNotNull(projections).independentOpenComponents(stop) { model.factors[it].finiteRowSupported() }
    } else emptyList()
    if (stop()) return interrupted()
    val prepared = PreparedLinearSource(view, objective, covers, acceptedBound,
        components?.takeIf { it.isNotEmpty() }?.let { IndependentLinearSourceChecks(requireNotNull(projections), it) },
        acceptedModelExact = envelope && explicitWorking != null && lowered.exact, toleranceEnvelope = envelope,
        quadratic = quadratic,
        workingToleranceDeclarations = working.variableValues.takeIf { needsExtensionBands },
        recoverNumericalBoundary = needsSemiBands)
    if (!supported) {
        return SourceRouteSelection(request,
            SourceProblemRoute.NativeFormula(null,
                if (components == null) TerminationReason.BudgetExhausted else TerminationReason.Unsupported),
            stop, prepared)
    }
    val sense = source.objective?.sense ?: ObjectiveSense.MINIMIZE
    val openExtensions = needsExtensionBands && !finiteHeuristic && source.variableValues.any { !it.integer }
    // The lowered view takes the same route as any factor source; the source overlay only qualifies its claims.
    // Source bands can admit zero or nonzero values outside the nominal rows and declarations.
    val route = view.model.pipelineRoute(requireNotNull(projections), objective,
        sense == ObjectiveSense.MAXIMIZE, request.boundCancellation or stop, stop, onLpStats = onLpStats,
        routePureRealToTheory = openExtensions, numericalLp = numerical && !prepared.acceptedModelExact,
        routeLinearToTheory = openExtensions)
    if (stop()) return interrupted()
    return SourceRouteSelection(request, prepared.bind(route), stop, prepared)
}

internal val LinearSourceProblem.hasTypedIntegerRows: Boolean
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
        atan2Coordinates,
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

        is SourceProblemRoute.PolynomialTheory -> route.copy(
            request = PolynomialTheoryRequest(
                route.request.problem,
                bound(route.preparedPlan),
            ),
        )

        is SourceProblemRoute.UnsupportedOpen -> route.copy(preparedPlan = bound(route.preparedPlan))

        is SourceProblemRoute.NativeFormula, SourceProblemRoute.Refuted -> route
    }
}

internal fun Problem.finiteRowsSupported(exactIntegerRows: Boolean): Boolean = factors.all {
    // Discrete tolerance rows have an exact finite check even when their optional LP projection underflows.
    (exactIntegerRows && it.variables.reals.isEmpty()) || it.finiteRowSupported()
}

private fun Factor.finiteRowSupported(): Boolean = when (this) {
    is ExactLinear -> finiteRelaxationSupported()
    is ExactLinearInterval -> finiteRelaxationSupported()
    is LinearIndicator -> row.finiteRelaxationSupported()
    is LinearIntervalIndicator -> row.finiteRelaxationSupported()
    else -> true
}

internal val SourceFormat.hasLinearTextTolerance: Boolean
    get() = this == SourceFormat.MPS || this == SourceFormat.LP || this == SourceFormat.AMPL_NL
