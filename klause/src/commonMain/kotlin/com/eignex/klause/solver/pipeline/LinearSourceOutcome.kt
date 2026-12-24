package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.Term
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.solver.objective.gapAllowance
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.linearRational
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.solver.validation.capturedSourceSlack
import com.eignex.klause.solver.validation.checkLinearSourceRecession
import com.eignex.klause.solver.validation.compareSourceWitnessObjectives
import com.eignex.klause.solver.validation.withinOptimalityGap
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Conclusion about the original source under its captured tolerance policy. */
enum class LinearSourceConclusion {
    /** No accepted source conclusion is available. */
    UNKNOWN,

    /** An original-source point is accepted. */
    SATISFIABLE,

    /** An accepted source point is optimal, as proved exactly or declared by a numerical solve. */
    OPTIMAL,

    /** The source is infeasible, as proved exactly or declared by a numerical solve. */
    UNSATISFIABLE,

    /** A checked source trajectory improves the original objective without limit. */
    UNBOUNDED,

    /** A checked original-source objective limit is unattained. */
    LIMIT,
}

/** Immutable original-unit result beside the complete retained native result. */
class LinearSourceOutcome internal constructor(
    /** Affine portion of the original source snapshot. */
    val source: LinearSourceProblem,
    /** Accepted original declaration coordinates and objective, if one was checked. */
    val incumbent: LinearSourceWitness?,
    /** Native conclusion in its own retained model scope. */
    val nativeConclusion: LinearSourceConclusion,
    /** Conclusion about the original source. */
    val conclusion: LinearSourceConclusion,
    /** Whether the native view retains the nominal rational source exactly. */
    val nominalSourceExact: Boolean,
    /** Whether nominal constraints retain source feasibility independently of objective projection. */
    val nominalConstraintsExact: Boolean,
    /** Whether the native terminal covers the whole nominal source rather than supplied conditions. */
    val nativeClaimsUnrestricted: Boolean,
    /** Positive multiplier from original objective units to the retained working objective. */
    val objectiveScale: BigFraction,
    /** Native global bound with its model scope; independent proof validation is separate. */
    val nativeObjectiveBound: LinearSourceBound? = null,
    /**
     * Proved original-unit objective bound of an [LinearSourceConclusion.OPTIMAL] [incumbent] that lies within the
     * source optimality gap of it, a lower bound when minimizing and an upper bound when maximizing; null for an
     * exact optimum or another conclusion.
     */
    val gapBound: BigFraction? = null,
    /**
     * Proved original-unit bound of a native optimum that holds only within the optimality gap, in the source
     * direction, whether or not the source outcome confirms it; null for an exact native optimum or none.
     */
    val nativeGapBound: BigFraction? = null,
    /** Captured quadratic source, when the result belongs to one. */
    val quadraticSource: QuadraticSourceProblem? = null,
) {
    /** Whether terminal statuses rest on numerical deductions rather than exact ones. */
    val numericalClaims: Boolean get() = source.semantics.effective.feasibilityTolerance?.isExact == false
}

internal fun executeLinearSource(
    request: SourceExecutionRequest,
    callbacks: SourceExecutionCallbacks,
    execute: (
        SourceExecutionRequest,
        SourceExecutionCallbacks,
        ((ExecutionControl, Boolean) -> Unit)?,
    ) -> SourceExecutionResult,
): SourceExecutionResult {
    val invocation = request.invocation
    val prepared = requireNotNull(invocation.linearSource)
    val polynomialRoute = invocation.engineRoute is SourceProblemRoute.PolynomialTheory
    var stop = invocation.cancellation or request.theory.cancellation or request.theory.timeout or
        request.polynomial.cancellation or request.polynomial.timeout
    var incumbent: LinearSourceWitness? = null
    fun accept(check: LinearSourceCheck): LinearSourceWitness? {
        val point = (check as? LinearSourceCheck.Accepted)?.witness ?: return null
        val old = incumbent
        val value = point.checkedObjective
        if (old != null) {
            if (value == null && point.values == old.values) return null
            if (value != null && old.checkedObjective != null) {
                val comparison = compareSourceWitnessObjectives(point, old, stop) ?: return null
                if (if (invocation.maximizeSourceObjective) comparison <= 0 else comparison >= 0) return null
            }
        }
        incumbent = point
        callbacks.onLinearSourceIncumbent?.invoke(point)
        return point
    }
    val observed = SourceExecutionCallbacks(
        finite = FiniteSolveCallbacks(
            { sample -> if (accept(prepared.check(sample, stop)) != null) callbacks.finite.onSample(sample) },
            { improvement ->
                if (accept(prepared.check(improvement.sample, stop)) != null) {
                    callbacks.finite.onImprovement(improvement)
                }
            },
        ),
        onLinearIncumbent = { publication ->
            if (accept(prepared.check(publication.sample, stop)) != null) {
                callbacks.onLinearIncumbent?.invoke(publication)
            }
        },
        onQuadraticIncumbent = { publication ->
            if (accept(prepared.check(publication.incumbent.sample, stop)) != null) {
                callbacks.onQuadraticIncumbent?.invoke(publication)
            }
        },
    )
    var finiteUnrestricted = true
    val result = execute(request, observed) { scope, unrestricted ->
        stop = stop or scope
        finiteUnrestricted = unrestricted
    }
    var native = LinearSourceConclusion.UNKNOWN
    var nativeOptimalValue: BigFraction? = null
    var nativeOptimum: LinearSourceWitness? = null
    var nativeNonrationalOptimum = false
    // A native optimum's proved gap bound in original units, minimization direction; null for an exact optimum.
    var nativeGapBound: BigFraction? = null
    var unboundedBaseCovered = false
    var unboundedSourceRay = false
    val numerical = prepared.view.source.semantics.effective.feasibilityTolerance?.isExact == false
    fun coversUnboundedBase(point: LinearSourceWitness?): Boolean =
        point != null && (prepared.acceptedModelExact || (prepared.view.exact && point.exact))
    fun checked(check: LinearSourceCheck): LinearSourceWitness? {
        accept(check)
        return (check as? LinearSourceCheck.Accepted)?.witness
    }
    fun sample(sample: Sample?): LinearSourceWitness? = sample?.let { checked(prepared.check(it, stop)) }
    fun assignment(assignment: OpenTheoryAssignment?): LinearSourceWitness? =
        assignment?.let { checked(prepared.check(it, stop)) }
    fun linear(result: com.eignex.klause.result.LinearOptimizationResult) {
        val point = sample(result.incumbent)
        if (result.gapClosed) {
            native = LinearSourceConclusion.OPTIMAL
            nativeOptimum = point
            nativeOptimalValue = result.value
            val bound = ((result.bound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
            nativeGapBound = bound?.let {
                (if (result.scope.objective?.sense == ObjectiveSense.MAXIMIZE) it.negated() else it) *
                    prepared.view.objectiveScale.reciprocal()
            }
            return
        }
        native = when (val claim = result.terminal?.claim) {
            is SourceClaim.Optimal -> {
                nativeOptimum = point
                nativeOptimalValue = when (val value = claim.value) {
                    is SourceValue.Rational -> value.value
                    is SourceValue.Algebraic -> value.value.linearRational()
                    is SourceValue.Extension -> null
                }
                LinearSourceConclusion.OPTIMAL
            }

            SourceClaim.Refutation -> LinearSourceConclusion.UNSATISFIABLE

            is SourceClaim.Limit -> LinearSourceConclusion.LIMIT

            is SourceClaim.Unbounded -> {
                val point = (prepared.check(claim.sample, stop) as? LinearSourceCheck.Accepted)?.witness
                unboundedBaseCovered = coversUnboundedBase(point)
                LinearSourceConclusion.UNBOUNDED
            }

            is SourceClaim.Ray -> {
                val base = (prepared.check(claim.sample, stop) as? LinearSourceCheck.Accepted)?.witness
                unboundedBaseCovered = coversUnboundedBase(base)
                unboundedSourceRay = base != null &&
                    checkLinearSourceRecession(base, prepared.sourceRay(claim), stop, withinRounding = numerical)
                LinearSourceConclusion.UNBOUNDED
            }

            else -> if (result.incumbent != null) LinearSourceConclusion.SATISFIABLE else LinearSourceConclusion.UNKNOWN
        }
    }
    when (result) {
        is SourceExecutionResult.Prepared -> return result
        is SourceExecutionResult.Finite -> (result.result.outcome as? FiniteSolveOutcome.Completed)?.let { completed ->
            val point = sample(completed.bestSample)
            native = when (completed.verdict) {
                FiniteSolveVerdict.OPTIMAL -> {
                    nativeOptimum = point
                    nativeOptimalValue = completed.bestSample?.let { prepared.objective?.evaluateExact(it) }
                    nativeGapBound = completed.gapBound?.let { it * prepared.view.objectiveScale.reciprocal() }
                    LinearSourceConclusion.OPTIMAL
                }

                FiniteSolveVerdict.UNSAT -> LinearSourceConclusion.UNSATISFIABLE

                FiniteSolveVerdict.UNBOUNDED -> {
                    val base = completed.bestSample?.let {
                        (prepared.check(it, stop) as? LinearSourceCheck.Accepted)?.witness
                    }
                    unboundedBaseCovered = coversUnboundedBase(base)
                    unboundedSourceRay = numerical && base != null && completed.unboundedDirection
                        ?.let(prepared::sourceRay)
                        ?.let { ray -> checkLinearSourceRecession(base, ray, stop, withinRounding = true) } == true
                    LinearSourceConclusion.UNBOUNDED
                }

                FiniteSolveVerdict.SAT, FiniteSolveVerdict.BEST_FOUND -> LinearSourceConclusion.SATISFIABLE

                FiniteSolveVerdict.UNKNOWN -> LinearSourceConclusion.UNKNOWN
            }
        }

        is SourceExecutionResult.Linear -> when (val execution = result.result) {
            is OpenTheoryExecution.Satisfy -> when (val solved = execution.result) {
                is OpenTheoryResult.Sat -> {
                    assignment(solved.assignment)
                    native = LinearSourceConclusion.SATISFIABLE
                }

                is OpenTheoryResult.Unsat -> native = LinearSourceConclusion.UNSATISFIABLE

                is OpenTheoryResult.Unknown -> Unit
            }

            is OpenTheoryExecution.Optimize -> {
                val optimum = execution.result
                if (optimum.linearResult != null) {
                    linear(requireNotNull(optimum.linearResult))
                } else {
                    when (optimum) {
                        is OpenTheoryOptimum.Optimal -> {
                            nativeOptimum = assignment(optimum.assignment)
                            val minimized = polynomialRoute || execution.terminalValueMinimized
                            nativeOptimalValue = if (minimized && invocation.maximizeSourceObjective) {
                                optimum.value.negated()
                            } else optimum.value
                            nativeGapBound = optimum.gapBound?.let { it * prepared.view.objectiveScale.reciprocal() }
                            native = LinearSourceConclusion.OPTIMAL
                        }

                        is OpenTheoryOptimum.ExactOptimal -> assignment(optimum.assignment)

                        is OpenTheoryOptimum.Infeasible -> native = LinearSourceConclusion.UNSATISFIABLE

                        is OpenTheoryOptimum.Unbounded -> {
                            val tail = execution.numericalLogisticRay?.base
                            if (tail != null && tail.quadraticSource === prepared.quadratic) {
                                accept(LinearSourceCheck.Accepted(tail))
                                unboundedSourceRay = true
                            } else {
                                val base = assignment(optimum.witness)
                                unboundedBaseCovered = coversUnboundedBase(base)
                                unboundedSourceRay = base != null && execution.numericalRecessionDirection?.let {
                                    checkLinearSourceRecession(base, it, stop, withinRounding = true)
                                } == true
                            }
                            native = LinearSourceConclusion.UNBOUNDED
                        }

                        is OpenTheoryOptimum.Bounded -> {
                            val point = assignment(optimum.incumbent)
                            val bound = execution.numericalNonrationalGapBound
                            if (bound != null && point != null && point.nonrationalObjectiveBounds != null) {
                                nativeOptimum = point
                                nativeNonrationalOptimum = true
                                nativeGapBound = bound
                                native = LinearSourceConclusion.OPTIMAL
                            }
                        }
                    }
                }
            }
        }

        is SourceExecutionResult.Refuted -> native = LinearSourceConclusion.UNSATISFIABLE

        is SourceExecutionResult.Declined -> Unit

        is SourceExecutionResult.Polynomial -> when (val solved = result.result.result) {
            is OpenTheoryResult.Sat -> {
                assignment(solved.assignment)
                native = LinearSourceConclusion.SATISFIABLE
            }

            is OpenTheoryResult.Unsat -> native = LinearSourceConclusion.UNSATISFIABLE

            is OpenTheoryResult.Unknown -> Unit
        }

        is SourceExecutionResult.Quadratic -> {
            val optimum = result.result.result
            val point = (optimum as? QuadraticOptimizationResult.WithIncumbent)?.let { sample(it.incumbent.sample) }
            native = when (optimum) {
                is QuadraticOptimizationResult.Optimal -> {
                    nativeOptimum = point
                    nativeOptimalValue = if (optimum.gapClosed) optimum.incumbent.value.linearRational()
                    else optimum.bound.value.linearRational()
                    if (optimum.gapClosed) nativeGapBound = optimum.bound.value.linearRational()?.let {
                        (if (optimum.sense == ObjectiveSense.MAXIMIZE) it.negated() else it) *
                            prepared.view.objectiveScale.reciprocal()
                    }
                    LinearSourceConclusion.OPTIMAL
                }

                is QuadraticOptimizationResult.UnattainedLimit -> LinearSourceConclusion.LIMIT

                is QuadraticOptimizationResult.Unbounded -> {
                    unboundedBaseCovered = coversUnboundedBase(
                        (prepared.check(optimum.incumbent.sample, stop) as? LinearSourceCheck.Accepted)?.witness,
                    )
                    LinearSourceConclusion.UNBOUNDED
                }

                is QuadraticOptimizationResult.BestFound -> LinearSourceConclusion.SATISFIABLE

                is QuadraticOptimizationResult.Infeasible -> LinearSourceConclusion.UNSATISFIABLE

                is QuadraticOptimizationResult.Unknown -> LinearSourceConclusion.UNKNOWN
            }
        }

        is SourceExecutionResult.Transcendental, is SourceExecutionResult.TranscendentalOptimization ->
            error("linear source selected function execution")
    }
    val strategy = request.polynomial.strategy
    val polynomialScope =
        polynomialRoute || result is SourceExecutionResult.Polynomial || result is SourceExecutionResult.Quadratic
    val nativeClaimsUnrestricted = finiteUnrestricted && if (polynomialScope) {
        listOf(strategy.assumptions, strategy.backtrack.assumptions, strategy.localSearch.assumptions)
            .all { it.isEmpty && it.deductions.isEmpty }
    } else {
        true
    }
    val equivalent = !numerical && prepared.view.exact && nativeClaimsUnrestricted
    val nativeOptimalAttained = nativeOptimum?.let { point ->
        // The incumbent is replaced only by a better point, so it is at least as good as this one.
        if (nativeNonrationalOptimum) !stop()
        else prepared.matchesNativeObjective(point, nativeOptimalValue, samePoint = true, stop) && incumbent?.let {
            val samePoint = it.values == point.values
            prepared.matchesNativeObjective(it, nativeOptimalValue, samePoint, stop)
        } == true
    } == true
    val sourceMaximizes = prepared.view.source.objective?.sense == ObjectiveSense.MAXIMIZE
    // A gap optimum stands only when its proved bound closes the gap of the reported source point in original units.
    val gapClosed = nativeGapBound?.let { bound ->
        val tolerance = prepared.view.source.semantics.effective.optimalityTolerance
        val point = incumbent ?: return@let false
        val interval = point.nonrationalObjectiveBounds
        if (interval != null) {
            val upper = if (sourceMaximizes) interval.lower.negated() else interval.upper
            val lower = if (sourceMaximizes) interval.upper.negated() else interval.lower
            val minMagnitude = when {
                lower > BigFraction.ZERO -> lower
                upper < BigFraction.ZERO -> upper.negated()
                else -> BigFraction.ZERO
            }
            upper - bound <= (tolerance?.gapAllowance(minMagnitude) ?: BigFraction.ZERO)
        } else {
            val value = point.objective ?: return@let false
            tolerance.closesGap(if (sourceMaximizes) value.negated() else value, bound)
        }
    } ?: true
    val conclusion = when {
        native == LinearSourceConclusion.UNSATISFIABLE && incumbent == null && nativeClaimsUnrestricted &&
            (numerical || prepared.view.constraintsExact) -> native

        invocation.operation != ExecutionOperation.OPTIMIZE && incumbent != null -> LinearSourceConclusion.SATISFIABLE

        native == LinearSourceConclusion.OPTIMAL && nativeClaimsUnrestricted && nativeOptimalAttained && gapClosed &&
            (numerical || (equivalent && incumbent?.exact == true)) -> native

        native == LinearSourceConclusion.LIMIT && equivalent -> native

        native == LinearSourceConclusion.UNBOUNDED && (unboundedBaseCovered || unboundedSourceRay) -> native

        incumbent != null -> LinearSourceConclusion.SATISFIABLE

        else -> LinearSourceConclusion.UNKNOWN
    }
    val composed = when (result) {
        is SourceExecutionResult.Linear -> (result.result as? OpenTheoryExecution.Optimize)?.componentBound
        is SourceExecutionResult.Finite -> result.result.componentBound
        else -> null
    }
    val bound = if (composed != null && nativeClaimsUnrestricted &&
        (prepared.view.exact || prepared.acceptedModelExact) && prepared.view.source.objective != null
    ) {
        val sense = prepared.view.source.objective.sense
        val value = if (sense == ObjectiveSense.MAXIMIZE) composed.negated() else composed
        LinearSourceBound(value * prepared.view.objectiveScale.reciprocal(), sense, strict = false,
            toleranceEnvelope = prepared.acceptedModelExact)
    } else when (result) {
        is SourceExecutionResult.Linear -> (result.result as? OpenTheoryExecution.Optimize)?.result?.linearResult?.bound
            ?.let { prepared.qualifyBound(it, nativeClaimsUnrestricted) }
        is SourceExecutionResult.Finite -> result.result.nativeObjectiveBound?.let {
            prepared.qualifyBound(it.evidence, nativeClaimsUnrestricted, it)
        }
        else -> null
    }
    val sourceGapBound = nativeGapBound?.let { if (sourceMaximizes) it.negated() else it }
    // An accepted point can use slack to reach or pass the bound, which then leaves no gap to report.
    val gapBound = sourceGapBound?.takeIf { bound ->
        val value = incumbent?.objective
        conclusion == LinearSourceConclusion.OPTIMAL &&
            (value == null || if (sourceMaximizes) value < bound else value > bound)
    }
    val snapshot = LinearSourceOutcome(
        prepared.quadratic?.affine ?: prepared.view.source, incumbent, native, conclusion,
        prepared.view.exact, prepared.view.constraintsExact,
        nativeClaimsUnrestricted, prepared.view.objectiveScale, bound, gapBound, sourceGapBound, prepared.quadratic,
    )
    return when (result) {
        is SourceExecutionResult.Prepared -> result
        is SourceExecutionResult.Finite -> SourceExecutionResult.Finite(invocation, result.result, snapshot)
        is SourceExecutionResult.Linear -> SourceExecutionResult.Linear(invocation, result.result, snapshot)
        is SourceExecutionResult.Refuted -> SourceExecutionResult.Refuted(invocation, snapshot)
        is SourceExecutionResult.Declined -> SourceExecutionResult.Declined(invocation, result.reason, snapshot)
        is SourceExecutionResult.Polynomial -> SourceExecutionResult.Polynomial(invocation, result.result, snapshot)
        is SourceExecutionResult.Quadratic -> SourceExecutionResult.Quadratic(invocation, result.result, snapshot)
        is SourceExecutionResult.Transcendental, is SourceExecutionResult.TranscendentalOptimization ->
            error("linear source selected function execution")
    }.also { it.preparationStats = result.preparationStats }
}

// Whether `point` attains the native optimal value in the source objective. A numerical solve reads both values in
// binary64, where it reports them, and admits any better value, which slack in the accepted point can give. A worse
// value over integer columns alone never attains it, since only rounding separates equal values there. The native
// optimal point's own value may be worse by the optimality gap, which scales with its objective term magnitudes because
// evaluation noise does; any other accepted point may be worse by the feasibility slack only, so the gap never makes a
// different point optimal.
private fun PreparedLinearSource.matchesNativeObjective(
    point: LinearSourceWitness,
    nativeValue: BigFraction?,
    samePoint: Boolean,
    stop: ExecutionControl,
): Boolean {
    fun reported(value: BigFraction): BigFraction =
        if (acceptedModelExact || !view.source.semantics.relaxesFeasibility) value
        else BigFraction.ofDouble(value.toDouble()) ?: value
    val value = point.objective?.let(::reported) ?: return false
    val native = nativeValue?.let { reported(it * view.objectiveScale.reciprocal()) } ?: return false
    if (value == native) return !stop()
    val objective = view.source.objective ?: return false
    val semantics = view.source.semantics.effective
    val feasibility = semantics.feasibilityTolerance
    if (feasibility == null || feasibility.isExact) return false
    if (if (objective.sense == ObjectiveSense.MAXIMIZE) value > native else value < native) return !stop()
    if (point.quadraticSource?.let { it.hasSourceRoot || it.hasSourceAnalyticFunction } == true ||
        view.objective?.realCoefficientValues?.isEmpty() != false
    ) return false
    var terms = BigFraction.ZERO
    for (term in objective.termValues) {
        stop.charge(1L)
        if (stop()) return false
        val coordinate = point.evaluatedCoordinate(term.column) ?: return false
        terms += (BigFraction.of(term.coefficient.numerator, term.coefficient.denominator) * coordinate).magnitude()
    }
    if (samePoint) return withinOptimalityGap(semantics.optimalityTolerance, value, native, terms) && !stop()
    val constant = BigFraction.of(objective.constant.numerator, objective.constant.denominator).magnitude()
    val difference = (value - native).magnitude()
    return difference <= capturedSourceSlack(feasibility, native, native.magnitude() + constant + terms) && !stop()
}

// A ray over the working reals in source declaration order; integer backings never move along it.
private fun PreparedLinearSource.sourceRay(direction: List<BigFraction>): List<BigFraction>? {
    if (direction.size != view.model.numRealVars) return null
    return view.columns.map { if (Term.isReal(it)) direction[Term.realVar(it)] else BigFraction.ZERO }
}

// A native ray claim's direction in source declaration order; a column the claim omits does not move.
private fun PreparedLinearSource.sourceRay(claim: SourceClaim.Ray): List<BigFraction> {
    val direction = claim.direction
    return view.columns.map { reference ->
        val coordinate = when {
            Term.isBool(reference) ->
                SourceCoordinate(SourceCoordinate.Kind.Boolean, Lit.variable(Term.lit(reference)))
            Term.isInt(reference) -> SourceCoordinate(SourceCoordinate.Kind.Integer, Term.intVar(reference))
            else -> SourceCoordinate(SourceCoordinate.Kind.Real, Term.realVar(reference))
        }
        direction[coordinate] ?: BigFraction.ZERO
    }
}

private fun BigFraction.magnitude(): BigFraction = if (signum() < 0) negated() else this
