package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Term
import com.eignex.klause.portfolio.FiniteObjectiveBound
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.LinearSourceBound
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.LinearSourceOutcome
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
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
    val polynomialRoute = invocation.engineRoute is SourceProblemRoute.Polynomial
    var stop = invocation.cancellation or request.theory.cancellation or request.theory.timeout or
        request.polynomial.cancellation or request.polynomial.timeout
    var incumbent: LinearSourceWitness? = null
    var incumbentPoint: OpenTheoryAssignment? = null
    fun accept(check: LinearSourceCheck, assignment: OpenTheoryAssignment): LinearSourceWitness? {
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
        incumbentPoint = assignment
        callbacks.onLinearSourceIncumbent?.invoke(point)
        return point
    }
    fun accept(sample: Sample): LinearSourceWitness? =
        accept(prepared.check(sample, stop), OpenTheoryAssignment.Sampled(sample))
    val observed = SourceExecutionCallbacks(
        finite = FiniteSolveCallbacks(
            { sample -> if (accept(sample) != null) callbacks.finite.onSample(sample) },
            { improvement ->
                if (accept(improvement.sample) != null) {
                    callbacks.finite.onImprovement(improvement)
                }
            },
        ),
        onLinearIncumbent = { publication ->
            if (accept(publication.sample) != null) {
                callbacks.onLinearIncumbent?.invoke(publication)
            }
        },
        onQuadraticIncumbent = { publication ->
            if (accept(publication.incumbent.sample) != null) {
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
    fun checked(check: LinearSourceCheck, assignment: OpenTheoryAssignment): LinearSourceWitness? {
        accept(check, assignment)
        return (check as? LinearSourceCheck.Accepted)?.witness
    }
    fun sample(sample: Sample?): LinearSourceWitness? =
        sample?.let { checked(prepared.check(it, stop), OpenTheoryAssignment.Sampled(it)) }
    fun assignment(assignment: OpenTheoryAssignment?): LinearSourceWitness? =
        assignment?.let { checked(prepared.check(it, stop), it) }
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
                            val minimized = polynomialRoute || execution.evidence.terminalValueMinimized
                            nativeOptimalValue = if (minimized && invocation.maximizeSourceObjective) {
                                optimum.value.negated()
                            } else optimum.value
                            nativeGapBound = optimum.gapBound?.let { it * prepared.view.objectiveScale.reciprocal() }
                            native = LinearSourceConclusion.OPTIMAL
                        }

                        is OpenTheoryOptimum.ExactOptimal -> assignment(optimum.assignment)

                        is OpenTheoryOptimum.Infeasible -> native = LinearSourceConclusion.UNSATISFIABLE

                        is OpenTheoryOptimum.Unbounded -> {
                            val tail = execution.evidence.logisticRay?.base
                            if (tail != null && tail.quadraticSource === prepared.quadratic) {
                                accept(LinearSourceCheck.Accepted(tail), optimum.witness)
                                unboundedSourceRay = true
                            } else {
                                val base = assignment(optimum.witness)
                                unboundedBaseCovered = coversUnboundedBase(base)
                                unboundedSourceRay = base != null && execution.evidence.recessionDirection?.let {
                                    checkLinearSourceRecession(base, it, stop, withinRounding = true)
                                } == true
                            }
                            native = LinearSourceConclusion.UNBOUNDED
                        }

                        is OpenTheoryOptimum.Bounded -> {
                            val point = assignment(optimum.incumbent)
                            val bound = execution.evidence.nonrationalGapBound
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
        is SourceExecutionResult.Linear -> (result.result as? OpenTheoryExecution.Optimize)?.evidence?.componentBound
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
    val provedBound = bound?.let { SourceBound(SourceValue.Rational(it.value), it.strict) }
    val accepted = incumbentPoint?.let { point ->
        incumbent?.checkedObjective?.let { SourceAnswer.Incumbent(point, it, provedBound) }
            ?: SourceAnswer.Satisfied(point, provedBound)
    } ?: SourceAnswer.Undecided(provedBound)
    val routeGap = (result.answer as? SourceAnswer.Optimal)?.gapBound
    val answerGap = when {
        gapBound != null -> SourceBound(SourceValue.Rational(gapBound), routeGap?.strict == true)
        sourceGapBound != null -> null
        else -> routeGap
    }
    val answer = result.answer.weakenedTo(conclusion, accepted, answerGap)
    return when (result) {
        is SourceExecutionResult.Prepared -> result
        is SourceExecutionResult.Finite -> SourceExecutionResult.Finite(invocation, result.result, answer, snapshot)
        is SourceExecutionResult.Linear -> SourceExecutionResult.Linear(invocation, result.result, answer, snapshot)
        is SourceExecutionResult.Refuted -> SourceExecutionResult.Refuted(invocation, answer, snapshot)
        is SourceExecutionResult.Declined -> SourceExecutionResult.Declined(invocation, result.reason, snapshot)
        is SourceExecutionResult.Polynomial ->
            SourceExecutionResult.Polynomial(invocation, result.result, answer, snapshot)
        is SourceExecutionResult.Quadratic ->
            SourceExecutionResult.Quadratic(invocation, result.result, answer, snapshot)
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

internal fun PreparedLinearSource.qualifyBound(
    evidence: SourceEvidence?,
    unrestricted: Boolean,
    finite: FiniteObjectiveBound? = null,
): LinearSourceBound? {
    val claim = evidence?.claim as? SourceClaim.Bound ?: return null
    val objective = view.source.objective ?: return null
    val expected = if (finite == null) objective.sense else ObjectiveSense.MINIMIZE
    if ((!view.exact && !acceptedModelExact) || !unrestricted || evidence.scope.condition != SourceCondition() ||
        evidence.scope.objective?.sense != expected
    ) return null
    var value = finite?.value ?: (claim.value as? SourceValue.Rational)?.value ?: return null
    if (finite != null && objective.sense == ObjectiveSense.MAXIMIZE) value = value.negated()
    return LinearSourceBound(value * view.objectiveScale.reciprocal(), objective.sense, claim.strict,
        toleranceEnvelope = acceptedModelExact)
}
