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
import com.eignex.klause.solver.execution.LinearSourceBound
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.LinearSourceOutcome
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceBound
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.point
import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.solver.objective.gapAllowance
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.plan.ExecutionOperation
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
    // The latest checked point, which a route may answer with again. A stop declines the reused check as it would a
    // fresh one.
    var checkedPoint: Any? = null
    var latestCheck: LinearSourceCheck = LinearSourceCheck.Declined
    fun check(assignment: OpenTheoryAssignment): LinearSourceCheck {
        val point = (assignment as? OpenTheoryAssignment.Sampled)?.sample ?: assignment
        if (point === checkedPoint) return if (stop()) LinearSourceCheck.Declined else latestCheck
        return prepared.check(assignment, stop).also {
            latestCheck = it
            checkedPoint = point
        }
    }
    fun accept(sample: Sample): LinearSourceWitness? =
        OpenTheoryAssignment.Sampled(sample).let { accept(check(it), it) }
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
    val answer = result.answer
    val open = (result.evidence as? NativeEvidence.Open)?.execution as? OpenTheoryExecution.Optimize
    val linear = open?.result?.linearResult
    val tail = open?.evidence?.logisticRay?.base?.takeIf { it.quadraticSource === prepared.quadratic }
    val numerical = prepared.view.source.semantics.effective.feasibilityTolerance?.isExact == false
    val native = answer.conclusion.takeUnless {
        // An open optimization without a linear result states no native conclusion for a mere incumbent.
        it == LinearSourceConclusion.SATISFIABLE && open != null && linear == null
    } ?: LinearSourceConclusion.UNKNOWN
    // A linear result keeps its best point apart from the base of its limit or ray.
    val held = if (linear == null) answer.point else linear.incumbent?.let { OpenTheoryAssignment.Sampled(it) }
    val heldWitness = held?.let { point ->
        val check = if (tail != null) LinearSourceCheck.Accepted(tail) else check(point)
        accept(check, point)
        (check as? LinearSourceCheck.Accepted)?.witness
    }
    var unboundedBaseCovered = false
    var unboundedSourceRay = tail != null
    if (answer is SourceAnswer.Unbounded && tail == null) {
        val base = (check(answer.point) as? LinearSourceCheck.Accepted)?.witness
        if (base != null) {
            unboundedBaseCovered = prepared.acceptedModelExact || (prepared.view.exact && base.exact)
            unboundedSourceRay = prepared.provedRay(result, numerical)
                ?.let { checkLinearSourceRecession(base, it, stop, withinRounding = numerical) } == true
        }
    }
    val strategy = request.polynomial.strategy
    // Neither the invocation nor the request states which runs apply the strategy, so the kind of result tells.
    val polynomialScope = invocation.engineRoute is SourceProblemRoute.Polynomial ||
        result.work is RouteWork.Polynomial || result.evidence is NativeEvidence.Quadratic
    val nativeClaimsUnrestricted = finiteUnrestricted && if (polynomialScope) {
        listOf(strategy.assumptions, strategy.backtrack.assumptions, strategy.localSearch.assumptions)
            .all { it.isEmpty && it.deductions.isEmpty }
    } else {
        true
    }
    val equivalent = !numerical && prepared.view.exact && nativeClaimsUnrestricted
    val optimum = answer as? SourceAnswer.Optimal
    val provedValue = optimum?.value?.rational()
    val optimumAttained = optimum != null && heldWitness != null &&
        if (numerical && provedValue == null && optimum.gapBound != null &&
            heldWitness.nonrationalObjectiveBounds != null
        ) {
            // No rational value exists to compare, and the incumbent is replaced only by a better point.
            !stop()
        } else {
            prepared.attains(heldWitness, provedValue, samePoint = true, stop) && incumbent?.let {
                prepared.attains(it, provedValue, samePoint = it.values == heldWitness.values, stop)
            } == true
        }
    val sourceMaximizes = prepared.view.source.objective?.sense == ObjectiveSense.MAXIMIZE
    val sourceGapBound = optimum?.gapBound?.value?.rational()
    // A gap optimum stands only when its proved bound closes the gap of the reported source point in original units.
    val gapClosed = sourceGapBound?.let { proved ->
        val bound = if (sourceMaximizes) proved.negated() else proved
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

        native == LinearSourceConclusion.OPTIMAL && nativeClaimsUnrestricted && optimumAttained && gapClosed &&
            (numerical || (equivalent && incumbent?.exact == true)) -> native

        native == LinearSourceConclusion.LIMIT && equivalent -> native

        native == LinearSourceConclusion.UNBOUNDED && (unboundedBaseCovered || unboundedSourceRay) -> native

        incumbent != null -> LinearSourceConclusion.SATISFIABLE

        else -> LinearSourceConclusion.UNKNOWN
    }
    val bound = prepared.provedBound(result, nativeClaimsUnrestricted)
    // An accepted point can use slack to reach or pass the bound, which then leaves no gap to report.
    val gapBound = sourceGapBound?.takeIf { proved ->
        val value = incumbent?.objective
        conclusion == LinearSourceConclusion.OPTIMAL &&
            (value == null || if (sourceMaximizes) value < proved else value > proved)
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
    val routeGap = optimum?.gapBound
    val answerGap = when {
        gapBound != null -> SourceBound(SourceValue.Rational(gapBound), routeGap.strict)
        sourceGapBound != null -> null
        else -> routeGap
    }
    return result.concluded(answer.weakenedTo(conclusion, accepted, answerGap), snapshot)
        .also { it.preparationStats = result.preparationStats }
}

private val SourceAnswer.conclusion: LinearSourceConclusion get() = when (this) {
    is SourceAnswer.Satisfied, is SourceAnswer.Incumbent -> LinearSourceConclusion.SATISFIABLE
    is SourceAnswer.Scored -> if (optimal) LinearSourceConclusion.OPTIMAL else LinearSourceConclusion.SATISFIABLE
    is SourceAnswer.Optimal -> LinearSourceConclusion.OPTIMAL
    SourceAnswer.Infeasible -> LinearSourceConclusion.UNSATISFIABLE
    is SourceAnswer.Unbounded -> LinearSourceConclusion.UNBOUNDED
    is SourceAnswer.Limit -> LinearSourceConclusion.LIMIT
    SourceAnswer.Prepared, is SourceAnswer.Undecided -> LinearSourceConclusion.UNKNOWN
}

private fun SourceValue.rational(): BigFraction? = when (this) {
    is SourceValue.Rational -> value
    is SourceValue.Algebraic -> value.linearRational()
    is SourceValue.Extension -> null
}

// The improving ray beside an unbounded answer, in source declaration order. Only a numerical finite solve offers one.
private fun PreparedLinearSource.provedRay(result: SourceExecutionResult, numerical: Boolean): List<BigFraction>? =
    when (val evidence = result.evidence) {
        is NativeEvidence.Open -> (evidence.execution as? OpenTheoryExecution.Optimize)?.let { open ->
            (open.result.linearResult?.terminal?.claim as? SourceClaim.Ray)?.let { sourceRay(it) }
                ?: open.evidence.recessionDirection
        }
        is NativeEvidence.Finite -> (evidence.result.outcome as? FiniteSolveOutcome.Completed)
            ?.unboundedDirection?.takeIf { numerical }?.let { sourceRay(it) }
        else -> null
    }

// The proved objective bound beside any answer, qualified for the original source.
private fun PreparedLinearSource.provedBound(
    result: SourceExecutionResult,
    unrestricted: Boolean,
): LinearSourceBound? {
    val open = (result.evidence as? NativeEvidence.Open)?.execution as? OpenTheoryExecution.Optimize
    val finite = (result.evidence as? NativeEvidence.Finite)?.result
    val composed = open?.evidence?.componentBound ?: finite?.componentBound
    val objective = view.source.objective
    if (composed != null && unrestricted && (view.exact || acceptedModelExact) && objective != null) {
        val value = if (objective.sense == ObjectiveSense.MAXIMIZE) composed.negated() else composed
        return LinearSourceBound(value * view.objectiveScale.reciprocal(), objective.sense, strict = false,
            toleranceEnvelope = acceptedModelExact)
    }
    return open?.result?.linearResult?.bound?.let { qualifyBound(it, unrestricted) }
        ?: finite?.nativeObjectiveBound?.let { qualifyBound(it.evidence, unrestricted, it) }
}

// Whether `point` attains the proved optimal value, both in source units and direction. A numerical solve reads both
// values in binary64, where it reports them, and admits any better value, which slack in the accepted point can give. A
// worse value over integer columns alone never attains it, since only rounding separates equal values there. The
// route's optimal point's own value may be worse by the optimality gap, which scales with its objective term magnitudes
// because evaluation noise does; any other accepted point may be worse by the feasibility slack only, so the gap never
// makes a different point optimal.
private fun PreparedLinearSource.attains(
    point: LinearSourceWitness,
    provedValue: BigFraction?,
    samePoint: Boolean,
    stop: ExecutionControl,
): Boolean {
    fun reported(value: BigFraction): BigFraction =
        if (acceptedModelExact || !view.source.semantics.relaxesFeasibility) value
        else BigFraction.ofDouble(value.toDouble()) ?: value
    val value = point.objective?.let(::reported) ?: return false
    val proved = provedValue?.let(::reported) ?: return false
    if (value == proved) return !stop()
    val objective = view.source.objective ?: return false
    val semantics = view.source.semantics.effective
    val feasibility = semantics.feasibilityTolerance
    if (feasibility == null || feasibility.isExact) return false
    if (if (objective.sense == ObjectiveSense.MAXIMIZE) value > proved else value < proved) return !stop()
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
    if (samePoint) return withinOptimalityGap(semantics.optimalityTolerance, value, proved, terms) && !stop()
    val constant = BigFraction.of(objective.constant.numerator, objective.constant.denominator).magnitude()
    val difference = (value - proved).magnitude()
    return difference <= capturedSourceSlack(feasibility, proved, proved.magnitude() + constant + terms) && !stop()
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
