package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.AlgebraicReal
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.Term
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.solver.objective.gapAllowance
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.validation.EXACT_WITNESS_POWER_BITS
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.solver.validation.capturedSourceSlack
import com.eignex.klause.solver.validation.checkLinearSourceRecession
import com.eignex.klause.solver.validation.checkLinearSourceWitness
import com.eignex.klause.solver.validation.checkNonlinearSourceWitness
import com.eignex.klause.solver.validation.checkNumericalSourceWitness
import com.eignex.klause.solver.validation.compareSourceWitnessObjectives
import com.eignex.klause.solver.validation.predicateValue
import com.eignex.klause.solver.validation.withinOptimalityGap
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt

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

internal fun PreparedLinearSource.check(sample: Sample, stop: ExecutionControl): LinearSourceCheck {
    val values = ArrayList<BigFraction>(view.columns.size)
    val originals = quadratic?.originalColumnCount ?: view.columns.size
    for (index in 0 until originals) {
        stop.charge(1L)
        if (stop()) return LinearSourceCheck.Declined
        val reference = view.columns[index]
        val value = when {
            Term.isBool(reference) -> {
                val lit = Term.lit(reference)
                val id = Lit.variable(lit)
                if (id >= sample.numBoolVars) return LinearSourceCheck.Rejected
                if (Lit.evaluate(lit, sample.boolValue(id))) BigFraction.ONE else BigFraction.ZERO
            }
            Term.isInt(reference) -> {
                val id = Term.intVar(reference)
                if (id >= sample.numIntVars) return LinearSourceCheck.Rejected
                BigFraction.of(sample.exactIntValue(id), BIG_ONE)
            }
            else -> {
                val id = Term.realVar(reference)
                if (id >= sample.numRealVars) return LinearSourceCheck.Rejected
                sample.linearSourceReal(id) ?: return LinearSourceCheck.Declined
            }
        }
        values += value
    }
    return checkCoordinates(values, stop)
}

internal fun PreparedLinearSource.check(assignment: OpenTheoryAssignment, stop: ExecutionControl): LinearSourceCheck {
    if (assignment is OpenTheoryAssignment.Sampled) return check(assignment.sample, stop)
    if (assignment is OpenTheoryAssignment.Difference) return check(assignment.sample, stop)
    var realAssignment = assignment
    while (realAssignment is OpenTheoryAssignment.Rebuilt) {
        stop.charge(1L)
        if (stop()) return LinearSourceCheck.Declined
        realAssignment = realAssignment.base
    }
    val realSample = when (realAssignment) {
        is OpenTheoryAssignment.Sampled -> realAssignment.sample
        is OpenTheoryAssignment.Difference -> realAssignment.sample
        else -> null
    }
    val values = ArrayList<BigFraction>(view.columns.size)
    val originals = quadratic?.originalColumnCount ?: view.columns.size
    for (index in 0 until originals) {
        stop.charge(1L)
        if (stop()) return LinearSourceCheck.Declined
        val reference = view.columns[index]
        val value = when {
            Term.isBool(reference) -> {
                val lit = Term.lit(reference)
                val id = Lit.variable(lit)
                if (Lit.evaluate(lit, assignment.boolValue(id))) BigFraction.ONE else BigFraction.ZERO
            }
            Term.isInt(reference) -> {
                BigFraction.of(parseBigInt(assignment.intValue(Term.intVar(reference))), BIG_ONE)
            }
            else -> {
                val id = Term.realVar(reference)
                if (realSample != null) {
                    if (id >= realSample.numRealVars) return LinearSourceCheck.Rejected
                    values += realSample.linearSourceReal(id) ?: return LinearSourceCheck.Declined
                    continue
                }
                val algebraic = realAssignment.algebraicRealValue(id)
                if (algebraic != null) {
                    values += algebraic.linearRational() ?: return LinearSourceCheck.Declined
                    continue
                }
                val text = realAssignment.realValue(id)
                val parts = text.split('/')
                if (parts.size !in 1..2 || parts.any { !it.matches(Regex("-?[0-9]+")) }) {
                    return LinearSourceCheck.Declined
                }
                BigFraction.of(parseBigInt(parts[0]), if (parts.size == 1) BIG_ONE else parseBigInt(parts[1]))
            }
        }
        values += value
    }
    return checkCoordinates(values, stop)
}

private fun PreparedLinearSource.checkCoordinates(
    values: MutableList<BigFraction>,
    stop: ExecutionControl,
): LinearSourceCheck {
    if (view.source.semantics.relaxesFeasibility && !acceptedModelExact) {
        // A numerical solve reports binary64 coordinates, so the check reads the point it reports.
        for (index in values.indices) {
            if (view.source.variableValues[index].integer) continue
            values[index] = BigFraction.ofDouble(values[index].toDouble()) ?: return LinearSourceCheck.Declined
        }
        return checkNumericalSourceWitness(view.source, values, stop, quadratic)
    }
    if (quadratic != null && (quadratic.hasSourceRoot || quadratic.hasSourceAnalyticFunction)) {
        return checkNonlinearSourceWitness(quadratic, values, stop)
    }
    for (definition in quadratic?.definitions.orEmpty()) {
        if (definition.result >= view.source.variableValues.size) break
        stop.charge(1L)
        if (stop()) return LinearSourceCheck.Declined
        check(definition.result == values.size)
        values += when (definition) {
            is QuadraticSourceDefinition.Product ->
                witnessProduct(values[definition.left], values[definition.right], stop)
                    ?: return LinearSourceCheck.Declined

            is QuadraticSourceDefinition.Affine -> {
                var result = BigFraction.of(definition.constant.numerator, definition.constant.denominator)
                for (term in definition.terms) {
                    val coefficient = BigFraction.of(term.coefficient.numerator, term.coefficient.denominator)
                    val contribution = witnessProduct(coefficient, values[term.column], stop)
                        ?: return LinearSourceCheck.Declined
                    result += contribution
                }
                result
            }

            is QuadraticSourceDefinition.PrincipalRoot -> error("a source witness requires a rational graph")
            is QuadraticSourceDefinition.Exponential, is QuadraticSourceDefinition.Logarithm,
            is QuadraticSourceDefinition.Circular, is QuadraticSourceDefinition.Atan2,
            is QuadraticSourceDefinition.Elementary ->
                return LinearSourceCheck.Declined
            is QuadraticSourceDefinition.Reciprocal -> {
                val value = values[definition.argument]
                if (value.isZero) return LinearSourceCheck.Rejected
                value.reciprocal()
            }

            is QuadraticSourceDefinition.Selection -> {
                val selected = definition.condition.predicateValue(values) {
                    stop.charge(1L)
                    stop()
                } ?: return LinearSourceCheck.Declined
                values[if (selected) definition.whenTrue else definition.whenFalse]
            }

            is QuadraticSourceDefinition.Extremum -> {
                var result = values[definition.operands.first()]
                for (index in 1 until definition.operands.size) {
                    stop.charge(1L)
                    if (stop()) return LinearSourceCheck.Declined
                    val operand = values[definition.operands[index]]
                    if (if (definition.maximum) operand > result else operand < result) result = operand
                }
                result
            }
        }
    }
    return checkLinearSourceWitness(view.source, values, stop, quadratic)
}

private fun witnessProduct(left: BigFraction, right: BigFraction, stop: ExecutionControl): BigFraction? {
    if (left.isZero || right.isZero) return BigFraction.ZERO
    val width = left.numeratorBitLength().toLong() + left.denominatorBitLength() +
        right.numeratorBitLength() + right.denominatorBitLength()
    stop.charge(width)
    if (stop() || width > EXACT_WITNESS_POWER_BITS) return null
    return left * right
}

private fun Sample.linearSourceReal(id: Int): BigFraction? = when {
    exactReals != null -> exactReals[id]
    algebraicReals != null -> algebraicReals[id].linearRational()
    symbolicReals != null -> symbolicReals[id].rational ?: symbolicReals[id].algebraic?.linearRational()
    else -> BigFraction.ofDouble(approximateRealValue(id))
}

private fun AlgebraicReal.linearRational(): BigFraction? {
    rational?.let { return it }
    val coefficients = definingCoefficients
    return if (coefficients.size == 2 && !coefficients[1].isZero) {
        coefficients[0].negated() * coefficients[1].reciprocal()
    } else {
        null
    }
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
    fun linear(result: com.eignex.klause.solver.result.LinearOptimizationResult) {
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
