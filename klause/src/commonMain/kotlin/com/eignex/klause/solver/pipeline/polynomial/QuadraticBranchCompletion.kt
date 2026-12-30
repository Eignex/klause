package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.objective.evaluateExact
import com.eignex.klause.solver.objective.polynomialFor
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf

internal sealed interface QuadraticBranchResult {
    data class Optimal(
        val incumbent: QuadraticIncumbent, val limit: AlgebraicReal, val proof: SourceDerivation,
    ) : QuadraticBranchResult
    data class Limit(
        val incumbent: QuadraticIncumbent, val limit: AlgebraicReal, val proof: SourceDerivation,
    ) : QuadraticBranchResult
    data class Unbounded(val incumbent: QuadraticIncumbent, val proof: SourceDerivation) : QuadraticBranchResult
    data class Infeasible(val proof: SourceDerivation) : QuadraticBranchResult
    data object Unknown : QuadraticBranchResult
}

internal class QuadraticBranchCompletion(
    private val request: PolynomialTheoryRequest,
    private val model: SharedPolynomialModel,
    private val objective: QuadraticObjectiveSpec,
    private val sense: ObjectiveSense,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
) {
    private val limits = params.polynomialLimits
    private val arithmetic = PolynomialArithmetic(native.polynomial, limits)
    val algebraic = AlgebraicArithmetic(arithmetic)
    val pointFixings = PolynomialPointFixings(model.service.formula)

    private val isPureDiscreteTrivial: Boolean =
        model.service.realCount == 0 && model.service.formula == PolynomialRealFormula.Constant(true)

    fun check(
        finite: Sample,
        proposed: PolynomialCondition,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): QuadraticBranchResult = prepare(finite, proposed, cancellation).finish()

    // Heuristic completion for local search: finds a verified exact feasible witness (and optimal continuous
    // completion when convex) without entering full CAD objective-image projection.
    fun completeHeuristic(
        finite: Sample,
        proposed: PolynomialCondition,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): QuadraticBranchResult {
        if (isPureDiscreteTrivial && proposed.lower.isEmpty() && proposed.upper.isEmpty()) {
            return evaluatePureDiscrete(finite, proposed, cancellation)
        }
        tryCandidatePoint(finite, proposed, cancellation)?.let { return it }
        return prepare(finite, proposed, cancellation, feasibilityOnly = true).finish()
    }

    fun prepare(
        finite: Sample,
        proposed: PolynomialCondition,
        cancellation: ExecutionControl,
        onFeasible: ((QuadraticIncumbent) -> Unit)? = null,
        feasibilityOnly: Boolean = false,
    ): RetainedArithmeticCursor<QuadraticBranchResult> {
        if (isPureDiscreteTrivial && proposed.lower.isEmpty() && proposed.upper.isEmpty()) {
            return RetainedArithmeticCursor {
                sequence { yield(evaluatePureDiscrete(finite, proposed, cancellation)) }.iterator()
            }
        }
        val expression = objective.polynomialFor(finite).let {
            if (sense == ObjectiveSense.MINIMIZE) it else PolynomialExpression.Product(listOf(
                PolynomialExpression.Constant.of(bigIntOf(-1)), it,
            ))
        }
        val stop = JoinedStop(native.polynomial) { cancellation }
        return boundQuadraticCondition(
            model.service.formula, expression, model.service.boolCount, model.service.realCount, proposed, limits,
            native, stop, JoinedStop(native.numerical) { cancellation },
            pointFixings,
            tuning = tuning,
            onFeasible = onFeasible?.let { publish ->
                { assignment ->
                    val localAlgebraic = AlgebraicArithmetic(PolynomialArithmetic(stop, limits))
                    publish(capture(assignment, finite, localAlgebraic))
                }
            },
            feasibilityOnly = feasibilityOnly,
        ) { result, searched, algebraic ->
            when (result) {
                is QuadraticRelaxationResult.Minimum -> {
                    val point = capture(result.assignment, finite, algebraic)
                    val limit = if (searched) sourceValue(result.value, algebraic) else point.value
                    if (result.attained) QuadraticBranchResult.Optimal(point, limit, result.proof)
                    else QuadraticBranchResult.Limit(point, limit, result.proof)
                }
                is QuadraticRelaxationResult.Unbounded ->
                    QuadraticBranchResult.Unbounded(capture(result.assignment, finite, algebraic), result.proof)
                is QuadraticRelaxationResult.Infeasible -> {
                    if (!searched) algebraic.arithmetic.step()
                    QuadraticBranchResult.Infeasible(QuadraticEngineDerivation.Condition(result.condition))
                }
                is QuadraticRelaxationResult.Unknown -> {
                    result.resource?.let(native::decline)
                    QuadraticBranchResult.Unknown
                }
            }
        }
    }

    private fun evaluatePureDiscrete(
        finite: Sample,
        proposed: PolynomialCondition,
        cancellation: ExecutionControl,
    ): QuadraticBranchResult {
        val localArithmetic = PolynomialArithmetic(JoinedStop(native.polynomial) { cancellation }, limits)
        val localAlgebraic = AlgebraicArithmetic(localArithmetic)
        return try {
            localArithmetic.step()
            val point = capture(QfNraAssignment(finite.bools, emptyList()), finite, localAlgebraic)
            QuadraticBranchResult.Optimal(point, point.value, QuadraticEngineDerivation.Condition(proposed))
        } catch (_: PolynomialInterrupted) {
            QuadraticBranchResult.Unknown
        } catch (stop: PolynomialResourceLimit) {
            native.decline(stop.resource)
            QuadraticBranchResult.Unknown
        }
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private fun tryCandidatePoint(
        finite: Sample,
        proposed: PolynomialCondition,
        cancellation: ExecutionControl,
    ): QuadraticBranchResult? {
        if (model.service.realCount == 0 || model.service.realCount != model.source.numRealVars ||
            finite.numRealVars < model.source.numRealVars
        ) return null
        val localArithmetic = PolynomialArithmetic(JoinedStop(native.polynomial) { cancellation }, limits)
        val localAlgebraic = AlgebraicArithmetic(localArithmetic)
        return try {
            localArithmetic.step()
            val reals = List(model.service.realCount) { id ->
                localArithmetic.step()
                val value = BigFraction.ofDouble(finite.approximateRealValue(id)) ?: return null
                proposed.lower[id]?.let { if (value < it) return null }
                proposed.upper[id]?.let { if (value > it) return null }
                localAlgebraic.rational(value)
            }
            val coordinates = reals.withIndex().associate { it.index to it.value }
            val normalized = PolynomialFormula.normalize(model.service.formula, localArithmetic)
            val atomTruths = IntArray(normalized.atoms.size) { index ->
                localArithmetic.step()
                val atom = normalized.atoms[index]
                val sign = localAlgebraic.sign(localAlgebraic.evaluate(atom.polynomial, coordinates))
                if (atom.holds(sign)) PolynomialFormula.TRUE else PolynomialFormula.FALSE
            }
            val boolTruths = IntArray(model.service.boolCount) { id ->
                localArithmetic.step()
                if (proposed.bools[id] ?: finite.boolValue(id)) PolynomialFormula.TRUE else PolynomialFormula.FALSE
            }
            if (normalized.truth(boolTruths, atomTruths, localArithmetic) != PolynomialFormula.TRUE) return null
            val assignment = QfNraAssignment(
                BooleanArray(model.service.boolCount) { proposed.bools[it] ?: finite.boolValue(it) },
                reals,
            )
            val point = capture(assignment, finite, localAlgebraic)
            QuadraticBranchResult.Limit(point, point.value, QuadraticEngineDerivation.Condition(proposed))
        } catch (_: PolynomialInterrupted) {
            null
        } catch (stop: PolynomialResourceLimit) {
            native.decline(stop.resource)
            null
        }
    }

    private fun sourceValue(value: AlgebraicReal, algebraic: AlgebraicArithmetic): AlgebraicReal =
        if (sense == ObjectiveSense.MINIMIZE) value else algebraic.negate(value)

    private fun capture(
        assignment: QfNraAssignment, finite: Sample, algebraic: AlgebraicArithmetic,
    ): QuadraticIncumbent {
        val full = model.capture(assignment, finite.bools, finite.ints)
        val sample = if (request.sharedModel != null) full else request.capture(full)
        val value = objective.evaluateExact(sample, algebraic)
        algebraic.arithmetic.step()
        return QuadraticIncumbent(sample, value)
    }
}
