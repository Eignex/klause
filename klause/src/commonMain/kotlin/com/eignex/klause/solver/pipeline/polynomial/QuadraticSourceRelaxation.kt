package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.quadratic.QuadraticControl
import com.eignex.klause.arithmetic.quadratic.QuadraticInterrupted
import com.eignex.klause.arithmetic.quadratic.QuadraticStop
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.theory.qfnra.PolynomialBooleanCondition
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialIntegerRecession
import com.eignex.klause.theory.qfnra.PolynomialObjectiveResult
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.polynomialPointFixings
import com.eignex.klause.theory.qfnra.preparePolynomialObjectiveImage
import com.eignex.klause.theory.qfnra.tryConvexPolynomialOptimum
import com.eignex.klause.theory.qfnra.tryPolynomialIntegerRecession
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.klause.util.resumeOwned
import com.eignex.util.numbers.BigFraction

internal sealed interface QuadraticRelaxationResult {
    data class Minimum(
        val assignment: QfNraAssignment,
        val value: AlgebraicReal,
        val attained: Boolean,
        val proof: SourceDerivation,
    ) : QuadraticRelaxationResult
    data class Unbounded(val assignment: QfNraAssignment, val proof: SourceDerivation) : QuadraticRelaxationResult
    data class Infeasible(val condition: PolynomialCondition) : QuadraticRelaxationResult
    data class Unknown(val resource: PolynomialResource? = null) : QuadraticRelaxationResult
}

internal class QuadraticSourceRelaxation(
    private val formula: PolynomialRealFormula,
    private val objective: PolynomialExpression,
    private val boolCount: Int,
    private val numericCount: Int,
    private val params: PolynomialTheoryParams,
    private val native: QuadraticNativeScope,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    private val limits = PolynomialLimits(params.maximumDenseCoefficients, params.maximumMatrixCells)
    private var operation: ExecutionControl = ExecutionControl.Never
    private val polynomial = JoinedStop(native.polynomial) { operation }
    private val numerical = JoinedStop(native.numerical) { operation }
    val arithmetic = PolynomialArithmetic(polynomial, limits)
    val algebraic = AlgebraicArithmetic(arithmetic)
    private val pointFixings = PolynomialPointFixings(formula)

    fun integerRecession(
        condition: PolynomialCondition,
        assignment: QfNraAssignment,
        integers: List<Int>,
        cancellation: ExecutionControl,
    ): PolynomialIntegerRecession? {
        operation = cancellation
        return try {
            val conditioned = condition.apply(formula, boolCount, numericCount, arithmetic::step)
            tryPolynomialIntegerRecession(
                conditioned, objective, assignment, integers, arithmetic,
                QuadraticControl(numerical, maximumMatrixCells = limits.optionalMatrixCells),
            )
        } catch (_: QuadraticInterrupted) {
            null
        } catch (_: PolynomialResourceLimit) {
            null
        } finally {
            operation = ExecutionControl.Never
        }
    }

    fun prepare(
        proposed: PolynomialCondition,
        cancellation: ExecutionControl,
    ): RetainedArithmeticCursor<QuadraticRelaxationResult> = boundQuadraticCondition(
        formula, objective, boolCount, numericCount, proposed, limits, native,
        JoinedStop(native.polynomial) { cancellation }, JoinedStop(native.numerical) { cancellation }, pointFixings,
        bnbTuning = bnbTuning,
        lpEngineTuning = lpEngineTuning,
    ) { result, _, _ -> result }
}

// Work of [parent] that also stops with the control [joined] names at each poll.
internal class JoinedStop(
    private val parent: ExecutionControl,
    private val joined: () -> ExecutionControl,
) : ExecutionControl(parent) {
    override fun isCancelled(): Boolean = parent() || joined()()
    override fun deadline() = parent.deadline()?.let { outer ->
        joined().deadline()?.let { inner -> minOf(outer, inner) } ?: outer
    } ?: joined().deadline()
}

// The coordinates that [formula] fixes to one point under a Boolean condition. The unconditioned answer is kept.
internal class PolynomialPointFixings(private val formula: PolynomialRealFormula) {
    private var unconditioned: Map<Int, BigFraction>? = null

    fun under(bools: Map<Int, Boolean>, step: () -> Unit): Map<Int, BigFraction> =
        if (bools.isEmpty()) unconditioned ?: polynomialPointFixings(formula, step).also { unconditioned = it }
        else polynomialPointFixings(PolynomialBooleanCondition.apply(formula, bools, step), step)
}

// Bounds the objective under one condition. `conclude` learns whether the objective image was searched, and runs
// under the same allowance, so an interruption while it captures a point ends in an unknown result.
internal fun <R : Any> boundQuadraticCondition(
    formula: PolynomialRealFormula,
    objective: PolynomialExpression,
    boolCount: Int,
    numericCount: Int,
    proposed: PolynomialCondition,
    limits: PolynomialLimits,
    native: QuadraticNativeScope,
    polynomial: ExecutionControl,
    numerical: ExecutionControl,
    pointFixings: PolynomialPointFixings,
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    conclude: (result: QuadraticRelaxationResult, searched: Boolean, AlgebraicArithmetic) -> R,
): RetainedArithmeticCursor<R> = RetainedArithmeticCursor { own ->
    sequence {
        val arithmetic = PolynomialArithmetic(polynomial, limits)
        val algebraic = AlgebraicArithmetic(arithmetic)
        val finished = try {
            arithmetic.step()
            val lower = proposed.lower.toMutableMap()
            val upper = proposed.upper.toMutableMap()
            for ((id, value) in pointFixings.under(proposed.bools, arithmetic::step)) {
                arithmetic.step()
                lower[id] = lower[id]?.let { if (it > value) it else value } ?: value
                upper[id] = upper[id]?.let { if (it < value) it else value } ?: value
            }
            val condition = PolynomialCondition(proposed.bools, lower, upper)
            fun proof(bound: SourceDerivation) =
                QuadraticEngineDerivation.Both(QuadraticEngineDerivation.Condition(condition), bound)
            val conflicting = lower.any { (id, value) ->
                arithmetic.step()
                upper[id]?.let { value > it } == true
            }
            val convex = if (conflicting) null else try {
                tryConvexPolynomialOptimum(
                    condition.apply(formula, boolCount, numericCount, arithmetic::step), objective, boolCount,
                    numericCount, condition.bools, arithmetic,
                    QuadraticControl(numerical, maximumMatrixCells = limits.optionalMatrixCells),
                )
            } catch (stop: QuadraticInterrupted) {
                if (stop.reason != QuadraticStop.MATRIX_LIMIT) throw stop
                null
            }
            val result: QuadraticRelaxationResult = if (conflicting) {
                QuadraticRelaxationResult.Infeasible(condition)
            } else if (convex != null) {
                QuadraticRelaxationResult.Minimum(
                    convex.assignment, algebraic.rational(convex.certificate.bound.value), true,
                    proof(QuadraticEngineDerivation.Convex(convex)),
                )
            } else {
                val image = preparePolynomialObjectiveImage(
                    formula, objective, boolCount, numericCount,
                    QfNraParams(
                        polynomial, polynomialLimits = limits, bnbTuning = bnbTuning, lpEngineTuning = lpEngineTuning,
                    ),
                    condition,
                )
                val outcome = resumeOwned(image, own)
                native.observe(outcome.stats)
                when (outcome) {
                    is PolynomialObjectiveResult.Optimum -> QuadraticRelaxationResult.Minimum(
                        outcome.assignment, outcome.value, true,
                        proof(QuadraticEngineDerivation.Image(outcome.evidence)),
                    )
                    is PolynomialObjectiveResult.Infimum -> QuadraticRelaxationResult.Minimum(
                        outcome.incumbent, outcome.value, false,
                        proof(QuadraticEngineDerivation.Image(outcome.evidence)),
                    )
                    is PolynomialObjectiveResult.Unbounded -> QuadraticRelaxationResult.Unbounded(
                        outcome.incumbent, proof(QuadraticEngineDerivation.Image(outcome.evidence)),
                    )
                    is PolynomialObjectiveResult.Infeasible -> QuadraticRelaxationResult.Infeasible(condition)
                    is PolynomialObjectiveResult.Unknown -> QuadraticRelaxationResult.Unknown(outcome.resource)
                }
            }
            conclude(result, !conflicting && convex == null, algebraic)
        } catch (_: PolynomialInterrupted) {
            conclude(QuadraticRelaxationResult.Unknown(), false, algebraic)
        } catch (stop: PolynomialResourceLimit) {
            conclude(QuadraticRelaxationResult.Unknown(stop.resource), false, algebraic)
        } catch (_: QuadraticInterrupted) {
            conclude(QuadraticRelaxationResult.Unknown(), false, algebraic)
        }
        yield(finished)
    }.iterator()
}
