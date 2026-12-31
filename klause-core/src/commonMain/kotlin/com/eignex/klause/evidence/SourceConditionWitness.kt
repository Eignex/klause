package com.eignex.klause.evidence

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.AlgebraicArithmeticSession
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ArithmeticExecution
import com.eignex.klause.util.ArithmeticInterrupted
import com.eignex.klause.util.ArithmeticResourceLimit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
const val ALGEBRAIC_UNAVAILABLE = "algebraic real arithmetic unavailable"

private class EvidenceInterrupted : ArithmeticInterrupted()

@InternalKlauseApi
sealed interface ExactScalar {
    @InternalKlauseApi
    data class Rational(val value: BigFraction) : ExactScalar

    @InternalKlauseApi
    data class Algebraic(val value: AlgebraicReal) : ExactScalar

    @InternalKlauseApi
    companion object {
        fun of(value: AlgebraicReal): ExactScalar = value.rational?.let(::Rational) ?: Algebraic(value)

        fun of(value: SourceValue): ExactScalar? = when (value) {
            is SourceValue.Rational -> Rational(value.value)
            is SourceValue.Algebraic -> of(value.value)
            is SourceValue.Extension -> null
        }
    }
}

// Evaluates exact rational expressions directly with BigFraction and opens an algebraic-real session
// lazily from the encountered AlgebraicReal's factory only when a non-rational algebraic value appears.
@InternalKlauseApi
class ExactScalarEvaluator(
    private val cancellation: ExecutionControl,
    private var algebraic: AlgebraicArithmeticSession? = null,
) {
    private val execution = ArithmeticExecution(cancellation) { throw EvidenceInterrupted() }

    fun step() {
        algebraic?.step() ?: execution.step()
    }

    private fun session(seed: AlgebraicReal?): AlgebraicArithmeticSession? {
        algebraic?.let { return it }
        val factory = seed?.arithmeticFactory ?: return null
        return factory.open(cancellation).also { algebraic = it }
    }

    fun compare(left: ExactScalar, right: ExactScalar): Int? {
        if (left is ExactScalar.Rational && right is ExactScalar.Rational) {
            step()
            return left.value.compareTo(right.value)
        }
        val seed = (left as? ExactScalar.Algebraic)?.value?.takeIf { it.arithmeticFactory != null }
            ?: (right as? ExactScalar.Algebraic)?.value
        val active = session(seed) ?: return null
        return active.compare(left.toAlgebraic(active), right.toAlgebraic(active))
    }

    fun addProduct(accumulator: ExactScalar, coordinate: ExactScalar, coefficient: BigFraction): ExactScalar? {
        if (coefficient.isZero) return accumulator
        if (accumulator is ExactScalar.Rational && coordinate is ExactScalar.Rational) {
            step()
            return ExactScalar.Rational(accumulator.value + coordinate.value * coefficient)
        }
        val seed = (coordinate as? ExactScalar.Algebraic)?.value?.takeIf { it.arithmeticFactory != null }
            ?: (accumulator as? ExactScalar.Algebraic)?.value
        val active = session(seed) ?: return null
        val term = active.multiply(coordinate.toAlgebraic(active), active.rational(coefficient))
        return ExactScalar.Algebraic(active.add(accumulator.toAlgebraic(active), term))
    }

    fun scaledDifference(sign: BigFraction, value: ExactScalar, offset: BigFraction): ExactScalar? {
        if (value is ExactScalar.Rational) {
            step()
            return ExactScalar.Rational(sign * (value.value - offset))
        }
        val exact = (value as ExactScalar.Algebraic).value
        val active = session(exact) ?: return null
        return ExactScalar.Algebraic(
            active.multiply(active.rational(sign), active.subtract(exact, active.rational(offset))),
        )
    }

    private fun ExactScalar.toAlgebraic(active: AlgebraicArithmeticSession): AlgebraicReal = when (this) {
        is ExactScalar.Rational -> active.rational(value)
        is ExactScalar.Algebraic -> value
    }
}

@InternalKlauseApi
fun SourceCondition.checkWitness(
    sample: Sample, cancellation: ExecutionControl = ExecutionControl.Never,
): SourceEvidenceCheck = evidenceCheck(cancellation, "source invocation") { checkWitness(sample, it) }

// Runs [action] under exact polling and maps arithmetic stops to unavailable verdicts.
@InternalKlauseApi
inline fun evidenceCheck(
    cancellation: ExecutionControl,
    subject: String,
    action: (ExactScalarEvaluator) -> SourceEvidenceCheck,
): SourceEvidenceCheck = try {
    val evaluator = ExactScalarEvaluator(cancellation)
    evaluator.step()
    action(evaluator).also { evaluator.step() }
} catch (_: ArithmeticInterrupted) {
    SourceEvidenceCheck.Unavailable("$subject check cancelled")
} catch (_: ArithmeticResourceLimit) {
    SourceEvidenceCheck.Unavailable("$subject arithmetic allowance exhausted")
}

@InternalKlauseApi
fun SourceCondition.checkWitness(
    sample: Sample, arithmetic: AlgebraicArithmeticSession,
): SourceEvidenceCheck = checkWitness(sample, ExactScalarEvaluator(ExecutionControl.Never, arithmetic))

@InternalKlauseApi
fun SourceCondition.checkWitness(
    sample: Sample, evaluator: ExactScalarEvaluator,
): SourceEvidenceCheck {
    for ((id, value) in bools) {
        evaluator.step()
        if (id !in 0 until sample.numBoolVars || sample.boolValue(id) != value) {
            return SourceEvidenceCheck.Rejected("witness disagrees with invocation Boolean pins")
        }
    }
    forEachNumericBound { coordinate, value, upper ->
        evaluator.step()
        if (!sample.declares(coordinate)) {
            return SourceEvidenceCheck.Rejected("invocation references an undeclared witness coordinate")
        }
        val actual = sample.exactAt(coordinate)
            ?: return SourceEvidenceCheck.Unavailable("invocation bound requires exact real coordinates")
        val comparison = evaluator.compare(actual, ExactScalar.Rational(value))
            ?: return SourceEvidenceCheck.Unavailable(ALGEBRAIC_UNAVAILABLE)
        if (if (upper) comparison > 0 else comparison < 0) {
            val side = if (upper) "upper" else "lower"
            return SourceEvidenceCheck.Rejected("witness violates an invocation $side bound")
        }
    }
    return SourceEvidenceCheck.Checked
}

private fun Sample.declares(coordinate: SourceCoordinate): Boolean = when (coordinate.kind) {
    SourceCoordinate.Kind.Boolean -> coordinate.id in 0 until numBoolVars
    SourceCoordinate.Kind.Integer -> coordinate.id in 0 until numIntVars
    SourceCoordinate.Kind.Real -> coordinate.id in 0 until numRealVars
}

@InternalKlauseApi
fun Sample.exactAt(coordinate: SourceCoordinate): ExactScalar? = when (coordinate.kind) {
    SourceCoordinate.Kind.Boolean -> ExactScalar.Rational(
        if (boolValue(coordinate.id)) BigFraction.ONE else BigFraction.ZERO,
    )
    SourceCoordinate.Kind.Integer -> ExactScalar.Rational(BigFraction.ofInteger(exactIntValue(coordinate.id)))
    SourceCoordinate.Kind.Real -> algebraicReals?.get(coordinate.id)?.let(ExactScalar::of)
        ?: exactReals?.get(coordinate.id)?.let(ExactScalar::Rational)
}
