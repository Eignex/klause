package com.eignex.klause.evidence

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal fun SourceCondition.checkWitness(
    sample: Sample, cancellation: ExecutionControl = ExecutionControl.Never,
): SourceEvidenceCheck = algebraicCheck(cancellation, "source invocation") { checkWitness(sample, it) }

// Runs [action] over fresh exact arithmetic, polled before and after, and names what stopped it.
internal inline fun algebraicCheck(
    cancellation: ExecutionControl,
    subject: String,
    action: (AlgebraicArithmetic) -> SourceEvidenceCheck,
): SourceEvidenceCheck = try {
    val arithmetic = AlgebraicArithmetic(PolynomialArithmetic(cancellation))
    arithmetic.arithmetic.step()
    action(arithmetic).also { arithmetic.arithmetic.step() }
} catch (_: PolynomialInterrupted) {
    SourceEvidenceCheck.Unavailable("$subject check cancelled")
} catch (_: PolynomialResourceLimit) {
    SourceEvidenceCheck.Unavailable("$subject arithmetic allowance exhausted")
}

internal fun SourceCondition.checkWitness(
    sample: Sample, arithmetic: AlgebraicArithmetic,
): SourceEvidenceCheck {
    for ((id, value) in bools) {
        arithmetic.arithmetic.step()
        if (id !in 0 until sample.numBoolVars || sample.boolValue(id) != value) {
            return SourceEvidenceCheck.Rejected("witness disagrees with invocation Boolean pins")
        }
    }
    forEachNumericBound { coordinate, value, upper ->
        arithmetic.arithmetic.step()
        if (!sample.declares(coordinate)) {
            return SourceEvidenceCheck.Rejected("invocation references an undeclared witness coordinate")
        }
        val actual = sample.at(coordinate, arithmetic)
            ?: return SourceEvidenceCheck.Unavailable("invocation bound requires exact real coordinates")
        val comparison = arithmetic.compare(actual, arithmetic.rational(value))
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

internal fun Sample.at(coordinate: SourceCoordinate, arithmetic: AlgebraicArithmetic): AlgebraicReal? =
    when (coordinate.kind) {
        SourceCoordinate.Kind.Boolean -> arithmetic.rational(
            if (boolValue(coordinate.id)) BigFraction.ONE
            else BigFraction.ZERO)
        SourceCoordinate.Kind.Integer -> arithmetic.rational(BigFraction.of(exactIntValue(coordinate.id), BIG_ONE))
        SourceCoordinate.Kind.Real -> algebraicReals?.get(coordinate.id)
            ?: exactReals?.get(coordinate.id)?.let(arithmetic::rational)
    }
