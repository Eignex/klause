package com.eignex.klause.formats.mps

import com.eignex.klause.formats.SourceNumberInterrupted
import com.eignex.klause.formats.sourceNumberCheckpoint
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.UndeclaredIntegerBounds
import com.eignex.klause.ir.UndeclaredRealBounds
import com.eignex.klause.ir.numericalOptimalityTolerance
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.parseBigInt

// MPS has no infinity token, so writers mark an absent bound with a magnitude of 1e20 or more. A coefficient
// within 1e-16 is below binary64 resolution beside a unit entry, and one at 1e100 or more is no usable quantity.
internal val mpsMagnitudes: SourceMagnitudes = SourceMagnitudes(
    infiniteBound = SemanticRational.of(parseBigInt("100000000000000000000")),
    smallCoefficient = SemanticRational.of(BIG_ONE, bigIntOf(10_000_000_000_000_000L)),
    largeCoefficient = SemanticRational.of(parseBigInt("1" + "0".repeat(100))),
)

// Every written constraint coefficient is kept: the reading of a zero feasibility tolerance.
internal val mpsLiteralMagnitudes: SourceMagnitudes = SourceMagnitudes(mpsMagnitudes.infiniteBound)

internal fun EffectiveSourceSemantics.effectiveMpsMagnitudes(): SourceMagnitudes = effective.magnitudes
    ?: if (relaxesFeasibility) mpsMagnitudes else mpsLiteralMagnitudes

/**
 * Default binary64 authority, wholly unranged declarations, an absolute feasibility slack, an optimality gap, the
 * infinity marker at 1e20 and the constraint coefficient thresholds 1e-16 and 1e100.
 */
val mpsSemantics: SourceSemantics = SourceSemantics(
    format = SourceFormat.MPS,
    numericAuthority = NumericAuthority.BINARY64_LITERALS,
    undeclaredIntegers = UndeclaredIntegerBounds(0, 1),
    undeclaredReals = UndeclaredRealBounds(lower = SemanticRational.ZERO),
    feasibilityTolerance = numericalSourceTolerance,
    optimalityTolerance = numericalOptimalityTolerance,
    magnitudes = mpsMagnitudes,
)

internal fun MpsModel.effectiveVariableBounds(
    policy: EffectiveSourceSemantics,
    numbers: MpsSourceNumbers?,
    cancellation: ExecutionControl,
    binaryNames: Set<String>,
): List<Pair<MpsSourceNumber?, MpsSourceNumber?>>? = try {
    effectiveVariableBoundsUnchecked(policy, numbers, cancellation, binaryNames)
} catch (_: SourceNumberInterrupted) {
    null
}

private fun MpsModel.effectiveVariableBoundsUnchecked(
    policy: EffectiveSourceSemantics,
    numbers: MpsSourceNumbers?,
    cancellation: ExecutionControl,
    binaryNames: Set<String>,
): List<Pair<MpsSourceNumber?, MpsSourceNumber?>>? {
    val bounds = ArrayList<Pair<MpsSourceNumber?, MpsSourceNumber?>>(variables.size)
    val infinite = policy.effectiveMpsMagnitudes().infiniteBound.fraction()
    val checkpoint = cancellation.sourceNumberCheckpoint()
    val origins = sourceBinaryRanges()
    for ((index, variable) in variables.withIndex()) {
        cancellation.charge(1L)
        if (cancellation()) return null
        val origin = origins?.get(index) ?: MpsRangeOrigin.LITERAL
        val original = numbers?.variableBounds?.get(index) ?: if (origin == MpsRangeOrigin.LITERAL) {
            variable.lower.toVariableLowerSource() to variable.upper.toVariableUpperSource()
        } else {
            variable.lower.toRowBoundSource() to variable.upper.toRowBoundSource()
        }
        val explicitRange = numbers?.explicitVariableRanges?.get(index) ?: (origin != MpsRangeOrigin.IMPLICIT)
        if (explicitRange || variable.name in binaryNames) {
            bounds += original
            continue
        }
        val replacement = if (variable.integer) {
            val range = checkNotNull(policy.effective.undeclaredIntegers)
            range.lower?.let { MpsSourceNumber.bound(BigFraction.ofLong(it)) } to
                range.upper?.let { MpsSourceNumber.bound(BigFraction.ofLong(it)) }
        } else {
            val range = checkNotNull(policy.effective.undeclaredReals)
            range.lower?.let { MpsSourceNumber.bound(BigFraction.of(it.numerator, it.denominator)) } to
                range.upper?.let { MpsSourceNumber.bound(BigFraction.of(it.numerator, it.denominator)) }
        }
        bounds += if (original.first.finiteMps(infinite, checkpoint) == replacement.first?.fraction &&
            original.second.finiteMps(infinite, checkpoint) == replacement.second?.fraction
        ) original else replacement
    }
    return bounds.takeUnless { cancellation() }
}
