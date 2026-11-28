package com.eignex.klause.formats.mps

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
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt

// MPS has no infinity token, so writers mark an absent bound with a magnitude of 1e20 or more.
internal val mpsMagnitudes: SourceMagnitudes = SourceMagnitudes(
    infiniteBound = SemanticRational.of(parseBigInt("100000000000000000000")),
)

internal fun EffectiveSourceSemantics.effectiveMpsMagnitudes(): SourceMagnitudes = effective.magnitudes ?: mpsMagnitudes

internal fun SemanticRational.toBigFraction(): BigFraction = BigFraction.of(numerator, denominator)

/**
 * Decimal authority, wholly unranged declaration defaults, an absolute feasibility slack, an optimality gap and
 * the infinity marker at 1e20.
 */
val mpsSemantics: SourceSemantics = SourceSemantics(
    format = SourceFormat.MPS,
    numericAuthority = NumericAuthority.DECIMAL_LITERALS,
    undeclaredIntegers = UndeclaredIntegerBounds(0, 1),
    undeclaredReals = UndeclaredRealBounds(lower = SemanticRational.ZERO),
    feasibilityTolerance = numericalSourceTolerance,
    optimalityTolerance = numericalOptimalityTolerance,
    magnitudes = mpsMagnitudes,
)

internal fun MpsModel.effectiveVariableBounds(
    policy: EffectiveSourceSemantics,
    numbers: MpsSourceNumbers,
    cancellation: ExecutionControl,
): List<Pair<MpsSourceNumber?, MpsSourceNumber?>>? {
    val bounds = ArrayList<Pair<MpsSourceNumber?, MpsSourceNumber?>>(variables.size)
    val infinite = policy.effectiveMpsMagnitudes().infiniteBound.toBigFraction()
    for ((index, variable) in variables.withIndex()) {
        cancellation.charge(1L)
        if (cancellation()) return null
        val original = numbers.variableBounds[index]
        if (numbers.explicitVariableRanges[index]) {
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
        bounds += if (original.first.finiteMps(infinite)?.fraction == replacement.first?.fraction &&
            original.second.finiteMps(infinite)?.fraction == replacement.second?.fraction
        ) original else replacement
    }
    return bounds.takeUnless { cancellation() }
}
