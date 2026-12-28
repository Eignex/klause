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
import com.eignex.util.numbers.BIG_ONE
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
