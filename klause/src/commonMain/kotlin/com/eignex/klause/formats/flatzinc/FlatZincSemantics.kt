package com.eignex.klause.formats.flatzinc

import com.eignex.klause.config.MINIZINC_UNBOUNDED_DEFAULT
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.ir.UndeclaredIntegerBounds
import com.eignex.klause.ir.UndeclaredRealBounds
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.klause.util.toDoubleExactOrNull

/** FlatZinc's declared defaults, independent of solver or resource selection. */
val flatZincSemantics: SourceSemantics = SourceSemantics(
    format = SourceFormat.FLATZINC,
    numericAuthority = NumericAuthority.BINARY64_LITERALS,
    floats = FloatSemantics.Continuous,
    undeclaredIntegers = UndeclaredIntegerBounds(-MINIZINC_UNBOUNDED_DEFAULT, MINIZINC_UNBOUNDED_DEFAULT),
    undeclaredReals = UndeclaredRealBounds(),
    feasibilityTolerance = numericalSourceTolerance,
)

internal class FlatZincSemantics(
    private val unboundedIntLo: Long? = null,
    private val unboundedIntHi: Long? = null,
    private val exactFloats: Boolean = false,
) {
    fun resolve(overrides: SemanticOverrides): EffectiveSourceSemantics {
        val defaults = checkNotNull(flatZincSemantics.undeclaredIntegers)
        val legacy = flatZincSemantics.copy(
            feasibilityTolerance = if (exactFloats) SourceTolerance() else flatZincSemantics.feasibilityTolerance,
            undeclaredIntegers = UndeclaredIntegerBounds(
                unboundedIntLo ?: defaults.lower,
                unboundedIntHi ?: defaults.upper,
            ),
        )
        val effective = legacy.resolve(overrides).effective
        return EffectiveSourceSemantics(flatZincSemantics, effective)
    }
}

internal fun SemanticRational.sourceRealBound(): Double = requireNotNull(fraction().toDoubleExactOrNull()) {
    "undeclared real bound cannot be represented exactly in binary64"
}
