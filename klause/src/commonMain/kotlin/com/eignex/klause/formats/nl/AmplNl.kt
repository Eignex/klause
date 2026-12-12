package com.eignex.klause.formats.nl

import com.eignex.klause.formats.FormatException
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.numericalOptimalityTolerance
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence

/** Raised for malformed or unsupported AMPL NL input. */
class AmplNlFormatException(message: String) : FormatException("NL", message)

/** The default numerical policy for AMPL files with explicitly stated variable bounds. */
val amplNlSemantics: SourceSemantics = SourceSemantics(
    format = SourceFormat.AMPL_NL,
    numericAuthority = NumericAuthority.BINARY64_LITERALS,
    feasibilityTolerance = numericalSourceTolerance,
    optimalityTolerance = numericalOptimalityTolerance,
)

/** Reads the ASCII representation of affine AMPL NL models. */
object AmplNl {
    /** Capture the affine declarations, constraints and objective in [text] under [overrides]. */
    fun parse(text: String, overrides: SemanticOverrides = SemanticOverrides()): LinearSourceProblem =
        parse(StringCharSource(text), overrides)

    /** Capture the affine AMPL problem from [source] under [overrides]. */
    fun parse(source: CharSource, overrides: SemanticOverrides = SemanticOverrides()): LinearSourceProblem {
        val declared = if (amplNlSemantics.resolve(overrides).relaxesFeasibility) amplNlSemantics
        else amplNlSemantics.copy(numericAuthority = NumericAuthority.DECIMAL_LITERALS)
        return NlReader(NlLines(source.lineSequence()), declared.resolve(overrides)).read()
    }
}
