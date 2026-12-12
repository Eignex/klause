package com.eignex.klause.formats.nl

import com.eignex.klause.formats.FormatException
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceSemanticsOwner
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

/** Captured source and objective for an ASCII NL model. */
class AmplNlModel internal constructor(
    /** Linear or polynomial source with its declaration interpretation. */
    val source: SourceSemanticsOwner,
    /** Count of coordinates in the NL file's variable block. */
    val variableCount: Int,
    /** Objective over a polynomial source. Linear sources capture their objective directly. */
    val objective: QuadraticObjectiveSpec? = null,
    /** Source optimization direction, or null for a satisfaction model. */
    val sense: ObjectiveSense? = null,
)

/** Reads affine and polynomial models in the ASCII AMPL NL representation. */
object AmplNl {
    /** Capture the supported declarations, constraints and objective in [text] under [overrides]. */
    fun parse(text: String, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel =
        parse(StringCharSource(text), overrides)

    /** Capture the AMPL problem from [source] under [overrides]. */
    fun parse(source: CharSource, overrides: SemanticOverrides = SemanticOverrides()): AmplNlModel {
        val declared = if (amplNlSemantics.resolve(overrides).relaxesFeasibility) amplNlSemantics
        else amplNlSemantics.copy(numericAuthority = NumericAuthority.DECIMAL_LITERALS)
        return NlReader(NlLines(source.lineSequence()), declared.resolve(overrides)).read()
    }
}
