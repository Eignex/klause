package com.eignex.klause.formats.lp

import com.eignex.klause.formats.FormatException
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.UndeclaredIntegerBounds
import com.eignex.klause.ir.UndeclaredRealBounds
import com.eignex.klause.ir.numericalOptimalityTolerance
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence

/** Raised for malformed LP input or an unsupported LP construct. */
class LpFormatException(message: String) : FormatException("LP", message)

/** The default numerical policy and nonnegative declaration defaults of an LP source. */
val lpSemantics: SourceSemantics = SourceSemantics(
    format = SourceFormat.LP,
    numericAuthority = NumericAuthority.BINARY64_LITERALS,
    undeclaredIntegers = UndeclaredIntegerBounds(lower = 0),
    undeclaredReals = UndeclaredRealBounds(lower = SemanticRational.ZERO),
    feasibilityTolerance = numericalSourceTolerance,
    optimalityTolerance = numericalOptimalityTolerance,
)

/** LP declarations, rows and objective in source units. */
class LpModel internal constructor(
    /** Source snapshot for the shared linear lowering and execution pipeline. */
    val source: LinearSourceProblem,
    /** Row labels in source order. Unnamed rows have generated labels. */
    val rowNames: List<String>,
)

/** Reads single-objective linear and mixed-integer models in LP format. */
object Lp {
    /** Parse LP [text] under [overrides], retaining written decimals at zero feasibility tolerance. */
    fun parse(text: String, overrides: SemanticOverrides = SemanticOverrides()): LpModel =
        parse(StringCharSource(text), overrides)

    /** Parse [source] line by line under [overrides]. */
    fun parse(source: CharSource, overrides: SemanticOverrides = SemanticOverrides()): LpModel {
        val declared = if (lpSemantics.resolve(overrides).relaxesFeasibility) lpSemantics
        else lpSemantics.copy(numericAuthority = NumericAuthority.DECIMAL_LITERALS)
        return LpReader(LpTokens(source.lineSequence()), declared.resolve(overrides)).read()
    }
}
