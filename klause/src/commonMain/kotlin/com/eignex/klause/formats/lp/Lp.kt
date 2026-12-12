package com.eignex.klause.formats.lp

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MipFunctionSource
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.mipFunctionSource
import com.eignex.klause.formats.mipNumericalFunctionRows
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.UndeclaredIntegerBounds
import com.eignex.klause.ir.UndeclaredRealBounds
import com.eignex.klause.ir.numericalOptimalityTolerance
import com.eignex.klause.ir.numericalSourceTolerance
import com.eignex.klause.lowering.QuadraticSourceBuilder
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.util.ExecutionControl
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
    private val affineSource: LinearSourceProblem,
    /** Row labels in source order. Unnamed rows have generated labels. */
    val rowNames: List<String>,
    private val functions: List<MipFunctionalConstraint> = emptyList(),
) {
    /** Effective interpretation captured for the full input. */
    val semantics: EffectiveSourceSemantics get() = affineSource.semantics

    /** Whether the input contains an exact analytic relationship. */
    val hasFunctionConstraints: Boolean get() = functions.isNotEmpty()

    /** Source snapshot for input expressible in the shared linear pipeline. */
    val source: LinearSourceProblem get() {
        if (hasFunctionConstraints) throw LpFormatException("function constraints require functionSource")
        return affineSource
    }

    /** Capture the exact function graph and linear factor view, or null for a linear model. */
    fun functionSource(settings: ProblemSettings = ProblemSettings()): MipFunctionSource? {
        if (!hasFunctionConstraints) return null
        if (semantics.relaxesFeasibility) {
            throw LpFormatException("function constraints require zero feasibility tolerance")
        }
        val view = checkNotNull(lowerLinearSource(affineSource, settings, numerical = false, ExecutionControl.Never,
            allowIntegralRealBounds = false))
        val columns = affineSource.variableValues.mapIndexed { index, variable ->
            variable.name to view.columns[index]
        }.toMap()
        return mipFunctionSource(view.model, columns, functions, view.objective, view.objectiveScale,
            affineSource.objective?.sense ?: ObjectiveSense.MINIMIZE)
    }

    /** Capture the numerical functions when the graph admits a quadratic lifting. */
    fun numericalFunctionSource(cancellation: ExecutionControl = ExecutionControl.Never): QuadraticSourceProblem? {
        if (functions.isEmpty()) return null
        require(semantics.relaxesFeasibility) { "numerical function sources require positive feasibility tolerance" }
        val expansion = QuadraticSourceBuilder(affineSource)
        val original = expansion.finish(affineSource.rowValues, affineSource.objective)
        val rows = expansion.mipNumericalFunctionRows(functions, cancellation) ?: return null
        return expansion.finish(affineSource.rowValues + rows.map { it.row }, affineSource.objective,
            original, rows.map { it.function })
    }
}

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
