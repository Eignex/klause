package com.eignex.klause.formats.lp

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipFunctionSource
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.finishMipFunctionSource
import com.eignex.klause.formats.mipFunctionSource
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.NumericAuthority
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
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
import com.eignex.klause.lowering.lowerQuadraticSource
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

internal data class LpQuadraticTerm(val first: Int, val second: Int, val coefficient: SemanticRational)

/** An exact factor model and the corresponding objective and original LP columns. */
class LpQuadraticModel internal constructor(
    /** Factor model with shared lifted products. */
    val model: Problem,
    /** Objective in source units, if present. */
    val objective: LinearObjectiveSpec?,
    /** Original objective direction. */
    val sense: ObjectiveSense,
    /** Original column names mapped to tagged coordinates in [model]. */
    val columns: Map<String, Int>,
)

/** LP declarations, rows and objective in source units. */
class LpModel internal constructor(
    private val affineSource: LinearSourceProblem,
    /** Row labels in source order. Unnamed rows have generated labels. */
    val rowNames: List<String>,
    private val functions: List<MipFunctionalConstraint> = emptyList(),
    private val quadraticRows: Map<Int, List<LpQuadraticTerm>> = emptyMap(),
    private val quadraticObjective: List<LpQuadraticTerm> = emptyList(),
    private val expressions: MipExpressionSections? = null,
) {
    /** Effective interpretation captured for the full input. */
    val semantics: EffectiveSourceSemantics get() = affineSource.semantics

    /** Source optimization direction, or null for a satisfaction model. */
    val objectiveSense: ObjectiveSense? get() = affineSource.objective?.sense

    /** Whether the input contains an exact analytic relationship. */
    val hasFunctionConstraints: Boolean get() = functions.isNotEmpty() || expressions != null

    /** Whether the input contains nonzero quadratic terms in its objective or rows. */
    val isQuadratic: Boolean get() = quadraticRows.isNotEmpty() || quadraticObjective.isNotEmpty()

    /** Source snapshot for input expressible in the shared linear pipeline. */
    val source: LinearSourceProblem get() {
        if (hasFunctionConstraints) throw LpFormatException("function constraints require functionSource")
        if (isQuadratic) throw LpFormatException("quadratic expressions require a quadratic source")
        return affineSource
    }

    /** Capture the exact function graph and linear factor view, or null for a linear model. */
    fun functionSource(settings: ProblemSettings = ProblemSettings()): MipFunctionSource? =
        functionSource(settings, ExecutionControl.Never)

    /** Capture the exact function graph, returning null if absent or [cancellation] stops lowering. */
    fun functionSource(settings: ProblemSettings, cancellation: ExecutionControl): MipFunctionSource? {
        if (!hasFunctionConstraints) return null
        if (semantics.relaxesFeasibility) {
            throw LpFormatException("function constraints require zero feasibility tolerance")
        }
        val view = if (isQuadratic) {
            val source = captureQuadraticSource(cancellation) ?: return null
            lowerQuadraticSource(source, source.linearized, settings, cancellation)
        } else {
            lowerLinearSource(affineSource, settings, numerical = false, cancellation,
                allowIntegralRealBounds = false)
        } ?: return null
        if (cancellation()) return null
        val source = mipFunctionSource(
            view.model, originalColumns(view.columns), affineSource, functions, view.objective,
            view.objectiveScale, affineSource.objective?.sense ?: ObjectiveSense.MINIMIZE, cancellation, expressions,
        )
        return source.takeUnless { cancellation() }
    }

    /** Capture the original quadratic LP source, or null for a linear source or cancelled capture. */
    fun toQuadraticSourceProblem(cancellation: ExecutionControl = ExecutionControl.Never): QuadraticSourceProblem? {
        if (hasFunctionConstraints) throw LpFormatException("function constraints require functionSource")
        return if (isQuadratic) captureQuadraticSource(cancellation) else null
    }

    /** Lower rows and objective for an exact solve, returning null if linear or [cancellation] stops lowering. */
    fun exactQuadraticModel(
        settings: ProblemSettings = ProblemSettings(),
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): LpQuadraticModel? {
        require(!semantics.relaxesFeasibility) { "an exact quadratic model requires zero feasibility tolerance" }
        val source = toQuadraticSourceProblem(cancellation) ?: return null
        val view = lowerQuadraticSource(source, source.linearized, settings, cancellation) ?: return null
        return LpQuadraticModel(view.model, view.objective, affineSource.objective?.sense ?: ObjectiveSense.MINIMIZE,
            originalColumns(view.columns))
    }

    /** Capture the numerical functions when the graph admits a quadratic lifting. */
    fun numericalFunctionSource(cancellation: ExecutionControl = ExecutionControl.Never): QuadraticSourceProblem? {
        if (!hasFunctionConstraints) return null
        require(semantics.relaxesFeasibility) { "numerical function sources require positive feasibility tolerance" }
        return captureQuadraticSource(cancellation, functions, expressions)
    }

    private fun originalColumns(coordinates: IntArray): Map<String, Int> =
        affineSource.variableValues.mapIndexed { index, variable -> variable.name to coordinates[index] }.toMap()

    private fun captureQuadraticSource(
        stop: ExecutionControl,
        numericalFunctions: List<MipFunctionalConstraint> = emptyList(),
        numericalExpressions: MipExpressionSections? = null,
    ): QuadraticSourceProblem? {
        if (stop()) return null
        val expansion = QuadraticSourceBuilder(affineSource)
        fun lift(terms: List<LpQuadraticTerm>): List<LinearSourceTerm>? = terms.map { term ->
            stop.charge(1L)
            if (stop()) return null
            LinearSourceTerm(expansion.product(term.first, term.second), term.coefficient)
        }
        val rows = affineSource.rowValues.mapIndexed { index, row ->
            stop.charge(1L)
            if (stop()) return null
            val terms = quadraticRows[index] ?: return@mapIndexed row
            LinearSourceRow(row.termValues + (lift(terms) ?: return null), row.lower, row.upper)
        }
        val objective = affineSource.objective?.let { objective ->
            LinearSourceObjective(objective.termValues + (lift(quadraticObjective) ?: return null),
                objective.constant, objective.sense)
        }
        return expansion.finishMipFunctionSource(rows, objective, affineSource.extensions, numericalFunctions, stop,
            numericalExpressions)
    }
}

/** Reads single-objective linear, quadratic and mixed-integer models in LP format. */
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
