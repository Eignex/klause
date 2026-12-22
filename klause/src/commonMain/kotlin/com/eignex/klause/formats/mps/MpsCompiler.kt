package com.eignex.klause.formats.mps

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.MipFunctionSource
import com.eignex.klause.formats.mapMipColumns
import com.eignex.klause.formats.mipFunctionSource
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.ir.Term
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Raised when an MPS source model cannot be represented by klause's lowering. */
class MpsLoweringException(msg: String) : IllegalArgumentException("MPS: $msg")

/** One MPS column in declaration order, for rendering a solution value back by name. */
data class MpsColumn(
    /** The column's declared name. */
    val name: String,
    /** True when the column is an LP-only continuous (real) variable, false for a discrete variable. */
    val real: Boolean,
    /** The backing variable id — a real var id when [real], a Boolean var id when [bool], else an integer var id. */
    val id: Int,
    /** True when the column is backed by a Boolean variable. */
    val bool: Boolean = false,
)

/** An [MpsModel] lowered to a klause model. */
@Suppress("UndocumentedPublicFunction")
class MpsCompiled(
    /** The compiled solver problem — integer variables for integer columns and proven integral definitions,
     *  with LP-only continuous variables for the remaining float columns. */
    val model: Problem,
    /** Objective, or `null` for a feasibility instance (no `N` row). */
    val objective: LinearObjectiveSpec?,
    /** True when the objective is a maximise. */
    val maximize: Boolean,
    /** Columns in declaration order, each mapping a name to its integer- or real-variable id. */
    val columns: List<MpsColumn>,
    /** Positive multiplier from source objective units to retained working objective units. */
    val objectiveScale: Long,
    /** Count of the source's continuous columns (zero for a pure-integer instance). */
    val floatColumns: Int,
) : SourceSemanticsOwner {
    override val semantics: EffectiveSourceSemantics get() = model.semantics
    private var sourceModel: LinearSourceProblem? = null
    private var sourceMismatch: String? = null
    internal val declarations: LinearSourceProblem get() = checkNotNull(sourceModel)

    /** Whether lowered rows, bounds and objective retain the source under its effective declaration policy. */
    val sourceExact: Boolean get() = sourceModel != null && sourceMismatch == null

    /** The first source value the lowered model does not retain, if any. */
    val sourceDifference: String?
        get() = if (sourceModel == null) "compiled model lacks source mapping" else sourceMismatch

    internal fun withLinearSource(
        source: LinearSourceProblem,
        mismatch: String?,
    ): MpsCompiled = apply {
        check(sourceModel == null) { "MPS source model is already attached" }
        require(source.semantics == semantics) { "MPS source interpretation differs from the compiled model" }
        sourceModel = source
        sourceMismatch = mismatch
    }

    fun copy(
        model: Problem = this.model,
        objective: LinearObjectiveSpec? = this.objective,
        maximize: Boolean = this.maximize,
        columns: List<MpsColumn> = this.columns,
        objectiveScale: Long = this.objectiveScale,
        floatColumns: Int = this.floatColumns,
    ): MpsCompiled {
        val result = MpsCompiled(model, objective, maximize, columns, objectiveScale, floatColumns)
        if (model === this.model && objective === this.objective && columns === this.columns &&
            maximize == this.maximize && objectiveScale == this.objectiveScale && floatColumns == this.floatColumns
        ) {
            result.sourceModel = sourceModel
            result.sourceMismatch = sourceMismatch
        }
        return result
    }

    operator fun component1(): Problem = model
    operator fun component2(): LinearObjectiveSpec? = objective
    operator fun component3(): Boolean = maximize
    operator fun component4(): List<MpsColumn> = columns
    operator fun component5(): Long = objectiveScale
    operator fun component6(): Int = floatColumns

    override fun equals(other: Any?): Boolean = other is MpsCompiled &&
        model == other.model && objective == other.objective && maximize == other.maximize &&
        columns == other.columns && objectiveScale == other.objectiveScale && floatColumns == other.floatColumns

    override fun hashCode(): Int {
        var result = model.hashCode()
        result = 31 * result + (objective?.hashCode() ?: 0)
        result = 31 * result + maximize.hashCode()
        result = 31 * result + columns.hashCode()
        result = 31 * result + objectiveScale.hashCode()
        return 31 * result + floatColumns
    }

    override fun toString(): String = "MpsCompiled(model=$model, objective=$objective, maximize=$maximize, " +
        "columns=$columns, objectiveScale=$objectiveScale, floatColumns=$floatColumns)"
}

/**
 * Compile one captured MPS source through the shared working view under its effective policy.
 * Positive-tolerance quadratics use [com.eignex.klause.solver.pipeline.SourceAttachment] to retain
 * original residual checks.
 */
fun MpsModel.toProblem(
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    semanticOverrides: SemanticOverrides = captureOverrides,
): MpsCompiled = checkNotNull(toProblem(settings, semanticOverrides, ExecutionControl.Never))

/** Compile the captured source, returning null if [cancellation] stops preparation. */
fun MpsModel.toProblem(
    settings: ProblemSettings,
    semanticOverrides: SemanticOverrides,
    cancellation: ExecutionControl,
): MpsCompiled? {
    if (hasFunctionConstraints) throw MpsLoweringException("function constraints require deferred preparation")
    when (val resolved = rawQuadratics?.resolve(cancellation)) {
        null, MpsQuadraticResolution.Empty -> Unit
        MpsQuadraticResolution.Cancelled -> return null
        is MpsQuadraticResolution.Resolved ->
            return compileQuadratics(resolved.sections, settings, semanticOverrides, cancellation)
    }
    val source = captureLinearSource(resolveCapture(semanticOverrides), cancellation)?.source ?: return null
    return compileMpsView(source, settings, cancellation, allowProjection = source.semantics.relaxesFeasibility)
}

internal fun List<LinearSourceVariable>.mapMpsColumns(
    coordinates: IntArray,
    stop: ExecutionControl,
): List<MpsColumn>? = mapMipColumns(coordinates, stop) { name, term ->
    when {
        Term.isReal(term) -> MpsColumn(name, real = true, id = Term.realVar(term))
        Term.isBool(term) -> MpsColumn(name, real = false, id = Lit.variable(Term.lit(term)), bool = true)
        else -> MpsColumn(name, real = false, id = Term.intVar(term))
    }
}

private fun MpsModel.compileMpsView(
    source: LinearSourceProblem,
    settings: ProblemSettings,
    stop: ExecutionControl,
    allowProjection: Boolean,
    allowIntegralRealBounds: Boolean = true,
    allowBooleanIndicators: Boolean = true,
): MpsCompiled? {
    val declarations = source.variableValues
    // Rational zero has one value; the fresh compatibility view retains explicit binary64 bound signs.
    val negativeZero = (-0.0).toRawBits()
    val view = lowerLinearSource(
        source, settings, allowProjection, stop, allowIntegralRealBounds,
        allowBooleanIndicators = allowBooleanIndicators,
    ) { index, upper ->
        val declaration = declarations[index]
        val literal = variables[index]
        if (upper) declaration.upper == SemanticRational.ZERO && literal.upper?.toRawBits() == negativeZero
        else declaration.lower == SemanticRational.ZERO && literal.lower?.toRawBits() == negativeZero
    } ?: return null
    val objectiveScale = checkNotNull(view.objectiveScale.toLongExactOrNull()) {
        "shared MPS objective multiplier does not fit a signed word"
    }
    val columns = declarations.mapMpsColumns(view.columns, stop) ?: return null
    return MpsCompiled(
        view.model,
        view.objective,
        source.objective?.sense == ObjectiveSense.MAXIMIZE,
        columns,
        objectiveScale,
        declarations.count { !it.integer },
    ).withLinearSource(
        source,
        if (view.exact) null else projectionDifference(source, stop)
            ?: "working projection differs from source numbers",
    ).takeUnless { stop() }
}

private fun MpsModel.projectionDifference(source: LinearSourceProblem, stop: ExecutionControl): String? {
    val declarations = source.variableValues
    for (variable in declarations) {
        if (stop()) return null
        if (listOfNotNull(variable.lower, variable.upper).any { !it.projectsExactly() }) {
            return "column bound '${variable.name}'"
        }
    }
    for ((index, row) in source.rowValues.withIndex()) {
        if (stop()) return null
        for (term in row.termValues) {
            if (stop()) return null
            if (!term.coefficient.projectsExactly()) return "row '${constraints[index].name}' coefficient"
        }
        if (listOfNotNull(row.lower, row.upper).any { !it.projectsExactly() }) {
            return "row '${constraints[index].name}' bound"
        }
    }
    for (term in source.objective?.termValues.orEmpty()) {
        if (stop()) return null
        if (!term.coefficient.projectsExactly()) return "objective coefficient '${declarations[term.column].name}'"
    }
    return if (source.objective?.constant?.projectsExactly() == false) "objective constant" else null
}

private fun SemanticRational.projectsExactly(): Boolean {
    val value = BigFraction.of(numerator, denominator)
    return BigFraction.ofDouble(value.toDouble()) == value
}

internal class PreparedMpsFunctionSource(
    val source: MipFunctionSource,
    val droppedCoefficients: Long,
)

internal fun MpsModel.prepareFunctionSource(
    sections: MpsQuadraticSections?,
    settings: ProblemSettings,
    overrides: SemanticOverrides,
    cancellation: ExecutionControl,
): PreparedMpsFunctionSource? {
    val functions = extensions?.functions.orEmpty()
    if (!hasFunctionConstraints) return null
    val policy = resolveCapture(overrides)
    if (policy.relaxesFeasibility) throw MpsLoweringException("function constraints require zero feasibility tolerance")
    val (compiled, dropped) = if (sections != null) {
        compileQuadraticsWithCount(sections, settings, overrides, cancellation) ?: return null
    } else {
        val captured = captureLinearSource(policy, cancellation) ?: return null
        val view = compileMpsView(
            captured.source, settings, cancellation, allowProjection = false,
            allowIntegralRealBounds = false, allowBooleanIndicators = false,
        ) ?: return null
        view to captured.droppedCoefficients
    }
    val columns = compiled.columns.associate { column ->
        if (cancellation()) return null
        column.name to (if (column.real) Term.ofRealVar(column.id) else Term.ofIntVar(column.id))
    }
    val source = mipFunctionSource(
        compiled.model, columns, compiled.declarations, functions, compiled.objective,
        BigFraction.ofLong(compiled.objectiveScale), sense, cancellation, extensions?.expressions,
    )?.takeUnless { cancellation() } ?: return null
    return PreparedMpsFunctionSource(source, dropped)
}
