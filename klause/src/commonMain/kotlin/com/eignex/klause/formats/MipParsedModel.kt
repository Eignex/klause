package com.eignex.klause.formats

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.semantic
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

// A declared column. The policy ranges an undeclared one by its domain; otherwise an absent bound is infinite.
internal class MipColumn(
    val name: String,
    val integer: Boolean,
    val binary: Boolean,
    val semi: Boolean,
    val undeclared: Boolean,
    val lower: SourceNumber?,
    val upper: SourceNumber?,
)

internal class MipRow(
    val name: String?,
    val terms: MipTerms,
    val lower: SourceNumber?,
    val upper: SourceNumber?,
    val indicator: LinearSourceIndicator?,
)

internal class MipObjective(val terms: MipTerms, val constant: SourceNumber, val omitsZeros: Boolean)

// The constraint coefficients a format reads as written; it reads the others as zero.
internal interface MipCoefficientFilter {
    fun keeps(coefficient: Double, column: String, row: String): Boolean
    fun keeps(coefficient: BigFraction, column: String, row: String): Boolean
}

// The content of one LP or MPS file. Each capture reads the columns and rows once and in order, so they may be views.
// A format error rejects malformed records, a model error a well-formed model without a source representation.
internal class MipParsedModel(
    val columns: List<MipColumn>,
    val rows: List<MipRow>,
    val objective: MipObjective?,
    val sense: ObjectiveSense,
    val relations: List<MipGeneralRelation>,
    val functions: List<MipFunctionalConstraint>,
    val expressions: MipExpressionSections?,
    val formatError: (String) -> Nothing,
    val modelError: (String) -> Nothing = formatError,
    val coefficients: MipCoefficientFilter? = null,
) {
    val hasFunctionConstraints: Boolean get() = functions.isNotEmpty() || expressions != null
    val objectiveSense: ObjectiveSense? get() = if (objective == null) null else sense
}

internal class CapturedMipSource(val source: LinearSourceProblem, val droppedCoefficients: Long)

// Capture the linear part and the relations of a model, or null once `stop` interrupts it.
internal fun MipParsedModel.captureLinear(
    semantics: EffectiveSourceSemantics,
    stop: ExecutionControl,
): CapturedMipSource? = try {
    MipLinearCapture(this, semantics, stop).capture()
} catch (_: SourceNumberInterrupted) {
    null
}

internal fun <T> MipParsedModel.prepare(
    semantics: EffectiveSourceSemantics,
    quadratics: MipQuadraticTerms<T>?,
    rowNames: List<String>,
    settings: ProblemSettings,
    stop: ExecutionControl,
): DeferredSourceOutcome {
    val cancelled = DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
    val captured = captureLinear(semantics, stop) ?: return cancelled
    val affine = captured.source
    val dropped = captured.droppedCoefficients
    val nonlinear = quadratics != null || hasFunctionConstraints
    if (nonlinear && !semantics.relaxesFeasibility) {
        if (hasFunctionConstraints) {
            val quadratic = quadratics?.let {
                affine.captureMipQuadratics(it, stop, foldDeclarations = true) ?: return cancelled
            }
            return MipExactSource(affine, quadratic, rowNames, settings, stop, dropped)
                .prepareFunctions(functions, expressions, sense)
        }
        return MipExactSource(affine, null, rowNames, settings, stop, dropped)
            .prepareQuadratics(requireNotNull(quadratics), objectiveSense)
    }
    val attachment = if (!nonlinear) SourceAttachment(affine, settings) else {
        val terms = quadratics ?: MipQuadraticTerms<T>(emptyList(), { null }) { _, _ -> null }
        val source = affine.captureMipQuadratics(terms, stop, foldDeclarations = false, functions, expressions)
            ?: return if (stop()) cancelled else DeferredSourceOutcome.Declined(TerminationReason.Unsupported)
        SourceAttachment(source, settings)
    }
    return DeferredSourceOutcome.Ready(
        attachment,
        metadata = MipPreparedMetadata(rowNames, droppedCoefficients = dropped),
    )
}

private class MipLinearCapture(
    private val model: MipParsedModel,
    private val semantics: EffectiveSourceSemantics,
    private val stop: ExecutionControl,
) {
    private val checkpoint = stop.sourceNumberCheckpoint()
    private val variables = ArrayList<LinearSourceVariable>(model.columns.size)
    private val binaryColumns = HashSet<Int>()
    private val extensions = ArrayList<LinearSourceExtension>()
    private var droppedCoefficients = 0L

    fun capture(): CapturedMipSource? {
        if (stop()) return null
        for ((index, column) in model.columns.withIndex()) {
            if (stop.stoppedAfter()) return null
            variables += declaration(index, column)
        }
        val rows = ArrayList<LinearSourceRow>(model.rows.size)
        for (row in model.rows) {
            if (stop.stoppedAfter()) return null
            rows += captureRow(row) ?: return null
        }
        val objective = model.objective?.let { captureObjective(it) ?: return null }
        if (stop() || !captureRelations()) return null
        val source = LinearSourceProblem(variables, rows, objective, semantics, binaryColumns, extensions)
        return CapturedMipSource(source, droppedCoefficients).takeUnless { stop() }
    }

    private fun declaration(index: Int, column: MipColumn): LinearSourceVariable {
        val policy = semantics.effective
        val lower: SemanticRational?
        val upper: SemanticRational?
        if (!column.undeclared) {
            lower = column.lower?.let(::exactly)
            upper = if (column.upper === column.lower) lower else column.upper?.let(::exactly)
        } else if (column.integer) {
            val range = checkNotNull(policy.undeclaredIntegers)
            lower = range.lower?.let(SemanticRational::ofLong)
            upper = range.upper?.let(SemanticRational::ofLong)
        } else {
            val range = checkNotNull(policy.undeclaredReals)
            lower = range.lower
            upper = range.upper
        }
        if (column.binary) {
            if (column.semi) model.modelError("a binary column cannot be semi-continuous")
            binaryColumns += index
            return LinearSourceVariable(
                column.name,
                integer = true,
                maxOf(lower ?: SemanticRational.ZERO, SemanticRational.ZERO),
                minOf(upper ?: SemanticRational.ONE, SemanticRational.ONE),
            )
        }
        val declared = LinearSourceVariable(column.name, column.integer, lower, upper)
        return if (column.semi) semiRange(index, declared) else declared
    }

    private fun semiRange(index: Int, declared: LinearSourceVariable): LinearSourceVariable {
        val lower = declared.lower
        val upper = declared.upper
        if (lower == null || lower < SemanticRational.ZERO || (upper != null && upper < SemanticRational.ZERO)) {
            model.modelError("invalid active bounds for semi-continuous column '${declared.name}'")
        }
        if (lower == SemanticRational.ZERO) return declared
        extensions += LinearSourceExtension.SemiRange(index, lower, upper)
        return declared.copy(lower = SemanticRational.ZERO)
    }

    // Repeated row terms stay separate so relative tolerance and equilibration see the authored activities.
    private fun captureRow(row: MipRow): LinearSourceRow? {
        val lower = row.lower?.let(::projected)
        val upper = if (row.upper === row.lower) lower else row.upper?.let(::projected)
        val name = row.name.orEmpty()
        val filter = model.coefficients
        return when (val terms = row.terms) {
            is MipTerms.Binary64 -> {
                val kept = keptDoubles(terms) { column, coefficient ->
                    filter == null || filter.keeps(coefficient, variables[column].name, name)
                } ?: return null
                droppedCoefficients += terms.columns.size - kept.columns.size
                LinearSourceRow.ofOwnedDoubles(kept.columns, kept.coefficients, lower, upper, row.indicator)
            }

            is MipTerms.Written -> {
                val kept = keptNumbers(terms) { column, coefficient ->
                    filter == null || filter.keeps(coefficient, variables[column].name, name)
                } ?: return null
                droppedCoefficients += terms.columns.size - kept.size
                LinearSourceRow(kept, lower, upper, row.indicator)
            }
        }
    }

    private fun captureObjective(objective: MipObjective): LinearSourceObjective? {
        val constant = projected(objective.constant)
        return when (val terms = objective.terms) {
            is MipTerms.Binary64 -> {
                val kept = keptDoubles(terms) { _, coefficient ->
                    if (!coefficient.isFinite()) outOfRange()
                    !objective.omitsZeros || coefficient != 0.0
                } ?: return null
                LinearSourceObjective.ofOwnedDoubles(kept.columns, kept.coefficients, constant, model.sense)
            }

            is MipTerms.Written -> {
                val kept = keptNumbers(terms) { _, coefficient -> !objective.omitsZeros || !coefficient.isZero }
                    ?: return null
                LinearSourceObjective(kept, constant, model.sense)
            }
        }
    }

    // The captured source owns its arrays, so it copies the parsed ones even when it keeps every term.
    private inline fun keptDoubles(
        terms: MipTerms.Binary64,
        keeps: (Int, Double) -> Boolean,
    ): MipTerms.Binary64? {
        val size = terms.columns.size
        val columns = IntArray(size)
        val coefficients = DoubleArray(size)
        var kept = 0
        for (entry in 0 until size) {
            if (stop.stoppedAfter()) return null
            val column = terms.columns[entry]
            val coefficient = terms.coefficients[entry]
            if (!keeps(column, coefficient)) continue
            columns[kept] = column
            coefficients[kept] = coefficient
            kept++
        }
        return if (kept == size) MipTerms.Binary64(columns, coefficients)
        else MipTerms.Binary64(columns.copyOf(kept), coefficients.copyOf(kept))
    }

    private inline fun keptNumbers(
        terms: MipTerms.Written,
        keeps: (Int, BigFraction) -> Boolean,
    ): List<LinearSourceTerm>? {
        val kept = ArrayList<LinearSourceTerm>(terms.columns.size)
        for ((entry, column) in terms.columns.withIndex()) {
            if (stop.stoppedAfter()) return null
            val coefficient = terms.coefficients[entry].toFraction(checkpoint)
            if (keeps(column, coefficient)) {
                kept += LinearSourceTerm(column, coefficient.semantic())
            }
        }
        return kept
    }

    private fun captureRelations(): Boolean {
        if (model.relations.isEmpty()) return true
        val indices = HashMap<String, Int>(variables.size)
        for ((index, variable) in variables.withIndex()) {
            if (stop.stoppedAfter()) return false
            indices[variable.name] = index
        }
        for (relation in model.relations) {
            if (stop.stoppedAfter()) return false
            fun column(name: String): Int = indices[name] ?: model.modelError(
                (if (relation is MipOrderedSet) "ordered set '${relation.name}'" else "general constraint") +
                    " refers to missing column '$name'",
            )
            extensions += relation.capture(::column, stop, model.formatError) ?: return false
        }
        return true
    }

    private fun exactly(number: SourceNumber): SemanticRational =
        number.exactBinary64OrNull()?.let(SemanticRational::fromDouble)
            ?: number.toFraction(checkpoint).semantic()

    // Under a positive tolerance, a side or constant that sums several numbers rounds once.
    private fun projected(number: SourceNumber): SemanticRational {
        if (!semantics.relaxesFeasibility || number.exactBinary64OrNull() != null) return exactly(number)
        val rounded = number.toFraction(checkpoint).toDouble()
        if (!rounded.isFinite()) outOfRange()
        return SemanticRational.fromDouble(rounded)
    }

    private fun outOfRange(): Nothing = model.modelError("a sum of terms exceeds the finite numerical range")
}
