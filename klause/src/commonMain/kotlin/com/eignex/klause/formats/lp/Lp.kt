package com.eignex.klause.formats.lp

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.MipGeneralRelation
import com.eignex.klause.formats.MipOrderedSet
import com.eignex.klause.formats.MipPreparedMetadata
import com.eignex.klause.formats.MipQuadraticTerms
import com.eignex.klause.formats.captureMipQuadratics
import com.eignex.klause.formats.captureSemiRange
import com.eignex.klause.formats.mapMipColumns
import com.eignex.klause.formats.mipFunctionSource
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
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
import com.eignex.klause.lowering.QuadraticSourceTerm
import com.eignex.klause.lowering.lowerLinearSource
import com.eignex.klause.lowering.lowerQuadraticSource
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.pipeline.DeferredSource
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.lineSequence
import com.eignex.util.numbers.BigFraction

/** Raised for malformed LP input or an unsupported LP construct. */
class LpFormatException(message: String) : FormatException("LP", message)

internal fun lpError(message: String): Nothing = throw LpFormatException(message)

/** The default numerical policy and nonnegative declaration defaults of an LP source. */
val lpSemantics: SourceSemantics = SourceSemantics(
    format = SourceFormat.LP,
    numericAuthority = NumericAuthority.BINARY64_LITERALS,
    undeclaredIntegers = UndeclaredIntegerBounds(lower = 0),
    undeclaredReals = UndeclaredRealBounds(lower = SemanticRational.ZERO),
    feasibilityTolerance = numericalSourceTolerance,
    optimalityTolerance = numericalOptimalityTolerance,
)

internal class LpParsedColumn(
    val name: String,
    val index: Int,
    val general: Boolean,
    val declaredBinary: Boolean,
    val semi: Boolean,
    val lower: BigFraction?,
    val upper: BigFraction?,
    val hasLower: Boolean,
    val hasUpper: Boolean,
    val guarded: Boolean,
)

internal data class LpRawTerm(val column: Int, val coefficient: BigFraction)

internal data class LpRawQuadraticTerm(val first: Int, val second: Int, val coefficient: BigFraction)

internal class LpParsedRow(
    val label: String?,
    val terms: List<LpRawTerm>,
    val quadraticTerms: List<LpRawQuadraticTerm>,
    val lower: BigFraction?,
    val upper: BigFraction?,
    val indicator: LinearSourceIndicator?,
)

internal class LpParsedObjective(
    val sense: ObjectiveSense,
    val terms: List<LpRawTerm>,
    val constant: BigFraction,
    val quadraticTerms: List<LpRawQuadraticTerm>,
)

private class CapturedLpSource(
    val affine: LinearSourceProblem,
    val quadraticRows: Map<Int, List<QuadraticSourceTerm>>,
    val quadraticObjective: List<QuadraticSourceTerm>,
) {
    val isQuadratic: Boolean get() = quadraticRows.isNotEmpty() || quadraticObjective.isNotEmpty()
}

/** Parsed LP declarations, rows, objective and extensions awaiting budgeted preparation. */
class LpModel internal constructor(
    /** Effective interpretation captured for the full input. */
    override val semantics: EffectiveSourceSemantics,
    private val columns: List<LpParsedColumn>,
    private val rows: List<LpParsedRow>,
    private val objective: LpParsedObjective?,
    private val orderedSets: List<MipOrderedSet>,
    private val generalConstraints: List<MipGeneralRelation>,
    private val functions: List<MipFunctionalConstraint>,
    private val expressions: MipExpressionSections?,
) : DeferredSource {
    /** Source optimization direction, or null for a satisfaction model. */
    override val embeddedObjectiveSense: ObjectiveSense?
        get() = objective?.sense ?: if (expressions?.objective != null) ObjectiveSense.MINIMIZE else null

    /** Whether the input contains an exact analytic relationship. */
    val hasFunctionConstraints: Boolean get() = functions.isNotEmpty() || expressions != null

    /** Whether the input contains quadratic objective or constraint blocks. */
    val isQuadratic: Boolean
        get() = objective?.quadraticTerms?.isNotEmpty() == true || rows.any { it.quadraticTerms.isNotEmpty() }

    /** Row labels in source order. Unnamed rows have generated labels. */
    val rowNames: List<String> by lazy(LazyThreadSafetyMode.NONE) {
        val rowLabels = rows.map { it.label } + expressions?.rows.orEmpty().map { it.name }
        val used = rowLabels.filterNotNull().toHashSet()
        var next = 1
        rowLabels.map { label ->
            label ?: generateSequence { "c${next++}" }.first(used::add)
        }
    }

    override fun prepare(
        settings: ProblemSettings,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        if (cancellation()) return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        val captured = captureSource(cancellation)
            ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        val names = rowNames
        return when {
            hasFunctionConstraints -> prepareFunctions(captured, names, settings, cancellation)
            captured.isQuadratic -> prepareQuadratic(captured, names, settings, cancellation)
            else -> DeferredSourceOutcome.Ready(
                attachment = SourceAttachment(captured.affine, settings),
                metadata = MipPreparedMetadata(names),
            )
        }
    }

    private fun prepareFunctions(
        captured: CapturedLpSource,
        names: List<String>,
        settings: ProblemSettings,
        cancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        if (semantics.relaxesFeasibility) {
            val source = captureQuadraticSource(captured, cancellation, functions, expressions)
                ?: return DeferredSourceOutcome.Declined(
                    if (cancellation()) TerminationReason.Cancelled else TerminationReason.Unsupported,
                )
            return DeferredSourceOutcome.Ready(
                SourceAttachment(source, settings), metadata = MipPreparedMetadata(names),
            )
        }
        val view = if (captured.isQuadratic) {
            val source = captureQuadraticSource(captured, cancellation, foldDeclarations = true)
                ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
            lowerQuadraticSource(source, source.linearized, settings, cancellation, allowBooleanIndicators = false)
        } else {
            lowerLinearSource(
                captured.affine, settings, numerical = false, cancellation,
                allowIntegralRealBounds = false, allowBooleanIndicators = false,
            )
        } ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        val originalCols = originalColumns(captured.affine, view.columns, cancellation)
            ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        val functionSource = mipFunctionSource(
            view.model, originalCols, captured.affine, functions, view.objective,
            view.objectiveScale, embeddedObjectiveSense ?: ObjectiveSense.MINIMIZE, cancellation, expressions,
        )?.takeUnless { cancellation() } ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        return DeferredSourceOutcome.Ready(
            attachment = SourceAttachment(functionSource.problem, settings),
            metadata = MipPreparedMetadata(
                rowNames = names,
                functionColumnNames = functionSource.columnNames,
                analytic = true,
            ),
        )
    }

    private fun prepareQuadratic(
        captured: CapturedLpSource,
        names: List<String>,
        settings: ProblemSettings,
        cancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        if (semantics.relaxesFeasibility) {
            val source = captureQuadraticSource(captured, cancellation)
                ?: return DeferredSourceOutcome.Declined(
                    if (cancellation()) TerminationReason.Cancelled else TerminationReason.Unsupported,
                )
            return DeferredSourceOutcome.Ready(
                SourceAttachment(source, settings), metadata = MipPreparedMetadata(names),
            )
        }
        val source = captureQuadraticSource(captured, cancellation, foldDeclarations = true)
            ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        val view = lowerQuadraticSource(source, source.linearized, settings, cancellation)
            ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        val originalCols = originalColumns(captured.affine, view.columns, cancellation)
            ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        return DeferredSourceOutcome.Ready(
            attachment = SourceAttachment(view.model),
            quadraticObjective = view.objective?.toQuadraticObjectiveSpec(),
            sense = embeddedObjectiveSense,
            metadata = MipPreparedMetadata(rowNames = names, exactColumns = originalCols),
        )
    }

    private fun captureSource(cancellation: ExecutionControl): CapturedLpSource? {
        if (cancellation()) return null
        val logicalBinaries = collectLogicalBinaries(cancellation) ?: return null
        val columnIndices = HashMap<String, Int>(columns.size)
        val variables = ArrayList<LinearSourceVariable>(columns.size)
        val binaryColumns = HashSet<Int>()
        val extensions = ArrayList<LinearSourceExtension>()
        for (column in columns) {
            cancellation.charge(1L)
            if (cancellation()) return null
            columnIndices[column.name] = column.index
            val logicalBinary = column.name in logicalBinaries
            if (logicalBinary && column.semi) {
                lpError("a logical operand cannot be semi-continuous")
            }
            val declaredBinary = column.declaredBinary || logicalBinary
            if (declaredBinary && column.semi) {
                lpError("column '${column.name}' cannot be both binary and semi-continuous")
            }
            val binary = declaredBinary || column.guarded
            if (binary) binaryColumns.add(column.index)
            val declaration = columnDeclaration(column, declaredBinary, binary)
            variables += if (column.semi) {
                declaration.captureSemiRange(column.index, extensions, ::lpError)
            } else declaration
        }
        val linearRows = ArrayList<LinearSourceRow>(rows.size)
        val quadraticRows = HashMap<Int, List<QuadraticSourceTerm>>()
        for ((rowIndex, row) in rows.withIndex()) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val terms = captureRowTerms(row.terms, cancellation) ?: return null
            linearRows += LinearSourceRow(
                terms, row.lower?.let { project(it).semantic() },
                row.upper?.let { project(it).semantic() }, row.indicator,
            )
            if (row.quadraticTerms.isNotEmpty()) {
                val quadTerms = coalesceQuadraticTerms(row.quadraticTerms, cancellation) ?: return null
                if (quadTerms.isNotEmpty()) quadraticRows[rowIndex] = quadTerms
            }
        }
        val capturedObjective = objective ?: if (expressions?.objective != null) {
            LpParsedObjective(ObjectiveSense.MINIMIZE, emptyList(), BigFraction.ZERO, emptyList())
        } else null
        val linearObjective = capturedObjective?.let { parsed ->
            val terms = coalesceLinearTerms(parsed.terms, cancellation) ?: return null
            LinearSourceObjective(terms, project(parsed.constant).semantic(), parsed.sense)
        }
        val quadraticObjective = if (capturedObjective != null && capturedObjective.quadraticTerms.isNotEmpty()) {
            coalesceQuadraticTerms(capturedObjective.quadraticTerms, cancellation) ?: return null
        } else emptyList()
        if (!captureExtensions(columnIndices, extensions, cancellation)) return null
        if (cancellation()) return null
        val affine = LinearSourceProblem(variables, linearRows, linearObjective, semantics, binaryColumns, extensions)
        return CapturedLpSource(affine, quadraticRows, quadraticObjective)
    }

    private fun collectLogicalBinaries(cancellation: ExecutionControl): Set<String>? {
        val logicalBinaries = HashSet<String>()
        for (constraint in generalConstraints) {
            cancellation.charge(1L)
            if (cancellation()) return null
            for (name in constraint.binaryColumns) {
                cancellation.charge(1L)
                if (cancellation()) return null
                logicalBinaries.add(name)
            }
        }
        return logicalBinaries
    }

    private fun captureExtensions(
        columnIndices: Map<String, Int>,
        extensions: MutableList<LinearSourceExtension>,
        cancellation: ExecutionControl,
    ): Boolean {
        for (set in orderedSets) {
            cancellation.charge(1L)
            if (cancellation()) return false
            extensions += set.capture(
                column = { name -> columnIndices.getValue(name) },
                cancellation = cancellation,
                error = ::lpError,
            ) ?: return false
        }
        for (constraint in generalConstraints) {
            cancellation.charge(1L)
            if (cancellation()) return false
            extensions += constraint.capture(
                column = { name -> columnIndices.getValue(name) },
                cancellation = cancellation,
                error = ::lpError,
            ) ?: return false
        }
        return true
    }

    private fun columnDeclaration(
        column: LpParsedColumn,
        declaredBinary: Boolean,
        binary: Boolean,
    ): LinearSourceVariable {
        if (!binary) return nonbinaryDeclaration(column)
        val integerDeclaration = if (column.general && !declaredBinary) {
            nonbinaryDeclaration(column)
        } else null
        val lower = integerDeclaration?.lower ?: column.lower?.semantic()
        val upper = integerDeclaration?.upper ?: column.upper?.semantic()
        return LinearSourceVariable(
            column.name,
            true,
            maxOf(lower ?: SemanticRational.ZERO, SemanticRational.ZERO),
            minOf(upper ?: SemanticRational.ONE, SemanticRational.ONE),
        )
    }

    private fun nonbinaryDeclaration(column: LpParsedColumn): LinearSourceVariable {
        val integer = column.general
        if (column.hasLower || column.hasUpper) {
            return LinearSourceVariable(column.name, integer, column.lower?.semantic(), column.upper?.semantic())
        }
        val policy = semantics.effective
        return if (integer) {
            val range = requireNotNull(policy.undeclaredIntegers)
            LinearSourceVariable(
                column.name, true,
                range.lower?.let(SemanticRational::ofLong),
                range.upper?.let(SemanticRational::ofLong),
            )
        } else {
            val range = requireNotNull(policy.undeclaredReals)
            LinearSourceVariable(column.name, false, range.lower, range.upper)
        }
    }

    // Keep repeated row terms separate so relative tolerance and equilibration see the authored activities.
    private fun captureRowTerms(
        raw: List<LpRawTerm>,
        cancellation: ExecutionControl,
    ): List<LinearSourceTerm>? {
        if (raw.isEmpty()) return emptyList()
        val result = ArrayList<LinearSourceTerm>(raw.size)
        for (term in raw) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val coefficient = project(term.coefficient)
            if (!coefficient.isZero) result += LinearSourceTerm(term.column, coefficient.semantic())
        }
        return result
    }

    private fun coalesceLinearTerms(
        raw: List<LpRawTerm>,
        cancellation: ExecutionControl,
    ): List<LinearSourceTerm>? {
        if (raw.isEmpty()) return emptyList()
        val sums = LinkedHashMap<Int, BigFraction>(raw.size)
        for (term in raw) {
            cancellation.charge(1L)
            if (cancellation()) return null
            sums[term.column] = (sums[term.column] ?: BigFraction.ZERO) + term.coefficient
        }
        val result = ArrayList<LinearSourceTerm>(sums.size)
        for ((column, sum) in sums) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val coefficient = project(sum)
            if (!coefficient.isZero) result += LinearSourceTerm(column, coefficient.semantic())
        }
        return result
    }

    private fun coalesceQuadraticTerms(
        raw: List<LpRawQuadraticTerm>,
        cancellation: ExecutionControl,
    ): List<QuadraticSourceTerm>? {
        if (raw.isEmpty()) return emptyList()
        val sums = LinkedHashMap<Pair<Int, Int>, BigFraction>(raw.size)
        for (term in raw) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val pair = minOf(term.first, term.second) to maxOf(term.first, term.second)
            sums[pair] = (sums[pair] ?: BigFraction.ZERO) + term.coefficient
        }
        val result = ArrayList<QuadraticSourceTerm>(sums.size)
        for ((pair, sum) in sums) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val coefficient = project(sum)
            if (!coefficient.isZero) result += QuadraticSourceTerm(pair.first, pair.second, coefficient.semantic())
        }
        return result
    }

    private fun project(value: BigFraction): BigFraction = if (!semantics.relaxesFeasibility) value else
        BigFraction.ofDouble(value.toDouble()) ?: lpError("a sum of LP terms exceeds the finite numerical range")

    private fun originalColumns(
        affineSource: LinearSourceProblem,
        coordinates: IntArray,
        stop: ExecutionControl,
    ): Map<String, Int>? =
        affineSource.variableValues.mapMipColumns(coordinates, stop) { name, term -> name to term }?.toMap()

    private fun captureQuadraticSource(
        captured: CapturedLpSource,
        stop: ExecutionControl,
        numericalFunctions: List<MipFunctionalConstraint> = emptyList(),
        numericalExpressions: MipExpressionSections? = null,
        foldDeclarations: Boolean = false,
    ): QuadraticSourceProblem? = captured.affine.captureMipQuadratics(
        MipQuadraticTerms(captured.quadraticObjective, captured.quadraticRows::get) { _, term -> term },
        stop, foldDeclarations, numericalFunctions, numericalExpressions,
    )
}

private fun BigFraction.semantic(): SemanticRational = SemanticRational.of(num, den)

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
