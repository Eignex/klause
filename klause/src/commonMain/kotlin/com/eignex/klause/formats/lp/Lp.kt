package com.eignex.klause.formats.lp

import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.MipExactSource
import com.eignex.klause.formats.MipExpressionSections
import com.eignex.klause.formats.MipFunctionalConstraint
import com.eignex.klause.formats.MipGeneralRelation
import com.eignex.klause.formats.MipOrderedSet
import com.eignex.klause.formats.MipPreparedMetadata
import com.eignex.klause.formats.MipQuadraticTerms
import com.eignex.klause.formats.SourceNumber
import com.eignex.klause.formats.SourceNumberInterrupted
import com.eignex.klause.formats.captureMipQuadratics
import com.eignex.klause.formats.captureSemiRange
import com.eignex.klause.formats.sourceNumberCheckpoint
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
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.source.DeferredSource
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.MutableIntIntMap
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
    val lower: SourceNumber?,
    val upper: SourceNumber?,
    val hasLower: Boolean,
    val hasUpper: Boolean,
    val guarded: Boolean,
)

internal data class LpRawTerm(val column: Int, val coefficient: SourceNumber)

internal data class LpRawQuadraticTerm(val first: Int, val second: Int, val coefficient: SourceNumber)

internal class LpParsedRow(
    val label: String?,
    val terms: List<LpRawTerm>,
    val quadraticTerms: List<LpRawQuadraticTerm>,
    val lower: SourceNumber?,
    val upper: SourceNumber?,
    val indicator: LinearSourceIndicator?,
    val doubleColumns: IntArray? = null,
    val doubleCoeffs: DoubleArray? = null,
)

internal class LpParsedObjective(
    val sense: ObjectiveSense,
    val terms: List<LpRawTerm>,
    val constant: SourceNumber,
    val quadraticTerms: List<LpRawQuadraticTerm>,
    val doubleColumns: IntArray? = null,
    val doubleCoeffs: DoubleArray? = null,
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
        return when {
            semantics.relaxesFeasibility && (hasFunctionConstraints || captured.isQuadratic) -> {
                val source = captureQuadraticSource(captured, cancellation, functions, expressions)
                    ?: return DeferredSourceOutcome.Declined(
                        if (cancellation()) TerminationReason.Cancelled else TerminationReason.Unsupported,
                    )
                DeferredSourceOutcome.Ready(
                    SourceAttachment(source, settings), metadata = MipPreparedMetadata(rowNames),
                )
            }
            hasFunctionConstraints || captured.isQuadratic -> prepareExact(captured, settings, cancellation)
            else -> DeferredSourceOutcome.Ready(
                attachment = SourceAttachment(captured.affine, settings),
                metadata = MipPreparedMetadata(rowNames),
            )
        }
    }

    private fun prepareExact(
        captured: CapturedLpSource,
        settings: ProblemSettings,
        cancellation: ExecutionControl,
    ): DeferredSourceOutcome {
        val quadratic = if (captured.isQuadratic) {
            captureQuadraticSource(captured, cancellation, foldDeclarations = true)
                ?: return DeferredSourceOutcome.Declined(TerminationReason.Cancelled)
        } else null
        val source = MipExactSource(captured.affine, quadratic, rowNames, settings, cancellation)
        return if (hasFunctionConstraints) {
            source.prepareFunctions(functions, expressions, embeddedObjectiveSense ?: ObjectiveSense.MINIMIZE)
        } else source.prepareQuadratics(embeddedObjectiveSense)
    }

    private fun captureSource(cancellation: ExecutionControl): CapturedLpSource? = try {
        captureSourceUnchecked(cancellation)
    } catch (_: SourceNumberInterrupted) {
        null
    }

    private fun captureSourceUnchecked(cancellation: ExecutionControl): CapturedLpSource? {
        if (cancellation()) return null
        val checkpoint = cancellation.sourceNumberCheckpoint()
        val columnIndices = HashMap<String, Int>(columns.size)
        val variables = ArrayList<LinearSourceVariable>(columns.size)
        val binaryColumns = HashSet<Int>()
        val extensions = ArrayList<LinearSourceExtension>()
        for (column in columns) {
            if (cancellation.stoppedAfter()) return null
            columnIndices[column.name] = column.index
            val binary = column.declaredBinary || column.guarded
            if (binary) binaryColumns.add(column.index)
            val declaration = columnDeclaration(column, binary, checkpoint)
            variables += if (column.semi) {
                declaration.captureSemiRange(column.index, extensions, ::lpError)
            } else declaration
        }
        val linearRows = ArrayList<LinearSourceRow>(rows.size)
        val quadraticRows = HashMap<Int, List<QuadraticSourceTerm>>()
        for ((rowIndex, row) in rows.withIndex()) {
            if (cancellation.stoppedAfter()) return null
            val lower = row.lower?.let { projectSemantic(it, checkpoint) }
            val upper = if (row.upper === row.lower) lower else row.upper?.let { projectSemantic(it, checkpoint) }
            val doubleCols = row.doubleColumns
            val doubleCoeffs = row.doubleCoeffs
            linearRows += if (doubleCols != null && doubleCoeffs != null) {
                captureDoubleRow(doubleCols, doubleCoeffs, lower, upper, row.indicator, cancellation) ?: return null
            } else {
                val terms = captureRowTerms(row.terms, cancellation, checkpoint) ?: return null
                LinearSourceRow(terms, lower, upper, row.indicator)
            }
            if (row.quadraticTerms.isNotEmpty()) {
                val quadTerms = coalesceQuadraticTerms(row.quadraticTerms, cancellation, checkpoint) ?: return null
                if (quadTerms.isNotEmpty()) quadraticRows[rowIndex] = quadTerms
            }
        }
        val capturedObjective = objective ?: if (expressions?.objective != null) {
            LpParsedObjective(ObjectiveSense.MINIMIZE, emptyList(), SourceNumber.ZERO, emptyList())
        } else null
        val linearObjective = capturedObjective?.let { parsed ->
            val constant = projectSemantic(parsed.constant, checkpoint)
            val doubleCols = parsed.doubleColumns
            val doubleCoeffs = parsed.doubleCoeffs
            if (doubleCols != null && doubleCoeffs != null) {
                coalesceDoubleObjective(doubleCols, doubleCoeffs, constant, parsed.sense, cancellation) ?: return null
            } else {
                val terms = coalesceLinearTerms(parsed.terms, cancellation, checkpoint) ?: return null
                LinearSourceObjective(terms, constant, parsed.sense)
            }
        }
        val quadraticObjective = if (capturedObjective != null && capturedObjective.quadraticTerms.isNotEmpty()) {
            coalesceQuadraticTerms(capturedObjective.quadraticTerms, cancellation, checkpoint) ?: return null
        } else emptyList()
        if (!captureExtensions(columnIndices, extensions, cancellation)) return null
        if (cancellation()) return null
        val affine = LinearSourceProblem(variables, linearRows, linearObjective, semantics, binaryColumns, extensions)
        return CapturedLpSource(affine, quadraticRows, quadraticObjective)
    }

    private fun captureExtensions(
        columnIndices: Map<String, Int>,
        extensions: MutableList<LinearSourceExtension>,
        cancellation: ExecutionControl,
    ): Boolean {
        for (relation in orderedSets + generalConstraints) {
            if (cancellation.stoppedAfter()) return false
            extensions += relation.capture(columnIndices::getValue, cancellation, ::lpError) ?: return false
        }
        return true
    }

    private fun columnDeclaration(
        column: LpParsedColumn,
        binary: Boolean,
        checkpoint: (Long) -> Unit,
    ): LinearSourceVariable {
        if (!binary) return nonbinaryDeclaration(column, checkpoint)
        val integerDeclaration = if (column.general && !column.declaredBinary) {
            nonbinaryDeclaration(column, checkpoint)
        } else null
        val lower = integerDeclaration?.lower ?: column.lower?.let { boundSemantic(it, checkpoint) }
        val upper = integerDeclaration?.upper ?: column.upper?.let { boundSemantic(it, checkpoint) }
        return LinearSourceVariable(
            column.name,
            true,
            maxOf(lower ?: SemanticRational.ZERO, SemanticRational.ZERO),
            minOf(upper ?: SemanticRational.ONE, SemanticRational.ONE),
        )
    }

    private fun nonbinaryDeclaration(
        column: LpParsedColumn,
        checkpoint: (Long) -> Unit,
    ): LinearSourceVariable {
        val integer = column.general
        if (column.hasLower || column.hasUpper) {
            return LinearSourceVariable(
                column.name,
                integer,
                column.lower?.let { boundSemantic(it, checkpoint) },
                column.upper?.let { boundSemantic(it, checkpoint) },
            )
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
    private fun captureDoubleRow(
        rawCols: IntArray,
        rawCoeffs: DoubleArray,
        lower: SemanticRational?,
        upper: SemanticRational?,
        indicator: LinearSourceIndicator?,
        cancellation: ExecutionControl,
    ): LinearSourceRow? {
        val n = rawCols.size
        if (n == 0) return LinearSourceRow.ofOwnedDoubles(emptyIntArray(), emptyDoubleArray(), lower, upper, indicator)
        var compactedCols: IntArray? = null
        var compactedCoeffs: DoubleArray? = null
        var kept = 0
        for (i in 0 until n) {
            if (cancellation.stoppedAfter()) return null
            val coeff = rawCoeffs[i]
            if (coeff == 0.0) {
                if (compactedCols == null) {
                    compactedCols = IntArray(n)
                    compactedCoeffs = DoubleArray(n)
                    rawCols.copyInto(compactedCols, 0, 0, i)
                    rawCoeffs.copyInto(compactedCoeffs, 0, 0, i)
                    kept = i
                }
            } else if (compactedCols != null) {
                compactedCols[kept] = rawCols[i]
                checkNotNull(compactedCoeffs)[kept] = coeff
                kept++
            }
        }
        val finalCols = if (compactedCols == null) rawCols.copyOf() else compactedCols.copyOf(kept)
        val finalCoeffs = if (compactedCoeffs == null) rawCoeffs.copyOf() else compactedCoeffs.copyOf(kept)
        return LinearSourceRow.ofOwnedDoubles(finalCols, finalCoeffs, lower, upper, indicator)
    }

    private fun coalesceDoubleObjective(
        rawCols: IntArray,
        rawCoeffs: DoubleArray,
        constant: SemanticRational,
        sense: ObjectiveSense,
        cancellation: ExecutionControl,
    ): LinearSourceObjective? {
        val n = rawCols.size
        if (n == 0) {
            return LinearSourceObjective.ofOwnedDoubles(emptyIntArray(), emptyDoubleArray(), constant, sense)
        }
        val outCols = IntArray(n)
        val outCoeffs = DoubleArray(n)
        var size = 0
        var maxCol = -1
        var slotByCol: MutableIntIntMap? = null
        var duplicateSums: HashMap<Int, BigFraction>? = null
        for (i in 0 until n) {
            if (cancellation.stoppedAfter()) return null
            val col = rawCols[i]
            val coeff = rawCoeffs[i]
            val existing = when {
                col > maxCol -> -1
                size > 0 && outCols[size - 1] == col -> size - 1
                else -> {
                    val map = slotByCol ?: MutableIntIntMap(maxOf(8, size * 2)).also { built ->
                        for (k in 0 until size) built.put(outCols[k], k)
                        slotByCol = built
                    }
                    map.getOrDefault(col, -1)
                }
            }
            if (existing >= 0) {
                val sums = duplicateSums ?: HashMap<Int, BigFraction>().also { duplicateSums = it }
                val previous = sums[existing] ?: checkNotNull(BigFraction.ofDouble(outCoeffs[existing]))
                val next = previous + checkNotNull(BigFraction.ofDouble(coeff))
                sums[existing] = next
            } else {
                outCols[size] = col
                outCoeffs[size] = coeff
                slotByCol?.put(col, size)
                if (col > maxCol) maxCol = col
                size++
            }
        }
        var kept = 0
        for (k in 0 until size) {
            if (cancellation.stoppedAfter()) return null
            val sum = duplicateSums?.get(k)
            val coeff = if (sum != null) {
                val projected = sum.toDouble()
                if (!projected.isFinite()) lpError("a sum of LP terms exceeds the finite numerical range")
                projected
            } else {
                outCoeffs[k]
            }
            if (coeff != 0.0) {
                outCols[kept] = outCols[k]
                outCoeffs[kept] = coeff
                kept++
            }
        }
        return LinearSourceObjective.ofOwnedDoubles(outCols.copyOf(kept), outCoeffs.copyOf(kept), constant, sense)
    }

    private fun boundSemantic(source: SourceNumber, checkpoint: (Long) -> Unit): SemanticRational {
        if (semantics.relaxesFeasibility) {
            source.exactBinary64OrNull()?.let { return SemanticRational.fromDouble(it) }
        }
        return source.toFraction(checkpoint).semantic()
    }

    private fun projectSemantic(source: SourceNumber, checkpoint: (Long) -> Unit): SemanticRational {
        if (!semantics.relaxesFeasibility) return source.toFraction(checkpoint).semantic()
        source.exactBinary64OrNull()?.let { return SemanticRational.fromDouble(it) }
        val projected = source.toFraction(checkpoint).toDouble()
        if (!projected.isFinite()) lpError("a sum of LP terms exceeds the finite numerical range")
        return SemanticRational.fromDouble(projected)
    }

    // Keep repeated row terms separate so relative tolerance and equilibration see the authored activities.
    private fun captureRowTerms(
        raw: List<LpRawTerm>,
        cancellation: ExecutionControl,
        checkpoint: (Long) -> Unit,
    ): List<LinearSourceTerm>? {
        if (raw.isEmpty()) return emptyList()
        val result = ArrayList<LinearSourceTerm>(raw.size)
        for (term in raw) {
            if (cancellation.stoppedAfter()) return null
            val coefficient = project(term.coefficient.toFraction(checkpoint))
            if (!coefficient.isZero) result += LinearSourceTerm(term.column, coefficient.semantic())
        }
        return result
    }

    private fun coalesceLinearTerms(
        raw: List<LpRawTerm>,
        cancellation: ExecutionControl,
        checkpoint: (Long) -> Unit,
    ): List<LinearSourceTerm>? = coalesceTerms(
        raw, cancellation, { it.column }, { it.coefficient.toFraction(checkpoint) },
    ) { column, coefficient -> LinearSourceTerm(column, coefficient) }

    private fun coalesceQuadraticTerms(
        raw: List<LpRawQuadraticTerm>,
        cancellation: ExecutionControl,
        checkpoint: (Long) -> Unit,
    ): List<QuadraticSourceTerm>? = coalesceTerms(
        raw,
        cancellation,
        { minOf(it.first, it.second) to maxOf(it.first, it.second) },
        { it.coefficient.toFraction(checkpoint) },
    ) { pair, coefficient -> QuadraticSourceTerm(pair.first, pair.second, coefficient) }

    private inline fun <T, K, R> coalesceTerms(
        raw: List<T>,
        cancellation: ExecutionControl,
        key: (T) -> K,
        coefficient: (T) -> BigFraction,
        term: (K, SemanticRational) -> R,
    ): List<R>? {
        if (raw.isEmpty()) return emptyList()
        val sums = LinkedHashMap<K, BigFraction>(raw.size)
        for (entry in raw) {
            if (cancellation.stoppedAfter()) return null
            val column = key(entry)
            sums[column] = (sums[column] ?: BigFraction.ZERO) + coefficient(entry)
        }
        val result = ArrayList<R>(sums.size)
        for ((column, sum) in sums) {
            if (cancellation.stoppedAfter()) return null
            val projected = project(sum)
            if (!projected.isZero) result += term(column, projected.semantic())
        }
        return result
    }

    private fun project(value: BigFraction): BigFraction = if (!semantics.relaxesFeasibility) value else
        BigFraction.ofDouble(value.toDouble()) ?: lpError("a sum of LP terms exceeds the finite numerical range")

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
