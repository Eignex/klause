package com.eignex.klause.formats.mps

import com.eignex.klause.formats.SourceNumberInterrupted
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
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.solver.validation.checkLinearSourceWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp

internal class CapturedMpsLinearSource(
    val source: LinearSourceProblem,
    val droppedCoefficients: Long,
)

internal class CapturedMpsQuadraticSource(
    val source: QuadraticSourceProblem,
    val droppedCoefficients: Long,
)

/**
 * Capture MPS numbers and effective declarations before constructing an engine view.
 * A parsed model defaults to its parse overrides. Changing between zero and positive tolerance requires reparsing.
 * Returns null when [cancellation] interrupts the capture; no partial source escapes.
 */
fun MpsModel.toLinearSourceProblem(
    semanticOverrides: SemanticOverrides = captureOverrides,
    cancellation: ExecutionControl = ExecutionControl.Never,
): LinearSourceProblem? {
    if (cancellation()) return null
    if (hasFunctionConstraints) throw MpsLoweringException("function constraints require deferred preparation")
    when (rawQuadratics?.resolve(cancellation)) {
        null, MpsQuadraticResolution.Empty -> Unit
        MpsQuadraticResolution.Cancelled -> return null
        is MpsQuadraticResolution.Resolved ->
            throw MpsLoweringException("quadratic terms require MpsModel.toProblem or SourceAttachment")
    }
    return captureLinearSource(resolveCapture(semanticOverrides), cancellation)?.source
}

/**
 * Check declaration-order coordinates against a captured MPS source and its resolved tolerance.
 * Returns null for a rejected point or an interrupted check.
 */
fun LinearSourceProblem.checkMpsWitness(
    values: List<BigFraction>,
    cancellation: ExecutionControl = ExecutionControl.Never,
): LinearSourceWitness? {
    require(semantics.declared.format == SourceFormat.MPS) { "MPS witness checking requires an MPS source" }
    return (checkLinearSourceWitness(this, values, cancellation) as? LinearSourceCheck.Accepted)?.witness
}

internal fun MpsModel.captureLinearSource(
    policy: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
): CapturedMpsLinearSource? = try {
    captureLinearSourceUnchecked(policy, cancellation)
} catch (_: SourceNumberInterrupted) {
    null
}

private fun MpsModel.captureLinearSourceUnchecked(
    policy: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
): CapturedMpsLinearSource? {
    if (cancellation()) return null
    val checkpoint = cancellation.sourceNumberCheckpoint()
    val numbers = sourceNumbers()
    val binaryNames = buildSet {
        extensions?.binaryColumns?.let(::addAll)
        extensions?.general?.forEach { addAll(it.binaryColumns) }
    }
    val magnitudes = policy.effectiveMpsMagnitudes()
    val infinite = magnitudes.infiniteBound.fraction()
    val finiteBoundMaxKept = if (numbers == null) maxDoubleStrictlyBelow(infinite) else 0.0
    val coefficients = MpsRowCoefficientPolicy(magnitudes)
    val declarations = ArrayList<LinearSourceVariable>(variables.size)
    val extensionRows = ArrayList<LinearSourceExtension>()
    val semiColumns = extensions?.semiColumns.orEmpty()
    val binaryColumns = binaryNames.takeIf { it.isNotEmpty() }?.let { HashSet<Int>(it.size) }
    val declaredOk = if (numbers == null) {
        captureBinaryDeclarations(
            policy, finiteBoundMaxKept, binaryNames, semiColumns, binaryColumns, declarations, extensionRows,
            cancellation,
        )
    } else {
        captureExactDeclarations(
            policy, numbers, infinite, checkpoint, binaryNames, semiColumns, binaryColumns, declarations,
            extensionRows, cancellation,
        )
    }
    if (!declaredOk) return null
    var droppedCoefficients = 0L
    val rows = ArrayList<LinearSourceRow>(constraints.size)
    for ((index, row) in constraints.withIndex()) {
        if (cancellation.stoppedAfter()) return null
        val decimals = numbers?.constraintCoefficients?.get(index)
        val capturedRow = if (decimals == null) {
            captureBinaryRow(row, coefficients, finiteBoundMaxKept, cancellation) { droppedCoefficients++ }
        } else {
            captureExactRow(row, decimals, numbers.constraintBounds[index], coefficients, infinite, checkpoint,
                cancellation) { droppedCoefficients++ }
        } ?: return null
        rows += capturedRow
    }
    val capturedObjective = captureObjective(numbers, checkpoint, cancellation)
    if (cancellation()) return null
    if (!captureExtensions(extensionRows, cancellation)) return null
    val source = LinearSourceProblem(declarations, rows, capturedObjective, policy, binaryColumns.orEmpty(),
        extensionRows).takeUnless { cancellation() } ?: return null
    return CapturedMpsLinearSource(source, droppedCoefficients)
}

@Suppress("LongParameterList")
private fun MpsModel.captureBinaryDeclarations(
    policy: EffectiveSourceSemantics,
    finiteBoundMaxKept: Double,
    binaryNames: Set<String>,
    semiColumns: Set<String>,
    binaryColumns: MutableSet<Int>?,
    declarations: MutableList<LinearSourceVariable>,
    extensionRows: MutableList<LinearSourceExtension>,
    cancellation: ExecutionControl,
): Boolean {
    val origins = sourceBinaryRanges()
    val defaultIntLower = policy.effective.undeclaredIntegers?.lower?.let(SemanticRational::ofLong)
    val defaultIntUpper = policy.effective.undeclaredIntegers?.upper?.let(SemanticRational::ofLong)
    val defaultRealLower = policy.effective.undeclaredReals?.lower
    val defaultRealUpper = policy.effective.undeclaredReals?.upper
    for ((index, variable) in variables.withIndex()) {
        if (cancellation.stoppedAfter()) return false
        val origin = origins?.get(index) ?: MpsRangeOrigin.LITERAL
        val isBinary = variable.name in binaryNames
        val lowerValue: SemanticRational?
        val upperValue: SemanticRational?
        if (origin == MpsRangeOrigin.IMPLICIT && !isBinary) {
            lowerValue = if (variable.integer) defaultIntLower else defaultRealLower
            upperValue = if (variable.integer) defaultIntUpper else defaultRealUpper
        } else if (origin == MpsRangeOrigin.LITERAL) {
            lowerValue = variable.lower.finiteLiteralLowerDouble()
            upperValue = variable.upper.finiteLiteralUpperDouble()
        } else {
            lowerValue = variable.lower.finiteParsedMpsDouble(finiteBoundMaxKept)
            upperValue = if (variable.upper == variable.lower) lowerValue
            else variable.upper.finiteParsedMpsDouble(finiteBoundMaxKept)
        }
        declarations += finalizeDeclaration(
            index, variable, lowerValue, upperValue, isBinary, semiColumns, binaryColumns, extensionRows,
        )
    }
    return true
}

@Suppress("LongParameterList")
private fun MpsModel.captureExactDeclarations(
    policy: EffectiveSourceSemantics,
    numbers: MpsSourceNumbers,
    infinite: BigFraction,
    checkpoint: (Long) -> Unit,
    binaryNames: Set<String>,
    semiColumns: Set<String>,
    binaryColumns: MutableSet<Int>?,
    declarations: MutableList<LinearSourceVariable>,
    extensionRows: MutableList<LinearSourceExtension>,
    cancellation: ExecutionControl,
): Boolean {
    val bounds = effectiveVariableBounds(policy, numbers, cancellation, binaryNames) ?: return false
    for ((index, variable) in variables.withIndex()) {
        if (cancellation.stoppedAfter()) return false
        val (lower, upper) = bounds[index]
        val lowerValue = lower.finiteMps(infinite, checkpoint)?.let(SemanticRational::fromFraction)
        val upperValue = if (upper === lower) lowerValue
        else upper.finiteMps(infinite, checkpoint)?.let(SemanticRational::fromFraction)
        declarations += finalizeDeclaration(
            index, variable, lowerValue, upperValue, variable.name in binaryNames, semiColumns, binaryColumns,
            extensionRows,
        )
    }
    return true
}

@Suppress("LongParameterList")
private fun finalizeDeclaration(
    index: Int,
    variable: MpsVar,
    lowerValue: SemanticRational?,
    upperValue: SemanticRational?,
    isBinary: Boolean,
    semiColumns: Set<String>,
    binaryColumns: MutableSet<Int>?,
    extensionRows: MutableList<LinearSourceExtension>,
): LinearSourceVariable {
    val declaration = LinearSourceVariable(variable.name, variable.integer, lowerValue, upperValue)
    return when {
        isBinary -> {
            if (variable.name in semiColumns) {
                throw MpsLoweringException("a binary column cannot be semi-continuous")
            }
            checkNotNull(binaryColumns).add(index)
            declaration.copy(
                integer = true,
                lower = maxOf(lowerValue ?: SemanticRational.ZERO, SemanticRational.ZERO),
                upper = minOf(upperValue ?: SemanticRational.ONE, SemanticRational.ONE),
            )
        }

        variable.name in semiColumns ->
            declaration.captureSemiRange(index, extensionRows) { throw MpsLoweringException(it) }
        else -> declaration
    }
}

private inline fun MpsModel.captureBinaryRow(
    row: MpsConstraint,
    coefficients: MpsRowCoefficientPolicy,
    finiteBoundMaxKept: Double,
    cancellation: ExecutionControl,
    onDrop: () -> Unit,
): LinearSourceRow? {
    val rowIndices = row.indices
    val rowCoeffs = row.coeffs
    val n = rowIndices.size
    var keptCols: IntArray? = null
    var keptCoeffs: DoubleArray? = null
    var keptCount = 0
    for (entry in 0 until n) {
        if (cancellation.stoppedAfter()) return null
        val coeff = rowCoeffs[entry]
        if (!coefficients.retainDouble(coeff, variables[rowIndices[entry]].name, row.name)) {
            if (keptCols == null) {
                keptCols = IntArray(n)
                keptCoeffs = DoubleArray(n)
                rowIndices.copyInto(keptCols, 0, 0, entry)
                rowCoeffs.copyInto(keptCoeffs, 0, 0, entry)
                keptCount = entry
            }
            onDrop()
        } else if (keptCols != null) {
            keptCols[keptCount] = rowIndices[entry]
            checkNotNull(keptCoeffs)[keptCount] = coeff
            keptCount++
        }
    }
    val finalCols = if (keptCols == null) rowIndices.copyOf() else keptCols.copyOf(keptCount)
    val finalCoeffs = if (keptCoeffs == null) rowCoeffs.copyOf() else keptCoeffs.copyOf(keptCount)
    val lowerValue = row.lower.finiteParsedMpsDouble(finiteBoundMaxKept)
    val upperValue = if (row.upper == row.lower) lowerValue else row.upper.finiteParsedMpsDouble(finiteBoundMaxKept)
    return LinearSourceRow.ofOwnedDoubles(
        finalCols, finalCoeffs, lowerValue, upperValue,
        row.indicator?.let { LinearSourceIndicator(it.column, it.whenOne) },
    )
}

@Suppress("LongParameterList")
private inline fun MpsModel.captureExactRow(
    row: MpsConstraint,
    decimals: List<MpsSourceNumber>,
    bounds: Pair<MpsSourceNumber?, MpsSourceNumber?>,
    coefficients: MpsRowCoefficientPolicy,
    infinite: BigFraction,
    noinline checkpoint: (Long) -> Unit,
    cancellation: ExecutionControl,
    onDrop: () -> Unit,
): LinearSourceRow? {
    val terms = ArrayList<LinearSourceTerm>(row.indices.size)
    for (entry in row.indices.indices) {
        if (cancellation.stoppedAfter()) return null
        val fraction = decimals[entry].source.toFraction(checkpoint)
        val coefficient = coefficients.retained(fraction, variables[row.indices[entry]].name, row.name)
        if (coefficient == null) {
            onDrop()
            continue
        }
        terms += LinearSourceTerm(row.indices[entry], coefficient)
    }
    val (lower, upper) = bounds
    val lowerValue = lower.finiteMps(infinite, checkpoint)?.let(SemanticRational::fromFraction)
    val upperValue = if (upper === lower) lowerValue
    else upper.finiteMps(infinite, checkpoint)?.let(SemanticRational::fromFraction)
    return LinearSourceRow(
        terms, lowerValue, upperValue,
        row.indicator?.let { LinearSourceIndicator(it.column, it.whenOne) },
    )
}

private fun MpsModel.captureObjective(
    numbers: MpsSourceNumbers?,
    checkpoint: (Long) -> Unit,
    cancellation: ExecutionControl,
): LinearSourceObjective? {
    val original = objective
    if (original.name.isEmpty() && original.indices.isEmpty() && extensions?.expressions?.objective == null) return null
    if (numbers == null) {
        val objCols = original.indices
        val objCoeffs = original.coeffs
        for (entry in objCols.indices) {
            if (cancellation.stoppedAfter()) return null
            require(objCoeffs[entry].isFinite()) { "MPS source number must be finite" }
        }
        require(original.constant.isFinite()) { "MPS source number must be finite" }
        return LinearSourceObjective.ofOwnedDoubles(
            objCols.copyOf(), objCoeffs.copyOf(), SemanticRational.fromDouble(original.constant), sense,
        )
    }
    val terms = ArrayList<LinearSourceTerm>(original.indices.size)
    for (entry in original.indices.indices) {
        if (cancellation.stoppedAfter()) return null
        val fraction = numbers.objectiveCoefficients[entry].source.toFraction(checkpoint)
        terms += LinearSourceTerm(original.indices[entry], SemanticRational.fromFraction(fraction))
    }
    val constant = numbers.objectiveConstant.source.toFraction(checkpoint)
    return LinearSourceObjective(terms, SemanticRational.fromFraction(constant), sense)
}

private fun Double?.finiteParsedMpsDouble(maxKept: Double): SemanticRational? {
    if (this == null || isInfinite()) return null
    require(!isNaN()) { "MPS source number must be finite" }
    return if (abs(this) <= maxKept) SemanticRational.fromDouble(this) else null
}

private fun Double?.finiteLiteralLowerDouble(): SemanticRational? {
    if (this == null || this == Double.NEGATIVE_INFINITY) return null
    require(isFinite()) { "MPS source number must be finite" }
    return SemanticRational.fromDouble(this)
}

private fun Double?.finiteLiteralUpperDouble(): SemanticRational? {
    if (this == null || this == Double.POSITIVE_INFINITY) return null
    require(isFinite()) { "MPS source number must be finite" }
    return SemanticRational.fromDouble(this)
}

private fun MpsModel.captureExtensions(
    target: MutableList<LinearSourceExtension>,
    cancellation: ExecutionControl,
): Boolean {
    val written = extensions ?: return true
    val indices = HashMap<String, Int>(variables.size)
    for ((index, variable) in variables.withIndex()) {
        if (cancellation.stoppedAfter()) return false
        indices[variable.name] = index
    }
    if (written.semiColumns.any { it !in indices }) throw MpsLoweringException("missing semi-continuous column")
    if (written.binaryColumns.any { it !in indices }) throw MpsLoweringException("missing binary column")
    for (set in written.orderedSets) {
        val record = "ordered set '${set.name}'"
        val captured = set.capture(
            column = { name -> indices.extensionColumn(name, record) },
            cancellation = cancellation,
            error = ::mpsError,
        ) ?: return false
        target += captured
    }
    for (constraint in written.general) {
        if (cancellation.stoppedAfter()) return false
        val captured = constraint.capture(
            column = { name -> indices.extensionColumn(name, "general constraint") },
            cancellation = cancellation,
            error = ::mpsError,
        ) ?: return false
        target += captured
    }
    return true
}

internal class MpsRowCoefficientPolicy(magnitudes: SourceMagnitudes) {
    private val small = magnitudes.smallCoefficient.fraction()
    private val large = magnitudes.largeCoefficient?.fraction()
    private val dropsSmall = small.signum() > 0
    private val smallBelowOne = small < BigFraction.ONE
    private val negativeSmall = small.negated()
    private val negativeLarge = large?.negated()
    private val largeMaxKeptDouble = large?.let(::maxDoubleStrictlyBelow) ?: Double.POSITIVE_INFINITY
    private val smallMaxDroppedDouble = if (dropsSmall) maxDoubleAtMost(small) else -1.0

    // Exact binary64 fast path: finite doubles are totally ordered and discrete, so `largeMaxKeptDouble` and
    // `smallMaxDroppedDouble` partition them identically to `retained(BigFraction.ofDouble(value), ...)`.
    fun retainDouble(value: Double, term: String, row: String): Boolean {
        require(value.isFinite()) { "MPS source number must be finite" }
        if (large == null && !dropsSmall) return true
        val magnitude = abs(value)
        if (large != null && magnitude > largeMaxKeptDouble) {
            throw MpsLoweringException(
                "coefficient of '$term' in row '$row' reaches the large coefficient threshold " +
                    "$large; raise or lift it with `largeCoefficient` " +
                    "(--source-large-coefficient <N>|none)",
            )
        }
        return !dropsSmall || magnitude > smallMaxDroppedDouble
    }

    // Null represents a coefficient the source policy reads as zero.
    fun retained(fraction: BigFraction, term: String, row: String): SemanticRational? {
        if (large == null && !dropsSmall) return SemanticRational.fromFraction(fraction)
        val sign = fraction.signum()
        val limit = if (sign < 0) negativeLarge else large
        if (limit != null && (if (sign < 0) fraction <= limit else fraction >= limit)) {
            throw MpsLoweringException(
                "coefficient of '$term' in row '$row' reaches the large coefficient threshold " +
                    "$large; raise or lift it with `largeCoefficient` " +
                    "(--source-large-coefficient <N>|none)",
            )
        }
        val drop = when {
            !dropsSmall -> false
            smallBelowOne && fraction.isInteger -> sign == 0
            sign < 0 -> fraction >= negativeSmall
            else -> fraction <= small
        }
        return if (drop) null else SemanticRational.fromFraction(fraction)
    }
}

private fun maxDoubleStrictlyBelow(limit: BigFraction): Double {
    if (limit.signum() <= 0) return -1.0
    var candidate = limit.toDouble()
    if (candidate.isInfinite()) return Double.POSITIVE_INFINITY
    while (candidate >= 0.0) {
        val exact = BigFraction.ofDouble(candidate) ?: break
        if (exact < limit) break
        if (candidate == 0.0) return -1.0
        candidate = candidate.nextDown()
    }
    while (candidate < Double.MAX_VALUE) {
        val up = candidate.nextUp()
        val exact = BigFraction.ofDouble(up) ?: break
        if (exact >= limit) break
        candidate = up
    }
    return candidate
}

private fun maxDoubleAtMost(limit: BigFraction): Double {
    if (limit.signum() < 0) return -1.0
    var candidate = limit.toDouble()
    if (candidate.isInfinite()) return Double.POSITIVE_INFINITY
    while (candidate > 0.0) {
        val exact = BigFraction.ofDouble(candidate) ?: break
        if (exact <= limit) break
        candidate = candidate.nextDown()
    }
    while (candidate < Double.MAX_VALUE) {
        val up = candidate.nextUp()
        val exact = BigFraction.ofDouble(up) ?: break
        if (exact > limit) break
        candidate = up
    }
    return candidate
}

private fun Map<String, Int>.extensionColumn(name: String, record: String): Int =
    this[name] ?: throw MpsLoweringException("$record refers to missing column '$name'")
