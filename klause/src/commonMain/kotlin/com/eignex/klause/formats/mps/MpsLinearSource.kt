package com.eignex.klause.formats.mps

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceIndicator
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceRow
import com.eignex.klause.ir.LinearSourceTerm
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceMagnitudes
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.solver.validation.checkLinearSourceWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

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
    if (hasFunctionConstraints) throw MpsLoweringException("function constraints require functionSource")
    if (isQuadratic) throw MpsLoweringException("quadratic terms require MpsModel.toProblem")
    return captureLinearSource(resolveCapture(semanticOverrides), cancellation)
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
): LinearSourceProblem? {
    if (cancellation()) return null
    val numbers = sourceNumbers()
    val binaryNames = extensions?.general?.flatMapTo(HashSet()) { it.binaryColumns }.orEmpty()
    val bounds = effectiveVariableBounds(policy, numbers, cancellation, binaryNames) ?: return null
    val magnitudes = policy.effectiveMpsMagnitudes()
    val infinite = magnitudes.infiniteBound.toBigFraction()
    val coefficients = MpsRowCoefficientPolicy(magnitudes)
    val declarations = ArrayList<LinearSourceVariable>(variables.size)
    val extensionRows = ArrayList<LinearSourceExtension>()
    val semiColumns = extensions?.semiColumns.orEmpty()
    val binaryColumns = binaryNames.takeIf { it.isNotEmpty() }?.let { HashSet<Int>(it.size) }
    for ((index, variable) in variables.withIndex()) {
        cancellation.charge(1L)
        if (cancellation()) return null
        val (lower, upper) = bounds[index]
        val lowerValue = lower.finiteMps(infinite)?.let(SemanticRational::fromFraction)
        val upperValue = if (upper === lower) lowerValue
        else upper.finiteMps(infinite)?.let(SemanticRational::fromFraction)
        val declaration = LinearSourceVariable(variable.name, variable.integer, lowerValue, upperValue)
        declarations += when (variable.name) {
            in binaryNames -> {
                if (variable.name in semiColumns) {
                    throw MpsLoweringException("a logical operand cannot be semi-continuous")
                }
                checkNotNull(binaryColumns).add(index)
                declaration.copy(integer = true,
                    lower = maxOf(lowerValue ?: SemanticRational.ZERO, SemanticRational.ZERO),
                    upper = minOf(upperValue ?: SemanticRational.ONE, SemanticRational.ONE))
            }

            in semiColumns -> captureSemiRange(index, declaration, extensionRows)
            else -> declaration
        }
    }
    val rows = ArrayList<LinearSourceRow>(constraints.size)
    for ((index, row) in constraints.withIndex()) {
        cancellation.charge(1L)
        if (cancellation()) return null
        val decimals = numbers?.constraintCoefficients?.get(index)
        val terms = ArrayList<LinearSourceTerm>(row.indices.size)
        for (entry in row.indices.indices) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val fraction = if (decimals == null) row.coeffs[entry].binaryMpsFraction() else decimals[entry].fraction
            val coefficient = coefficients.retained(fraction, variables[row.indices[entry]].name, row.name) ?: continue
            terms += LinearSourceTerm(row.indices[entry], coefficient)
        }
        val (lower, upper) = numbers?.constraintBounds?.get(index)
            ?: (row.lower.toRowBoundSource() to row.upper.toRowBoundSource())
        val lowerValue = lower.finiteMps(infinite)?.let(SemanticRational::fromFraction)
        val upperValue = if (upper === lower) lowerValue
        else upper.finiteMps(infinite)?.let(SemanticRational::fromFraction)
        rows += LinearSourceRow(terms, lowerValue, upperValue,
            row.indicator?.let { LinearSourceIndicator(it.column, it.whenOne) })
    }
    val original = objective
    val objective = if (original.name.isEmpty() && original.indices.isEmpty() &&
        extensions?.expressions?.objective == null
    ) null else {
        val terms = ArrayList<LinearSourceTerm>(original.indices.size)
        for (entry in original.indices.indices) {
            cancellation.charge(1L)
            if (cancellation()) return null
            val fraction = numbers?.objectiveCoefficients?.get(entry)?.fraction
                ?: original.coeffs[entry].binaryMpsFraction()
            terms += LinearSourceTerm(original.indices[entry], SemanticRational.fromFraction(fraction))
        }
        val constant = numbers?.objectiveConstant?.fraction ?: original.constant.binaryMpsFraction()
        LinearSourceObjective(terms, SemanticRational.fromFraction(constant), sense)
    }
    if (cancellation()) return null
    if (!captureExtensions(extensionRows, cancellation)) return null
    return LinearSourceProblem(declarations, rows, objective, policy, binaryColumns.orEmpty(), extensionRows)
        .takeUnless { cancellation() }
}

private fun Double.binaryMpsFraction(): BigFraction = requireNotNull(BigFraction.ofDouble(this)) {
    "MPS source number must be finite"
}

private fun captureSemiRange(
    index: Int,
    column: LinearSourceVariable,
    extensions: MutableList<LinearSourceExtension>,
): LinearSourceVariable {
    val lower = column.lower
    val upper = column.upper
    if (lower == null || lower < SemanticRational.ZERO || (upper != null && upper < SemanticRational.ZERO)) {
        throw MpsLoweringException("invalid active bounds for semi-continuous column '${column.name}'")
    }
    if (lower == SemanticRational.ZERO) return column
    extensions += LinearSourceExtension.SemiRange(index, lower, upper)
    return column.copy(lower = SemanticRational.ZERO)
}

private fun MpsModel.captureExtensions(
    target: MutableList<LinearSourceExtension>,
    cancellation: ExecutionControl,
): Boolean {
    val written = extensions ?: return true
    val indices = HashMap<String, Int>(variables.size)
    for ((index, variable) in variables.withIndex()) {
        cancellation.charge(1L)
        if (cancellation()) return false
        indices[variable.name] = index
    }
    if (written.semiColumns.any { it !in indices }) throw MpsLoweringException("missing semi-continuous column")
    for (set in written.orderedSets) {
        val record = "ordered set '${set.name}'"
        target += set.capture { name ->
            cancellation.charge(1L)
            if (cancellation()) return false
            indices.extensionColumn(name, record)
        }
    }
    for (constraint in written.general) {
        cancellation.charge(1L)
        if (cancellation()) return false
        target += constraint.capture { name ->
            indices.extensionColumn(name, "general constraint")
        }
    }
    return true
}

internal class MpsRowCoefficientPolicy(magnitudes: SourceMagnitudes) {
    private val small = magnitudes.smallCoefficient.toBigFraction()
    private val large = magnitudes.largeCoefficient?.toBigFraction()
    private val dropsSmall = small.signum() > 0
    private val smallBelowOne = small < BigFraction.ONE
    private val negativeSmall = small.negated()
    private val negativeLarge = large?.negated()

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
            smallBelowOne && fraction.den === BIG_ONE -> sign == 0
            sign < 0 -> fraction >= negativeSmall
            else -> fraction <= small
        }
        return if (drop) null else SemanticRational.fromFraction(fraction)
    }
}

private fun Map<String, Int>.extensionColumn(name: String, record: String): Int =
    this[name] ?: throw MpsLoweringException("$record refers to missing column '$name'")
