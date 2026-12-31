package com.eignex.klause.lowering

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.semantic
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun LinearSourceVariable.numericalDeclarationBand(
    tolerance: LinearExtensionTolerance,
    binary: Boolean,
): LinearSourceVariable {
    val lo = lower?.fraction()?.let { tolerance.shift(it, upper = false).semantic() }
    val hi = upper?.fraction()?.let { tolerance.shift(it, upper = true).semantic() }
    return if (binary) {
        copy(lower = maxOf(lo ?: SemanticRational.ZERO, SemanticRational.ZERO),
            upper = minOf(hi ?: SemanticRational.ONE, SemanticRational.ONE))
    } else copy(lower = lo, upper = hi)
}

@InternalKlauseApi
class SingletonSourceDeclarations(private val source: LinearSourceProblem, stop: ExecutionControl) {
    private val policy = checkNotNull(source.semantics.effective.feasibilityTolerance)
    private val tolerance = LinearExtensionTolerance(policy)
    private val semiRanges by lazy(LazyThreadSafetyMode.NONE) {
        buildMap {
            for (extension in source.extensions) {
                stop.polynomialSourceCheckpoint(1L)
                if (extension is LinearSourceExtension.SemiRange) put(extension.column, extension)
            }
        }
    }

    fun value(column: Int): BigFraction? {
        val declaration = source.variableValues[column]
        val hull = band(declaration, column in source.binaryColumns)
        val semi = semiRanges[column] ?: return hull.coordinates(declaration.integer).singleton()
        val activeBand = band(declaration.copy(lower = semi.lower, upper = semi.upper), binary = false)
        val zero = DeclarationRange(tolerance.absolute.negated(), tolerance.absolute)
        val inactive = hull.intersect(zero).coordinates(declaration.integer)
        val active = hull.intersect(activeBand).coordinates(declaration.integer)
        return when {
            inactive.isEmpty() -> active.singleton()
            active.isEmpty() -> inactive.singleton()
            else -> inactive.singleton()?.takeIf { it == active.singleton() }
        }
    }

    private fun band(declaration: LinearSourceVariable, binary: Boolean): DeclarationRange {
        val variable = if (policy.isExact) declaration
        else declaration.numericalDeclarationBand(tolerance, binary)
        return DeclarationRange(variable.lower?.fraction(), variable.upper?.fraction())
    }
}

private data class DeclarationRange(val lower: BigFraction?, val upper: BigFraction?) {
    fun coordinates(integer: Boolean): DeclarationRange = if (integer) {
        DeclarationRange(lower?.ceil(), upper?.floor())
    } else this

    fun intersect(other: DeclarationRange): DeclarationRange = DeclarationRange(
        if (lower == null || (other.lower != null && other.lower > lower)) other.lower else lower,
        if (upper == null || (other.upper != null && other.upper < upper)) other.upper else upper,
    )

    fun isEmpty(): Boolean = lower != null && upper != null && lower > upper

    fun singleton(): BigFraction? = lower?.takeIf { it == upper }
}
