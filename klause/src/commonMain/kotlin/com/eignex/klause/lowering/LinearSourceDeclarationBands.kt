package com.eignex.klause.lowering

import com.eignex.klause.ir.LinearSourceExtension
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun LinearSourceVariable.numericalDeclarationBand(
    absolute: BigFraction,
    relative: BigFraction,
    binary: Boolean,
): LinearSourceVariable {
    fun slack(bound: BigFraction): BigFraction {
        val magnitude = if (bound.signum() < 0) bound.negated() else bound
        val scaled = relative * magnitude
        return if (absolute >= scaled) absolute else scaled
    }
    val lo = lower?.fraction()?.let { SemanticRational.fromFraction(it - slack(it)) }
    val hi = upper?.fraction()?.let { SemanticRational.fromFraction(it + slack(it)) }
    return if (binary) {
        copy(lower = maxOf(lo ?: SemanticRational.ZERO, SemanticRational.ZERO),
            upper = minOf(hi ?: SemanticRational.ONE, SemanticRational.ONE))
    } else copy(lower = lo, upper = hi)
}

internal class SingletonSourceDeclarations(private val source: LinearSourceProblem, stop: ExecutionControl) {
    private val tolerance = checkNotNull(source.semantics.effective.feasibilityTolerance)
    private val absolute = tolerance.absolute.fraction()
    private val relative = tolerance.relative.fraction()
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
        val inactive = hull.intersect(DeclarationRange(absolute.negated(), absolute)).coordinates(declaration.integer)
        val active = hull.intersect(activeBand).coordinates(declaration.integer)
        return when {
            inactive.isEmpty() -> active.singleton()
            active.isEmpty() -> inactive.singleton()
            else -> inactive.singleton()?.takeIf { it == active.singleton() }
        }
    }

    private fun band(declaration: LinearSourceVariable, binary: Boolean): DeclarationRange {
        val variable = if (tolerance.isExact) declaration
        else declaration.numericalDeclarationBand(absolute, relative, binary)
        return DeclarationRange(variable.lower?.fraction(), variable.upper?.fraction())
    }
}

private data class DeclarationRange(val lower: BigFraction?, val upper: BigFraction?) {
    fun coordinates(integer: Boolean): DeclarationRange = if (integer) {
        DeclarationRange(lower?.integerCeiling(), upper?.integerFloor())
    } else this

    fun intersect(other: DeclarationRange): DeclarationRange = DeclarationRange(
        if (lower == null || (other.lower != null && other.lower > lower)) other.lower else lower,
        if (upper == null || (other.upper != null && other.upper < upper)) other.upper else upper,
    )

    fun isEmpty(): Boolean = lower != null && upper != null && lower > upper

    fun singleton(): BigFraction? = lower?.takeIf { it == upper }
}

private fun SemanticRational.fraction() = BigFraction.of(numerator, denominator)
