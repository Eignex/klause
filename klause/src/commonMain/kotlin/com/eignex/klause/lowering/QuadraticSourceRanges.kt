package com.eignex.klause.lowering

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.toNonlinearOperator
import com.eignex.klause.arithmetic.transcendental.atan2Image
import com.eignex.klause.arithmetic.transcendental.circularImage
import com.eignex.klause.arithmetic.transcendental.numericalExponential
import com.eignex.klause.arithmetic.transcendental.numericalLogarithmEndpoint
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceElementaryFunction
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.finiteFloatInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.klause.util.outwardProduct
import com.eignex.klause.util.outwardSum
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

internal class QuadraticSourceRanges(private val columns: List<LinearSourceVariable>) {
    val projected = HashMap<Int, FloatInterval>()
    private val constants = HashMap<Int, BigFraction>()

    fun seedColumn(target: Int, source: Int = target) {
        range(source)?.let { projected[target] = it }
    }

    fun seedLogistic(function: SourceLogisticFunction, stop: ExecutionControl) {
        val input = columns[function.input]
        val lower = input.lower?.outwardInterval()?.lo
        val upper = input.upper?.outwardInterval()?.hi
        // The monotone image also bounds a box that crosses the two decay branches.
        val lo = lower?.let { logisticBounds(it, stop).lo } ?: 0.0
        val hi = upper?.let { logisticBounds(it, stop).hi } ?: 1.0
        finiteFloatInterval(lo, hi)?.let { projected[function.expected] = it }
    }

    fun seed(definition: QuadraticSourceDefinition, stop: ExecutionControl) {
        val interval = when (definition) {
            is QuadraticSourceDefinition.Product -> {
                val first = range(definition.left) ?: return
                val second = range(definition.right) ?: return
                first.outwardProduct(second)
            }

            is QuadraticSourceDefinition.PrincipalRoot -> range(definition.radicand)?.principalRoot()
            is QuadraticSourceDefinition.Reciprocal -> {
                val id = definition.argument
                val argument = range(id) ?: return
                if (!columns[id].integer && argument.isSingleton && argument.lo == 0.0) {
                    // The unit product can refute a fixed zero without bounding its reciprocal.
                    projected[id] = argument
                }
                argument.reciprocal()
            }

            is QuadraticSourceDefinition.Exponential -> range(definition.argument)?.exponential(stop)
            is QuadraticSourceDefinition.Logarithm ->
                range(definition.argument)?.logarithm(constants[definition.argument], stop)
            is QuadraticSourceDefinition.Circular -> {
                val argument = range(definition.argument)
                circularImage(definition.function, argument?.lo ?: Double.NEGATIVE_INFINITY,
                    argument?.hi ?: Double.POSITIVE_INFINITY) { stop.charge(1L) }
            }
            is QuadraticSourceDefinition.Elementary -> {
                val argument = range(definition.argument)
                val box = if (argument != null) RealBox(argument.lo, argument.hi) else RealBox.ENTIRE
                val op = definition.function.toNonlinearOperator()
                val img = NonlinearFunctionTable.forwardNumerical(op, listOf(box)) { stop.charge(1L) }
                if (!img.isEmpty && img.isBounded) FloatInterval(img.lower, img.upper) else null
            }
            is QuadraticSourceDefinition.Atan2 -> {
                val ordinate = range(definition.ordinate)
                val abscissa = range(definition.abscissa)
                fun zeroSign(column: Int?): Boolean? = if (column == null) false else range(column)?.let {
                    if (it.lo > 0.5) true else if (it.hi < 0.5) false else null
                }
                atan2Image(ordinate?.lo ?: Double.NEGATIVE_INFINITY, ordinate?.hi ?: Double.POSITIVE_INFINITY,
                    abscissa?.lo ?: Double.NEGATIVE_INFINITY, abscissa?.hi ?: Double.POSITIVE_INFINITY,
                    zeroSign(definition.negativeZeroOrdinate), zeroSign(definition.negativeZeroAbscissa)) {
                    stop.charge(1L)
                }
            }
            is QuadraticSourceDefinition.Affine -> {
                if (definition.terms.isEmpty()) constants[definition.result] = definition.constant.fraction()
                affine(definition, stop)
            }
            is QuadraticSourceDefinition.Extremum -> extremum(definition, stop)
            is QuadraticSourceDefinition.Selection -> {
                val a = range(definition.whenTrue) ?: return
                val b = range(definition.whenFalse) ?: return
                finiteFloatInterval(minOf(a.lo, b.lo), maxOf(a.hi, b.hi))
            }
        } ?: return
        projected[definition.result] = interval
    }

    private fun affine(definition: QuadraticSourceDefinition.Affine, stop: ExecutionControl): FloatInterval? {
        var result = definition.constant.outwardInterval() ?: return null
        for (term in definition.terms) {
            stop.charge(1L)
            if (stop()) return null
            val coordinate = range(term.column) ?: return null
            val coefficient = term.coefficient.outwardInterval() ?: return null
            val product = coordinate.outwardProduct(coefficient) ?: return null
            result = result.outwardSum(product) ?: return null
        }
        return result
    }

    private fun extremum(definition: QuadraticSourceDefinition.Extremum, stop: ExecutionControl): FloatInterval? {
        val first = range(definition.operands.first()) ?: return null
        var lo = first.lo
        var hi = first.hi
        for (index in 1 until definition.operands.size) {
            stop.charge(1L)
            if (stop()) return null
            val interval = range(definition.operands[index]) ?: return null
            lo = if (definition.maximum) maxOf(lo, interval.lo) else minOf(lo, interval.lo)
            hi = if (definition.maximum) maxOf(hi, interval.hi) else minOf(hi, interval.hi)
        }
        return finiteFloatInterval(lo, hi)
    }

    private fun range(id: Int): FloatInterval? = projected[id] ?: columns[id].finiteInterval()
}

private fun logisticBounds(value: Double, stop: ExecutionControl): FloatInterval {
    if (value == 0.0) return FloatInterval(0.5, 0.5)
    val decay = numericalExponential(-abs(value)) { stop.charge(1L) }
    val lowerDenominator = (1.0 + decay.lower).nextDown()
    val upperDenominator = (1.0 + decay.upper).nextUp()
    val lower = if (value > 0.0) 1.0 / upperDenominator else decay.lower / upperDenominator
    val upper = if (value > 0.0) 1.0 / lowerDenominator else decay.upper / lowerDenominator
    return FloatInterval(lower.nextDown().coerceAtLeast(0.0), upper.nextUp().coerceAtMost(1.0))
}

private fun LinearSourceVariable.finiteInterval(): FloatInterval? {
    val lowerBound = lower?.fraction() ?: return null
    val upperBound = upper?.fraction() ?: return null
    val lo = (if (integer) lowerBound.integerCeiling() else lowerBound).outwardInterval()?.lo ?: return null
    val hi = (if (integer) upperBound.integerFloor() else upperBound).outwardInterval()?.hi ?: return null
    return finiteFloatInterval(lo, hi)
}

private fun FloatInterval.principalRoot(): FloatInterval? {
    if (hi < 0.0) return null
    return finiteFloatInterval(sqrt(maxOf(0.0, lo)).nextDown().coerceAtLeast(0.0), sqrt(hi).nextUp())
}

private fun FloatInterval.reciprocal(): FloatInterval? {
    if (0.0 in this) return null
    return finiteFloatInterval((1.0 / hi).nextDown(), (1.0 / lo).nextUp())
}

private fun FloatInterval.logarithm(literal: BigFraction?, stop: ExecutionControl): FloatInterval? {
    var lower = numericalLogarithmEndpoint(lo, upper = false) { stop.charge(1L) } ?: Double.NEGATIVE_INFINITY
    var upper = numericalLogarithmEndpoint(hi, upper = true) { stop.charge(1L) } ?: Double.POSITIVE_INFINITY
    val offset = literal?.takeIf { it.signum() > 0 }?.let { (it - BigFraction.ONE).outwardInterval() }
    if (offset != null) {
        // Project x − 1 directly, since the float box for a written decimal x can include 1.
        val divisor = if (offset.lo < 0.0) lo else hi
        if (divisor > 0.0) lower = maxOf(lower, (offset.lo / divisor).nextDown())
        upper = minOf(upper, offset.hi)
    }
    return finiteFloatInterval(lower, upper)
}

private fun FloatInterval.exponential(stop: ExecutionControl): FloatInterval? {
    val lower = numericalExponential(lo) { stop.charge(1L) }
    val upper = if (isSingleton) lower else numericalExponential(hi) { stop.charge(1L) }
    return finiteFloatInterval(lower.lower, upper.upper)
}

private fun SemanticRational.outwardInterval(): FloatInterval? = fraction().outwardInterval()

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
