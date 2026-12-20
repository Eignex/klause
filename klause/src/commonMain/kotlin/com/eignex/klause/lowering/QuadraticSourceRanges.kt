package com.eignex.klause.lowering

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.toNonlinearOperator
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceLogisticFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.finiteFloatInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.klause.util.outwardProduct
import com.eignex.klause.util.outwardSum
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown

internal class QuadraticSourceRanges(private val columns: List<LinearSourceVariable>) {
    val projected = HashMap<Int, FloatInterval>()
    private val constants = HashMap<Int, BigFraction>()

    fun seedColumn(target: Int, source: Int = target) {
        range(source)?.let { projected[target] = it }
    }

    fun seedLogistic(function: SourceLogisticFunction, stop: ExecutionControl) {
        val input = columns[function.input]
        val lo = input.lower?.outwardInterval()?.lo ?: Double.NEGATIVE_INFINITY
        val hi = input.upper?.outwardInterval()?.hi ?: Double.POSITIVE_INFINITY
        forwardTable(NonlinearOperator.Logistic, listOf(RealBox(lo, hi)), stop)?.let {
            projected[function.expected] = it
        }
    }

    fun seed(definition: QuadraticSourceDefinition, stop: ExecutionControl) {
        val interval = when (definition) {
            is QuadraticSourceDefinition.Product -> {
                val first = range(definition.left) ?: return
                val second = range(definition.right) ?: return
                first.outwardProduct(second)
            }

            is QuadraticSourceDefinition.PrincipalRoot -> range(definition.radicand)?.let {
                forwardTable(NonlinearOperator.Sqrt, listOf(it.toRealBox()), stop)
            }
            is QuadraticSourceDefinition.Reciprocal -> {
                val id = definition.argument
                val argument = range(id) ?: return
                if (!columns[id].integer && argument.isSingleton && argument.lo == 0.0) {
                    // The unit product can refute a fixed zero without bounding its reciprocal.
                    projected[id] = argument
                }
                if (0.0 in argument) null
                else forwardTable(NonlinearOperator.Reciprocal, listOf(argument.toRealBox()), stop)
            }

            is QuadraticSourceDefinition.Exponential -> range(definition.argument)?.let {
                forwardTable(NonlinearOperator.Exp, listOf(it.toRealBox()), stop)
            }
            is QuadraticSourceDefinition.Logarithm ->
                range(definition.argument)?.logarithm(constants[definition.argument], stop)
            is QuadraticSourceDefinition.Circular -> {
                val box = range(definition.argument)?.toRealBox() ?: RealBox.ENTIRE
                forwardTable(definition.function.toNonlinearOperator(), listOf(box), stop)
            }
            is QuadraticSourceDefinition.Elementary -> {
                val box = range(definition.argument)?.toRealBox() ?: RealBox.ENTIRE
                forwardTable(definition.function.toNonlinearOperator(), listOf(box), stop)
            }
            is QuadraticSourceDefinition.Atan2 -> {
                val ordinate = range(definition.ordinate)?.toRealBox() ?: RealBox.ENTIRE
                val abscissa = range(definition.abscissa)?.toRealBox() ?: RealBox.ENTIRE
                fun zeroSign(column: Int?): Boolean? = if (column == null) false else range(column)?.let {
                    if (it.lo > 0.5) true else if (it.hi < 0.5) false else null
                }
                val op = NonlinearOperator.Atan2(
                    negativeZeroOrdinate = zeroSign(definition.negativeZeroOrdinate),
                    negativeZeroAbscissa = zeroSign(definition.negativeZeroAbscissa),
                )
                forwardTable(op, listOf(ordinate, abscissa), stop)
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

private fun forwardTable(op: NonlinearOperator, args: List<RealBox>, stop: ExecutionControl): FloatInterval? {
    val img = NonlinearFunctionTable.forwardNumerical(op, args) { stop.charge(1L) }
    return if (!img.isEmpty && img.isBounded) FloatInterval(img.lower, img.upper) else null
}

private fun FloatInterval.toRealBox(): RealBox = RealBox(lo, hi)

private fun LinearSourceVariable.finiteInterval(): FloatInterval? {
    val lowerBound = lower?.fraction() ?: return null
    val upperBound = upper?.fraction() ?: return null
    val lo = (if (integer) lowerBound.integerCeiling() else lowerBound).outwardInterval()?.lo ?: return null
    val hi = (if (integer) upperBound.integerFloor() else upperBound).outwardInterval()?.hi ?: return null
    return finiteFloatInterval(lo, hi)
}

private fun FloatInterval.logarithm(literal: BigFraction?, stop: ExecutionControl): FloatInterval? {
    val img = NonlinearFunctionTable.forwardNumerical(NonlinearOperator.Log, listOf(toRealBox())) { stop.charge(1L) }
    var lower = if (img.isEmpty) Double.NEGATIVE_INFINITY else img.lower
    var upper = if (img.isEmpty) Double.POSITIVE_INFINITY else img.upper
    val offset = literal?.takeIf { it.signum() > 0 }?.let { (it - BigFraction.ONE).outwardInterval() }
    if (offset != null) {
        // Project x − 1 directly, since the float box for a written decimal x can include 1.
        val divisor = if (offset.lo < 0.0) lo else hi
        if (divisor > 0.0) lower = maxOf(lower, (offset.lo / divisor).nextDown())
        upper = minOf(upper, offset.hi)
    }
    return finiteFloatInterval(lower, upper)
}

private fun SemanticRational.outwardInterval(): FloatInterval? = fraction().outwardInterval()

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
