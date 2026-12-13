package com.eignex.klause.lowering

import com.eignex.klause.arithmetic.transcendental.numericalLogarithmEndpoint
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.finiteFloatInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.klause.util.outwardProduct
import com.eignex.klause.util.outwardSum
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

internal class QuadraticSourceRanges(private val columns: List<LinearSourceVariable>) {
    val projected = HashMap<Int, FloatInterval>()

    fun seedColumn(target: Int, source: Int = target) {
        range(source)?.let { projected[target] = it }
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

            is QuadraticSourceDefinition.Exponential -> return
            is QuadraticSourceDefinition.Logarithm -> range(definition.argument)?.logarithm(stop)
            is QuadraticSourceDefinition.Affine -> affine(definition, stop)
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

private fun FloatInterval.logarithm(stop: ExecutionControl): FloatInterval? {
    val lower = numericalLogarithmEndpoint(lo, upper = false) { stop.charge(1L) } ?: return null
    val upper = numericalLogarithmEndpoint(hi, upper = true) { stop.charge(1L) } ?: return null
    return finiteFloatInterval(lower, upper)
}

private fun SemanticRational.outwardInterval(): FloatInterval? = fraction().outwardInterval()

private fun SemanticRational.fraction(): BigFraction = BigFraction.of(numerator, denominator)
