package com.eignex.klause.lowering

import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.QuadraticSourceDefinition
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.util.FloatInterval
import com.eignex.klause.util.finiteFloatInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.klause.util.outwardProduct
import com.eignex.util.numbers.BigFraction
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.sqrt

internal class QuadraticSourceRanges(private val columns: List<LinearSourceVariable>) {
    val projected = HashMap<Int, FloatInterval>()

    fun alias(target: Int, source: Int) {
        range(source)?.let { projected[target] = it }
    }

    fun seed(definition: QuadraticSourceDefinition) {
        val interval = when (definition) {
            is QuadraticSourceDefinition.Product -> {
                val first = range(definition.left) ?: return
                val second = range(definition.right) ?: return
                first.outwardProduct(second)
            }

            is QuadraticSourceDefinition.PrincipalRoot -> range(definition.radicand)?.principalRoot()
            is QuadraticSourceDefinition.Reciprocal -> range(definition.argument)?.reciprocal()
            is QuadraticSourceDefinition.Affine -> null
        } ?: return
        projected[definition.result] = interval
    }

    private fun range(id: Int): FloatInterval? = projected[id] ?: columns[id].finiteInterval()
}

private fun LinearSourceVariable.finiteInterval(): FloatInterval? {
    val lo = lower?.outwardInterval()?.lo ?: return null
    val hi = upper?.outwardInterval()?.hi ?: return null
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

private fun SemanticRational.outwardInterval(): FloatInterval? =
    BigFraction.of(numerator, denominator).outwardInterval()
