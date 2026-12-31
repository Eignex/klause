package com.eignex.klause.localsearch

import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.ArrayMinMax
import com.eignex.klause.factor.arithmetic.Power
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.arithmetic.RealFunction
import com.eignex.klause.factor.table.Element
import com.eignex.klause.ir.Factor
import com.eignex.klause.localsearch.factor.arithmetic.derivativeRealFunction
import com.eignex.klause.localsearch.factor.arithmetic.evaluateRealFunction
import com.eignex.util.arrays.emptyIntArray
import kotlin.math.abs
import kotlin.math.pow

// Reads real column values without boxing them.
internal fun interface RealReader {
    fun at(real: Int): Double
}

// A factor that states a real column as a function of other real columns once the discrete columns are set.
internal abstract class ComputedReal(val result: Int, val operands: IntArray) {
    abstract fun value(state: LocalSearchState, reals: RealReader): Double

    // Derivative of the value in operand position k at [reals]. An operand listed twice sums its positions.
    abstract fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double

    fun slope(state: LocalSearchState, k: Int): Double = slope(state, k) { state.assignment.realValue(it) }

    // Visits every operand's derivative at [reals] in index order; operators with shared state (e.g. an
    // array extremum) compute that shared state once per batch so collecting all derivatives stays O(n).
    open fun forEachSlope(state: LocalSearchState, reals: RealReader, action: (k: Int, slope: Double) -> Unit) {
        for (k in operands.indices) action(k, slope(state, k, reals))
    }

    fun forEachSlope(state: LocalSearchState, action: (k: Int, slope: Double) -> Unit) =
        forEachSlope(state, RealReader { state.assignment.realValue(it) }, action)

    companion object {
        // The function factor states, or null when it states none over reals.
        fun of(factor: Factor): ComputedReal? = when (factor) {
            is Product -> when (factor.kind) {
                Product.Kind.INTEGER -> null
                Product.Kind.MIXED -> ScaledReal(factor.intOperand, factor.realOperand, factor.result)
                Product.Kind.REAL -> if (factor.quotientTolerance && factor.a != factor.b) {
                    DividedReal(factor.result, factor.a, factor.b)
                } else {
                    MultipliedReal(factor.a, factor.b, factor.result)
                }
            }
            is Power -> {
                val base = factor.base as? Power.Coordinate.Real
                val result = factor.result as? Power.Coordinate.Real
                if (base == null || result == null) null
                else RaisedReal(base.id.index, factor.exponent, result.id.index)
            }
            is Abs -> if (factor.isReal) AbsoluteReal(factor.operand, factor.result) else null
            is ArrayMinMax -> if (factor.isReal) ExtremeReal(factor) else null
            is Element -> if (factor.isReal) SelectedReal(factor) else null
            is RealFunction -> ElementaryReal(factor)
            else -> null
        }
    }
}

private class ElementaryReal(private val factor: RealFunction) :
    ComputedReal(factor.result, factor.arguments) {
    override fun value(state: LocalSearchState, reals: RealReader): Double {
        val a0 = reals.at(operands[0])
        val a1 = if (operands.size > 1) reals.at(operands[1]) else 0.0
        return evaluateRealFunction(factor.kind, a0, a1)
    }

    override fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double {
        val a0 = reals.at(operands[0])
        val a1 = if (operands.size > 1) reals.at(operands[1]) else 0.0
        return derivativeRealFunction(factor.kind, k, a0, a1)
    }
}

private class ScaledReal(private val scale: Int, operand: Int, result: Int) :
    ComputedReal(result, intArrayOf(operand)) {
    override fun value(state: LocalSearchState, reals: RealReader): Double =
        state.assignment.intValue(scale).toDouble() * reals.at(operands[0])

    override fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double =
        state.assignment.intValue(scale).toDouble()
}

private class MultipliedReal(a: Int, b: Int, result: Int) : ComputedReal(result, intArrayOf(a, b)) {
    override fun value(state: LocalSearchState, reals: RealReader): Double =
        reals.at(operands[0]) * reals.at(operands[1])

    override fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double = reals.at(operands[1 - k])
}

private class DividedReal(numerator: Int, divisor: Int, quotient: Int) :
    ComputedReal(quotient, intArrayOf(numerator, divisor)) {
    override fun value(state: LocalSearchState, reals: RealReader): Double {
        val d = reals.at(operands[1])
        return if (d == 0.0) Double.NaN else reals.at(operands[0]) / d
    }

    override fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double {
        val d = reals.at(operands[1])
        if (d == 0.0) return Double.NaN
        return if (k == 0) 1.0 / d else -(reals.at(operands[0]) / d) / d
    }
}

private class RaisedReal(base: Int, private val exponent: Int, result: Int) : ComputedReal(result, intArrayOf(base)) {
    override fun value(state: LocalSearchState, reals: RealReader): Double = reals.at(operands[0]).pow(exponent)
    override fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double =
        if (exponent == 0) 0.0 else exponent * reals.at(operands[0]).pow(exponent - 1)
}

private class AbsoluteReal(operand: Int, result: Int) : ComputedReal(result, intArrayOf(operand)) {
    override fun value(state: LocalSearchState, reals: RealReader): Double = abs(reals.at(operands[0]))
    override fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double =
        if (reals.at(operands[0]) < 0.0) -1.0 else 1.0
}

private class ExtremeReal(private val factor: ArrayMinMax) : ComputedReal(factor.result, factor.xs) {
    override fun value(state: LocalSearchState, reals: RealReader): Double {
        var selected = factor.realConstant ?: if (factor.max) Double.NEGATIVE_INFINITY else Double.POSITIVE_INFINITY
        for (operand in operands) {
            val value = reals.at(operand)
            selected = if (factor.max) maxOf(selected, value) else minOf(selected, value)
        }
        return selected
    }

    // Only the first operand at the extreme counts, so the result moves with one of several tied operands.
    override fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double {
        val extreme = value(state, reals)
        if (reals.at(operands[k]) != extreme) return 0.0
        for (earlier in 0 until k) if (reals.at(operands[earlier]) == extreme) return 0.0
        return 1.0
    }

    override fun forEachSlope(state: LocalSearchState, reals: RealReader, action: (k: Int, slope: Double) -> Unit) {
        val winner = winningOperand(reals)
        for (k in operands.indices) action(k, if (k == winner) 1.0 else 0.0)
    }

    private fun winningOperand(reals: RealReader): Int {
        var best = factor.realConstant ?: if (factor.max) Double.NEGATIVE_INFINITY else Double.POSITIVE_INFINITY
        var winner = -1
        for (k in operands.indices) {
            val v = reals.at(operands[k])
            if (v.isNaN()) return -1
            val beats = if (factor.max) v > best else v < best
            if (beats) {
                best = v
                winner = k
            } else if (winner < 0 && v == best) {
                winner = k
            }
        }
        return winner
    }
}

private class SelectedReal(private val factor: Element) :
    ComputedReal(factor.result, if (factor.arrIsVars) factor.realEntries else emptyIntArray()) {
    private fun position(state: LocalSearchState): Int =
        factor.position(state.assignment.intValue(factor.idx)) ?: -1

    override fun value(state: LocalSearchState, reals: RealReader): Double {
        val position = position(state)
        return when {
            position < 0 -> Double.NaN
            factor.arrIsVars -> reals.at(operands[position])
            else -> factor.realConstants[position]
        }
    }

    override fun slope(state: LocalSearchState, k: Int, reals: RealReader): Double =
        if (position(state) == k) 1.0 else 0.0
}
