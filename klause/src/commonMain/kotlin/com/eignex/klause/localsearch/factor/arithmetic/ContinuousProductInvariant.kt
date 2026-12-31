package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import kotlin.math.abs
import kotlin.math.sqrt

internal class ContinuousProductInvariant(
    private val factor: Product,
) : RealScoreInvariant() {
    private val a = factor.a
    private val b = factor.b
    private val result = factor.result

    override fun score(state: LocalSearchState, changed: Int, value: Double): Int = score(state, changed, value, -1)

    private fun score(state: LocalSearchState, changed: Int, value: Double, flipped: Int): Int {
        fun read(id: Int): Double = if (id == changed) value else state.assignment.realValue(id)
        val left = read(a)
        val right = read(b)
        val output = read(result)
        val product = if (factor.quotientTolerance && left != 0.0 && abs(left) < 1.0) {
            numericalEqualityDegree(output / left, right, state.violationSoftCap, state.realSolveTolerance)
        } else {
            numericalEqualityDegree(left * right, output, state.violationSoftCap, state.realSolveTolerance)
        }
        val choices = factor.finiteChoices ?: return product
        val operand = read(choices.operand)
        val selectedValue = choices.nearest(operand)
        val membership = numericalEqualityDegree(
            selectedValue, operand, state.violationSoftCap, state.realSolveTolerance,
        )
        var degree = product.toLong() + membership
        if (choices.hasGuards) for (index in 0 until choices.size) {
            val literal = choices.literalAt(index)
            val variable = Lit.variable(literal)
            val boolean = state.assignment.boolValue(variable) xor (variable == flipped)
            val selected = choices.valueAt(index) == selectedValue
            if (Lit.evaluate(literal, boolean) != selected) degree++
        }
        return degree.coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int =
        score(state, -1, 0.0, flipped = boolVar) - score(state)

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val left = state.assignment.realValue(a)
        val right = state.assignment.realValue(b)
        val output = state.assignment.realValue(result)
        val before = score(state)
        fun propose(variable: Int, value: Double) = sink.propose(state, variable, value, maximumScore = before - 1)
        factor.finiteChoices?.let { choices ->
            propose(choices.operand, choices.nearest(state.assignment.realValue(choices.operand)))
        }
        propose(result, left * right)
        if (a == b && output >= 0.0) {
            val root = sqrt(output)
            propose(a, root)
            propose(a, -root)
        } else {
            if (right != 0.0) propose(a, output / right)
            if (left != 0.0) propose(b, output / left)
        }
        if (a == result || b == result) {
            propose(result, 0.0)
            if (a == b) propose(result, 1.0)
        }
    }
}
