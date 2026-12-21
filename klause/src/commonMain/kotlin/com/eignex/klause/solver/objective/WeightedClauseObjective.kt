package com.eignex.klause.solver.objective

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.klause.util.ExactIntegerSum
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Evaluate the source cost of an assignment in original Boolean coordinates. */
fun WeightedClauseSource.evaluateCost(sample: Sample): BigFraction =
    WeightedClauseObjective(this).evaluateExact(sample)

internal fun WeightedClauseSource.hasUniformWeights(cancellation: ExecutionControl): Boolean? {
    val first = softWeights.firstOrNull() ?: return true
    for (weight in softWeights) {
        cancellation.charge(1)
        if (cancellation()) return null
        if (weight != first) return false
    }
    return true
}

internal class WeightedClauseObjective(val source: WeightedClauseSource) : Objective {
    override fun evaluate(sample: Sample): Double = evaluateExact(sample).toDouble()

    override fun evaluate(assignment: Assignment): Double =
        requireNotNull(cost(ExecutionControl.Never, assignment::boolValue)).toDouble()

    fun evaluateExact(sample: Sample): BigFraction =
        requireNotNull(evaluateExact(sample, ExecutionControl.Never))

    fun evaluateExact(sample: Sample, cancellation: ExecutionControl): BigFraction? =
        cost(cancellation, sample::boolValue)

    private inline fun cost(cancellation: ExecutionControl, value: (Int) -> Boolean): BigFraction? {
        if (cancellation()) return null
        val sum = ExactIntegerSum()
        sum.addDelta(source.fixedCost, 0, 1)
        for (index in source.softWeights.indices) {
            val violated = violated(index, cancellation, value) ?: return null
            if (violated) sum.addDelta(source.softWeights[index], 0, 1)
        }
        return if (cancellation()) null else sum.toFraction()
    }

    internal inline fun violated(index: Int, cancellation: ExecutionControl, value: (Int) -> Boolean): Boolean? {
        for (literal in source.softLiterals[index]) {
            cancellation.charge(1)
            if (cancellation()) return null
            if (Lit.evaluate(literal, value(Lit.variable(literal)))) return false
        }
        return true
    }
}
