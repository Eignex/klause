package com.eignex.klause.solver.objective

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NumberedBooleanProblem
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.ExactIntSum

/** Evaluate the source cost of an assignment in original Boolean coordinates. */
fun WeightedClauseSource.evaluateCost(sample: Sample): BigFraction {
    val layout = (problem as? NumberedBooleanProblem)?.layout
    val objective = WeightedClauseObjective(this)
    return if (layout != null && sample.numBoolVars == layout.declared) {
        objective.sourceCost { sample.boolValue(layout.sourceId(it)) }
    } else objective.evaluateExact(sample)
}

internal fun WeightedClauseSource.hasUniformWeights(cancellation: ExecutionControl): Boolean? {
    val first = softWeights.firstOrNull() ?: return true
    for (weight in softWeights) {
        if (cancellation.stoppedAfter()) return null
        if (weight != first) return false
    }
    return true
}

internal class WeightedClauseObjective(val source: WeightedClauseSource) : Objective {
    internal fun sourceCost(value: (Int) -> Boolean): BigFraction =
        requireNotNull(cost(ExecutionControl.Never, value))

    override fun evaluate(sample: Sample): Double = evaluateExact(sample).toDouble()

    override fun evaluate(assignment: Assignment): Double =
        requireNotNull(cost(ExecutionControl.Never, assignment::boolValue)).toDouble()

    fun evaluateExact(sample: Sample): BigFraction =
        requireNotNull(evaluateExact(sample, ExecutionControl.Never))

    fun evaluateExact(sample: Sample, cancellation: ExecutionControl): BigFraction? =
        cost(cancellation, sample::boolValue)

    private inline fun cost(cancellation: ExecutionControl, value: (Int) -> Boolean): BigFraction? {
        if (cancellation()) return null
        val sum = ExactIntSum()
        sum.addDelta(source.fixedCost, 0, 1)
        for (index in source.softWeights.indices) {
            val violated = violated(index, cancellation, value) ?: return null
            if (violated) sum.addDelta(source.softWeights[index], 0, 1)
        }
        return if (cancellation()) null else sum.toFraction()
    }

    internal inline fun violated(index: Int, cancellation: ExecutionControl, value: (Int) -> Boolean): Boolean? {
        for (literal in source.softLiterals[index]) {
            if (cancellation.stoppedAfter()) return null
            if (Lit.evaluate(literal, value(Lit.variable(literal)))) return false
        }
        return true
    }
}
