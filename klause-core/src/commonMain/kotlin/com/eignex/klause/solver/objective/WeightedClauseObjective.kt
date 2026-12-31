package com.eignex.klause.solver.objective

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.ExactIntSum

/** Evaluate the source cost of an assignment in original Boolean coordinates. */
fun WeightedClauseSource.evaluateCost(sample: Sample): BigFraction {
    val layout = problem.sourceLayout
    val objective = WeightedClauseObjective(this)
    return if (layout != null && sample.numBoolVars == layout.declared) {
        objective.sourceCost { sample.boolValue(layout.sourceId(it)) }
    } else {
        if (layout != null) {
            require(sample.numBoolVars == problem.numBoolVars) {
                "sample has ${sample.numBoolVars} Boolean variables, expected ${layout.declared}"
            }
        } else {
            require(sample.numBoolVars >= problem.numBoolVars) {
                "sample has ${sample.numBoolVars} Boolean variables, expected at least ${problem.numBoolVars}"
            }
        }
        objective.evaluateExact(sample)
    }
}

@InternalKlauseApi
fun WeightedClauseSource.hasUniformWeights(cancellation: ExecutionControl): Boolean? {
    val first = softWeights.firstOrNull() ?: return true
    for (weight in softWeights) {
        if (cancellation.stoppedAfter()) return null
        if (weight != first) return false
    }
    return true
}

@InternalKlauseApi
class WeightedClauseObjective(val source: WeightedClauseSource) : Objective {
    fun sourceCost(value: (Int) -> Boolean): BigFraction =
        requireNotNull(cost(ExecutionControl.Never, value))

    override fun evaluate(sample: Sample): Double = evaluateExact(sample).toDouble()

    override fun evaluate(assignment: Assignment): Double =
        requireNotNull(cost(ExecutionControl.Never, assignment::boolValue)).toDouble()

    fun evaluateExact(sample: Sample): BigFraction =
        requireNotNull(evaluateExact(sample, ExecutionControl.Never))

    fun evaluateExact(sample: Sample, cancellation: ExecutionControl): BigFraction? {
        require(sample.numBoolVars >= source.problem.numBoolVars) {
            "sample has ${sample.numBoolVars} Boolean variables, expected at least ${source.problem.numBoolVars}"
        }
        return cost(cancellation, sample::boolValue)
    }

    private inline fun cost(cancellation: ExecutionControl, value: (Int) -> Boolean): BigFraction? {
        if (cancellation()) return null
        require(source.fixedCost >= 0L) {
            "weighted clause fixed cost must be non-negative: ${source.fixedCost}"
        }
        val numVars = source.problem.numBoolVars
        val sum = ExactIntSum()
        sum.addDelta(source.fixedCost, 0, 1)
        for (index in source.softWeights.indices) {
            val weight = source.softWeights[index]
            require(weight >= 0L) {
                "soft clause $index penalty must be non-negative: $weight"
            }
            val violated = evaluatedClauseViolated(index, numVars, cancellation, value) ?: return null
            if (violated) sum.addDelta(weight, 0, 1)
        }
        return if (cancellation()) null else sum.toFraction()
    }

    private inline fun evaluatedClauseViolated(
        index: Int,
        numVars: Int,
        cancellation: ExecutionControl,
        value: (Int) -> Boolean,
    ): Boolean? {
        var satisfied = false
        for (literal in source.softLiterals[index]) {
            if (cancellation.stoppedAfter()) return null
            val variable = Lit.variable(literal)
            require(variable in 0 until numVars) {
                "soft clause $index references Boolean variable $variable outside [0, $numVars)"
            }
            if (!satisfied && Lit.evaluate(literal, value(variable))) satisfied = true
        }
        return !satisfied
    }

    inline fun violated(index: Int, cancellation: ExecutionControl, value: (Int) -> Boolean): Boolean? {
        val numVars = source.problem.numBoolVars
        for (literal in source.softLiterals[index]) {
            if (cancellation.stoppedAfter()) return null
            val variable = Lit.variable(literal)
            require(variable in 0 until numVars) {
                "soft clause $index references Boolean variable $variable outside [0, $numVars)"
            }
            if (Lit.evaluate(literal, value(variable))) return false
        }
        return true
    }
}
