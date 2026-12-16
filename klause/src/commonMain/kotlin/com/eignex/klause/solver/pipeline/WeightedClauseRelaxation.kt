package com.eignex.klause.solver.pipeline

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.addExactOrNull

internal class WeightedClauseRelaxation private constructor(
    val problem: BakedProblem,
    val objective: LinearObjective,
    private val sourceObjective: WeightedClauseObjective,
    private val sourceWidth: Int,
    private val guardedClauses: IntArray,
) {
    // Each original point extends at its exact cost. A guarded point can pay for extra relaxations.
    // Re-evaluating the projected point is therefore necessary before publishing a source incumbent.
    fun sourceSample(sample: Sample, cancellation: ExecutionControl): Sample? {
        if (cancellation()) return null
        val values = BooleanArray(sourceWidth)
        var pending = 0L
        for (variable in values.indices) {
            values[variable] = sample.boolValue(variable)
            if (++pending == PROJECTION_BATCH) {
                cancellation.charge(pending)
                pending = 0L
                if (cancellation()) return null
            }
        }
        cancellation.charge(pending)
        return if (cancellation()) null
        else Sample.fromOwned(values, emptyLongArray()).withSourceSemantics(problem.semantics)
    }

    fun sourceResult(result: MinimizeResult, cancellation: ExecutionControl): MinimizeResult {
        if (result is MinimizeResult.Infeasible) return result.copy(core = null, evidence = null)
        if (result !is MinimizeResult.WithSample) return result
        val point = sourcePoint(result, cancellation)
            ?: return MinimizeResult.Unknown(TerminationReason.Cancelled, result.stats)
        return when (result) {
            is MinimizeResult.BestFound ->
                result.copy(sample = point.sample, objective = point.cost.toDouble(), evidence = null)
            is MinimizeResult.Optimal ->
                result.copy(sample = point.sample, objective = point.cost.toDouble(), evidence = null)
            is MinimizeResult.Unbounded -> MinimizeResult.Unknown(TerminationReason.Unsupported, result.stats)
        }
    }

    fun sourceMinimum(
        improvements: Sequence<MinimizeResult>,
        cancellation: ExecutionControl,
        onImprovement: (Sample) -> Unit = {},
    ): MinimizeResult {
        var best: SourcePoint? = null
        var stats = SolveStats.EMPTY
        var stop = TerminationReason.BudgetExhausted
        for (result in improvements) {
            stats = result.stats
            when (result) {
                is MinimizeResult.Infeasible -> return result.copy(core = null, evidence = null)
                is MinimizeResult.Unbounded -> return MinimizeResult.Unknown(TerminationReason.Unsupported, stats)
                is MinimizeResult.Unknown -> {
                    stop = result.reason
                    break
                }
                is MinimizeResult.WithSample -> {
                    stop = (result as? MinimizeResult.BestFound)?.reason ?: TerminationReason.Cancelled
                    val point = sourcePoint(result, cancellation)
                    if (point == null) {
                        stop = if (cancellation.deadline()?.hasPassedNow() == true) TerminationReason.Timeout
                        else TerminationReason.Cancelled
                        break
                    }
                    if (best == null || point.cost < best.cost) {
                        best = point
                        onImprovement(point.sample)
                    }
                    if (result is MinimizeResult.Optimal) {
                        return result.copy(sample = best.sample, objective = best.cost.toDouble(), evidence = null)
                    }
                }
            }
        }
        return best?.let { MinimizeResult.BestFound(it.sample, it.cost.toDouble(), stop, stats) }
            ?: MinimizeResult.Unknown(stop, stats)
    }

    private fun sourcePoint(result: MinimizeResult.WithSample, cancellation: ExecutionControl): SourcePoint? {
        val sample = sourceSample(result.sample, cancellation) ?: return null
        val cost = sourceObjective.evaluateExact(sample, cancellation) ?: return null
        return SourcePoint(sample, cost)
    }

    private class SourcePoint(val sample: Sample, val cost: BigFraction)

    fun extend(sample: Sample, cancellation: ExecutionControl): Sample? {
        require(sample.numBoolVars == sourceWidth)
        if (guardedClauses.isEmpty()) return sample
        if (cancellation()) return null
        val values = BooleanArray(problem.numBoolVars)
        for (variable in 0 until sourceWidth) {
            cancellation.charge(1)
            if (cancellation()) return null
            values[variable] = sample.boolValue(variable)
        }
        for (index in guardedClauses.indices) {
            values[sourceWidth + index] =
                sourceObjective.violated(guardedClauses[index], cancellation, sample::boolValue) ?: return null
        }
        return Sample.fromOwned(values, emptyLongArray()).withSourceSemantics(problem.semantics)
    }

    companion object {
        private const val PROJECTION_BATCH = 1_024L

        fun prepare(
            hard: BakedProblem,
            sourceObjective: WeightedClauseObjective,
            cancellation: ExecutionControl,
        ): WeightedClauseRelaxation? {
            if (cancellation()) return null
            val source = sourceObjective.source
            val guarded = IntArrayList()
            val unitWeights = LongArray(hard.numBoolVars)
            val firstWeight = source.softWeights.firstOrNull()
            val uniform = source.softWeights.all {
                cancellation.charge(1)
                if (cancellation()) return null
                it == firstWeight
            }
            var constant = source.fixedCost
            var guardedUnits = 0
            for (index in source.softWeights.indices) {
                cancellation.charge(1)
                if (cancellation()) return null
                val literals = source.softLiterals[index]
                if (uniform && literals.size == 1) {
                    val literal = literals[0]
                    val variable = Lit.variable(literal)
                    val weight = source.softWeights[index]
                    val positive = Lit.isPositive(literal)
                    val nextConstant = if (positive) addExactOrNull(constant, weight) else constant
                    val coefficient = addExactOrNull(unitWeights[variable], if (positive) -weight else weight)
                    if (nextConstant != null && coefficient != null) {
                        constant = nextConstant
                        unitWeights[variable] = coefficient
                        continue
                    }
                }
                guarded.add(index)
                if (literals.size == 1) guardedUnits++
            }
            return finish(hard, sourceObjective, constant, unitWeights, guarded.toIntArray(), guardedUnits, cancellation)
        }

        private fun finish(
            hard: BakedProblem,
            sourceObjective: WeightedClauseObjective,
            constant: Long,
            unitWeights: LongArray,
            guarded: IntArray,
            guardedUnits: Int,
            cancellation: ExecutionControl,
        ): WeightedClauseRelaxation? {
            if (guarded.isEmpty()) {
                val costs = LinearObjectiveSpec.takeBoolWeights(unitWeights, constant).toLinearObjective()
                return WeightedClauseRelaxation(hard, costs, sourceObjective, hard.numBoolVars, guarded)
            }
            val width = hard.numBoolVars + guarded.size
            val weights = unitWeights.copyOf(width)
            val source = sourceObjective.source
            var nextGuard = 0
            var reverseUnit = false
            val factors = Array<Factor>(hard.numFactors + guarded.size + guardedUnits) { position ->
                cancellation.charge(1)
                if (cancellation()) return null
                if (position < hard.numFactors) {
                    hard.factors[position]
                } else {
                    val clause = guarded[nextGuard]
                    val variable = hard.numBoolVars + nextGuard
                    val literals = source.softLiterals[clause]
                    val relaxationLiteral = Lit.make(variable, positive = true)
                    if (reverseUnit) {
                        nextGuard++
                        reverseUnit = false
                        Clause(intArrayOf(Lit.negate(relaxationLiteral), Lit.negate(literals[0])))
                    } else if (literals.size == 1) {
                        // Keep the priced unit's channel available to branch and propagate in both directions.
                        reverseUnit = true
                        weights[variable] = source.softWeights[clause]
                        Clause(intArrayOf(relaxationLiteral, literals[0]))
                    } else {
                        nextGuard++
                        weights[variable] = source.softWeights[clause]
                        val guard = IntArray(literals.size + 1)
                        for (i in literals.indices) {
                            cancellation.charge(1)
                            if (cancellation()) return null
                            guard[i] = literals[i]
                        }
                        // A sorted nonunit guard shares the posting and linear literal arrays.
                        guard[literals.size] = relaxationLiteral
                        Clause(guard)
                    }
                }
            }
            val complete = BakedProblem.fromAugmentedRoot(hard, width, factors)
            val costs = LinearObjectiveSpec.takeBoolWeights(weights, constant).toLinearObjective()
            return WeightedClauseRelaxation(complete, costs, sourceObjective, hard.numBoolVars, guarded)
        }
    }
}
