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
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyDoubleArray
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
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
    fun sourceSample(sample: Sample): Sample =
        Sample.fromOwned(BooleanArray(sourceWidth, sample::boolValue), emptyLongArray())
            .withSourceSemantics(problem.semantics)

    fun sourceResult(result: MinimizeResult, cancellation: ExecutionControl): MinimizeResult {
        if (result is MinimizeResult.Infeasible) return result.copy(core = null, evidence = null)
        if (result !is MinimizeResult.WithSample) return result
        val sample = sourceSample(result.sample)
        val cost = sourceObjective.evaluateExact(sample, cancellation)
            ?: return MinimizeResult.Unknown(TerminationReason.Cancelled, result.stats)
        return when (result) {
            is MinimizeResult.BestFound -> result.copy(sample = sample, objective = cost.toDouble(), evidence = null)
            is MinimizeResult.Optimal -> result.copy(sample = sample, objective = cost.toDouble(), evidence = null)
            is MinimizeResult.Unbounded -> MinimizeResult.Unknown(TerminationReason.Unsupported, result.stats)
        }
    }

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
            values[sourceWidth + index] = sourceObjective.violated(guardedClauses[index], cancellation, sample::boolValue)
                ?: return null
        }
        return Sample.fromOwned(values, emptyLongArray()).withSourceSemantics(problem.semantics)
    }

    companion object {
        fun prepare(
            hard: BakedProblem,
            sourceObjective: WeightedClauseObjective,
            cancellation: ExecutionControl,
        ): WeightedClauseRelaxation? {
            if (cancellation()) return null
            val source = sourceObjective.source
            val guarded = IntArrayList()
            val unitWeights = LongArray(hard.numBoolVars)
            var constant = source.fixedCost
            for (index in source.softWeights.indices) {
                cancellation.charge(1)
                if (cancellation()) return null
                val literals = source.softLiterals[index]
                if (literals.size == 1) {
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
            }
            return finish(hard, sourceObjective, constant, unitWeights, guarded.toIntArray(), cancellation)
        }

        private fun finish(
            hard: BakedProblem,
            sourceObjective: WeightedClauseObjective,
            constant: Long,
            unitWeights: LongArray,
            guarded: IntArray,
            cancellation: ExecutionControl,
        ): WeightedClauseRelaxation? {
            if (guarded.isEmpty()) {
                val costs = LinearObjectiveSpec.takeBoolWeights(unitWeights, constant).toLinearObjective()
                return WeightedClauseRelaxation(hard, costs, sourceObjective, hard.numBoolVars, guarded)
            }
            val width = hard.numBoolVars + guarded.size
            val weights = unitWeights.copyOf(width)
            val source = sourceObjective.source
            val factors = Array<Factor>(hard.numFactors + guarded.size) { position ->
                cancellation.charge(1)
                if (cancellation()) return null
                if (position < hard.numFactors) {
                    hard.factors[position]
                } else {
                    val offset = position - hard.numFactors
                    val clause = guarded[offset]
                    val variable = hard.numBoolVars + offset
                    val literals = source.softLiterals[clause]
                    val guard = IntArray(literals.size + 1)
                    guard[0] = Lit.make(variable, positive = true)
                    for (i in literals.indices) {
                        cancellation.charge(1)
                        if (cancellation()) return null
                        guard[i + 1] = literals[i]
                    }
                    weights[variable] = source.softWeights[clause]
                    Clause(guard)
                }
            }
            val complete = BakedProblem(
                numBoolVars = width,
                numIntVars = 0,
                intDomains = emptyArray(),
                factors = factors,
                numRealVars = 0,
                realLower = emptyDoubleArray(),
                realUpper = emptyDoubleArray(),
                cancellation = cancellation,
                alreadyFolded = true,
                settings = hard.settings,
                semantics = hard.semantics,
                trustedRootDeductions = hard.rootDeductions,
            )
            val costs = LinearObjectiveSpec.takeBoolWeights(weights, constant).toLinearObjective()
            return WeightedClauseRelaxation(complete, costs, sourceObjective, hard.numBoolVars, guarded)
        }
    }
}
