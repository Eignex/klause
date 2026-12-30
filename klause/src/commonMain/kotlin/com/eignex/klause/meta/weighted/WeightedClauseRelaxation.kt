@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.meta.weighted

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.lowering.WeightedUnitCosts
import com.eignex.klause.lowering.coalesceWeightedClauses
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.objective.hasUniformWeights
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyLongArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi

internal class WeightedClauseRelaxation private constructor(
    val problem: BakedProblem,
    val objective: LinearObjective,
    private val sourceObjective: WeightedClauseObjective,
    private val sourceWidth: Int,
    private val guardedLiterals: Array<IntArray>,
) {
    // Each original point extends at its exact cost. A guarded point can pay for extra relaxations.
    // Re-evaluating the projected point is therefore necessary before publishing a source incumbent.
    fun sourceSample(sample: Sample, cancellation: ExecutionControl): Sample? {
        if (cancellation()) return null
        val values = BooleanArray(sourceWidth)
        var pending = 0L
        for (variable in values.indices) {
            values[variable] = sample.boolValue(variable)
            if (++pending == CLAUSE_PROJECTION_BATCH) {
                cancellation.charge(pending)
                pending = 0L
                if (cancellation()) return null
            }
        }
        cancellation.charge(pending)
        return if (cancellation()) null
        else Sample.fromOwned(values, emptyLongArray()).withSourceSemantics(problem.semantics)
    }

    // A pooled point is either over the source variables or over this relaxation's; any other width is foreign.
    fun projectPooled(sample: Sample, cancellation: ExecutionControl): Sample? = when {
        sample.numBoolVars == sourceObjective.source.numOriginalBoolVars -> sample
        sample.numBoolVars >= problem.numBoolVars -> sourceSample(sample, cancellation)
        else -> null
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
        if (guardedLiterals.isEmpty()) return sample
        if (cancellation()) return null
        val values = BooleanArray(problem.numBoolVars)
        for (variable in 0 until sourceWidth) {
            if (cancellation.stoppedAfter()) return null
            values[variable] = sample.boolValue(variable)
        }
        for (index in guardedLiterals.indices) {
            values[sourceWidth + index] =
                clauseViolated(guardedLiterals[index], cancellation, sample::boolValue) ?: return null
        }
        return Sample.fromOwned(values, emptyLongArray()).withSourceSemantics(problem.semantics)
    }

    fun sharedIncumbents(
        source: IncumbentSource<Sample, *>,
        cancellation: ExecutionControl,
    ): IncumbentSource<Sample, Any?> {
        val cached = AtomicReference<VerifiedIncumbent<Sample, Any?>?>(null)
        return IncumbentSource {
            val current = source.current() ?: return@IncumbentSource null
            val previous = cached.load()
            if (previous != null && previous.version == current.version) return@IncumbentSource previous
            val extended = when (current.assignment.numBoolVars) {
                problem.numBoolVars -> current.assignment
                sourceWidth -> extend(current.assignment, cancellation)
                else -> null
            } ?: return@IncumbentSource previous
            val next = VerifiedIncumbent<Sample, Any?>(extended, current.objective, current.version)
            var published = next
            while (true) {
                val held = cached.load()
                if (held != null && held.version >= next.version) {
                    published = held
                    break
                }
                if (cached.compareAndSet(held, next)) break
            }
            published
        }
    }

    companion object {
        fun prepare(
            hard: BakedProblem,
            sourceObjective: WeightedClauseObjective,
            cancellation: ExecutionControl,
        ): WeightedClauseRelaxation? {
            if (cancellation()) return null
            val raw = sourceObjective.source
            val source = if (raw.coalesced) {
                raw
            } else {
                val coalesced = coalesceWeightedClauses(raw.softLiterals, raw.softWeights, cancellation) ?: return null
                if (!coalesced.changed) {
                    raw
                } else {
                    WeightedClauseSource(
                        raw.problem, raw.numOriginalBoolVars, coalesced.softLiterals, coalesced.softWeights,
                        raw.fixedCost, coalesced = true,
                    )
                }
            }
            val guarded = IntArrayList()
            val units = WeightedUnitCosts(hard.numBoolVars, source.fixedCost)
            // Equal-weight unit objectives can fold into source columns; differently
            // priced units retain their own channels for branching and propagation.
            val uniform = source.hasUniformWeights(cancellation) ?: return null
            var guardedUnits = 0
            for (index in source.softWeights.indices) {
                if (cancellation.stoppedAfter()) return null
                val literals = source.softLiterals[index]
                if (uniform && literals.size == 1 && units.fold(literals[0], source.softWeights[index])) continue
                guarded.add(index)
                if (literals.size == 1) guardedUnits++
            }
            val guardedLiterals = Array(guarded.size) { source.softLiterals[guarded[it]] }
            val guardedWeights = LongArray(guarded.size) { source.softWeights[guarded[it]] }
            return finish(hard, sourceObjective, units, guardedLiterals, guardedWeights, guardedUnits, cancellation)
        }

        @Suppress("LongParameterList")
        private fun finish(
            hard: BakedProblem,
            sourceObjective: WeightedClauseObjective,
            units: WeightedUnitCosts,
            guardedLiterals: Array<IntArray>,
            guardedWeights: LongArray,
            guardedUnits: Int,
            cancellation: ExecutionControl,
        ): WeightedClauseRelaxation? {
            if (guardedLiterals.isEmpty()) {
                return WeightedClauseRelaxation(
                    hard, units.objective().toLinearObjective(), sourceObjective, hard.numBoolVars, emptyArray(),
                )
            }
            val width = hard.numBoolVars + guardedLiterals.size
            units.reserveColumns(width)
            var nextGuard = 0
            var reverseUnit = false
            val factors = Array<Factor>(hard.numFactors + guardedLiterals.size + guardedUnits) { position ->
                if (cancellation.stoppedAfter()) return null
                if (position < hard.numFactors) {
                    hard.factors[position]
                } else {
                    val variable = hard.numBoolVars + nextGuard
                    val literals = guardedLiterals[nextGuard]
                    val weight = guardedWeights[nextGuard]
                    val relaxationLiteral = Lit.make(variable, positive = true)
                    if (reverseUnit) {
                        nextGuard++
                        reverseUnit = false
                        Clause(intArrayOf(Lit.negate(relaxationLiteral), Lit.negate(literals[0])))
                    } else if (literals.size == 1) {
                        // Keep the priced unit's channel available to branch and propagate in both directions.
                        reverseUnit = true
                        units.priceGuard(variable, weight)
                        Clause(intArrayOf(relaxationLiteral, literals[0]))
                    } else {
                        nextGuard++
                        units.priceGuard(variable, weight)
                        val guard = IntArray(literals.size + 1)
                        for (i in literals.indices) {
                            if (cancellation.stoppedAfter()) return null
                            guard[i] = literals[i]
                        }
                        // A sorted nonunit guard shares the posting and linear literal arrays.
                        guard[literals.size] = relaxationLiteral
                        Clause(guard)
                    }
                }
            }
            val complete = BakedProblem.fromAugmentedRoot(hard, width, factors)
            val costs = units.objective().toLinearObjective()
            return WeightedClauseRelaxation(complete, costs, sourceObjective, hard.numBoolVars, guardedLiterals)
        }

        private inline fun clauseViolated(
            literals: IntArray,
            cancellation: ExecutionControl,
            value: (Int) -> Boolean,
        ): Boolean? {
            for (literal in literals) {
                if (cancellation.stoppedAfter()) return null
                if (Lit.evaluate(literal, value(Lit.variable(literal)))) return false
            }
            return true
        }
    }
}
