package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.PreparedWeightedClauseObjective
import com.eignex.klause.localsearch.WeightedClauseOccurrences
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.RepairSearch
import com.eignex.klause.solver.RepairSearchStep
import com.eignex.klause.solver.ResumableOptimizer
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.pipeline.WeightedClauseRelaxation
import com.eignex.klause.solver.pipeline.WeightedClauseSearch
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import kotlin.random.Random

internal class WeightedAlns(
    val objective: WeightedClauseObjective,
    private val occurrences: WeightedClauseOccurrences,
    private val relaxation: WeightedClauseRelaxation,
    local: LocalSearchSolver,
    private val repair: BacktrackSolver,
    lifetime: ExecutionControl,
) {
    private val preparedObjective = PreparedWeightedClauseObjective(objective, occurrences)

    val inner: ResumableOptimizer<LocalSearchParams> = object : ResumableOptimizer<LocalSearchParams> by local {
        override fun minimize(objective: Objective, params: LocalSearchParams): MinimizeResult =
            local.engine.improvements(preparedObjective, params).last()

        override fun resumable(objective: Objective, params: LocalSearchParams) =
            local.engine.resumable(preparedObjective, params)
    }

    val backtrack: ResumableOptimizer<BacktrackParams> = object : ResumableOptimizer<BacktrackParams> by repair {
        override fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult =
            repair.openImprovements(relaxation.objective, params).use {
                relaxation.sourceMinimum(it, params.cancellation)
            }

        override fun resumable(objective: Objective, params: BacktrackParams) = WeightedClauseSearch(
            repair.resumable(relaxation.objective, params),
            project = { relaxation.sourceResult(it, lifetime) },
        )
    }

    fun openRepair(params: BacktrackParams): RepairSearch {
        val search = repair.openRepair(relaxation.objective, params)
        return object : RepairSearch by search {
            override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long) =
                search.runSlice(cancellation, millis, work).project(cancellation)

            override fun repairStep(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                cancellation: ExecutionControl,
            ) = search.repairStep(assumptions, decisionBudget, cutoff, cancellation).project(cancellation)
        }
    }

    val destroyOperators: List<DestroyOperator> =
        listOf(DestroyOperator.Random, ObjectiveDestroy(), DestroyOperator.AdjacencyRelated)

    private fun RepairSearchStep.project(cancellation: ExecutionControl): RepairSearchStep {
        val point = sample ?: return this
        val projected = relaxation.sourceSample(point, cancellation)
        return if (projected == null) RepairSearchStep(null, TerminationReason.Cancelled)
        else copy(sample = projected)
    }

    private inner class ObjectiveDestroy : DestroyOperator {
        override fun destroy(
            rng: Random, problem: BakedProblem, incumbent: Sample, objective: LinearObjective, fraction: Double,
        ): FreedVars = destroy(rng, problem, incumbent, objective, fraction, Assumptions.None, ExecutionControl.Never)

        override fun destroy(
            rng: Random,
            problem: BakedProblem,
            incumbent: Sample,
            objective: LinearObjective,
            fraction: Double,
            assumptions: Assumptions,
            cancellation: ExecutionControl,
        ): FreedVars {
            val source = this@WeightedAlns.objective.source
            val values = DoubleArray(problem.numBoolVars)
            val candidates = IntArrayList(occurrences.variables.size)
            for (variable in occurrences.variables) {
                if (cancellation()) return FreedVars(emptyIntArray(), emptyIntArray())
                cancellation.charge(1)
                if (!assumptions.isFrozenBool(variable)) candidates.add(variable)
            }
            for (i in source.softWeights.indices) {
                val violated = this@WeightedAlns.objective.violated(i, cancellation, incumbent::boolValue)
                    ?: return FreedVars(emptyIntArray(), emptyIntArray())
                if (!violated) continue
                val weight = source.softWeights[i].toDouble()
                for (literal in source.softLiterals[i]) {
                    if (cancellation()) return FreedVars(emptyIntArray(), emptyIntArray())
                    cancellation.charge(1)
                    values[Lit.variable(literal)] += weight
                }
            }
            candidates.sortByIntKey(descending = true) {
                cancellation.charge(1)
                if (cancellation()) return FreedVars(emptyIntArray(), emptyIntArray())
                values[it].toFloat().toBits()
            }
            if (cancellation()) return FreedVars(emptyIntArray(), emptyIntArray())
            val width = (fraction * problem.numBoolVars).toInt().coerceAtLeast(1)
            return FreedVars(IntArray(minOf(width, candidates.size)) { candidates[it] }, emptyIntArray())
        }
    }
}
