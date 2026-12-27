package com.eignex.klause.meta.alns

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.engine.RepairSearch
import com.eignex.klause.engine.RepairSearchStep
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.PreparedWeightedClauseObjective
import com.eignex.klause.localsearch.WeightedClauseOccurrences
import com.eignex.klause.meta.weighted.WeightedClauseRelaxation
import com.eignex.klause.meta.weighted.WeightedClauseSearch
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList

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
        val search = repair.openRepair(relaxation.objective, params, ownsWorkDebt = false)
        return object : RepairSearch by search {
            override fun runSlice(cancellation: ExecutionControl, millis: Long, work: Long) =
                search.runSlice(cancellation, millis, work).project(cancellation)

            override fun repairStep(
                assumptions: Assumptions,
                decisionBudget: Long,
                cutoff: Double,
                cancellation: ExecutionControl,
                workBudget: Long,
            ) = search.repairStep(assumptions, decisionBudget, cutoff, cancellation, workBudget).project(cancellation)
        }
    }

    val destroyOperators: List<DestroyOperator> =
        listOf(DestroyOperator.Random, DestroyOperator { it.freeViolatedWeight() }, DestroyOperator.AdjacencyRelated)

    fun extendPooled(sample: Sample, cancellation: ExecutionControl): Sample? =
        relaxation.extend(sample, cancellation)

    fun projectPooled(sample: Sample, cancellation: ExecutionControl): Sample? = when {
        sample.numBoolVars == objective.source.numOriginalBoolVars -> sample
        sample.numBoolVars >= relaxation.problem.numBoolVars -> relaxation.sourceSample(sample, cancellation)
        else -> null
    }

    private fun RepairSearchStep.project(cancellation: ExecutionControl): RepairSearchStep {
        val point = sample ?: return this
        val projected = relaxation.sourceSample(point, cancellation)
        return if (projected == null) RepairSearchStep(null, TerminationReason.Cancelled)
        else copy(sample = projected)
    }

    private fun DestroyRequest.freeViolatedWeight(): FreedVars {
        val source = this@WeightedAlns.objective.source
        val values = DoubleArray(problem.numBoolVars)
        val candidates = IntArrayList(occurrences.variables.size)
        for (variable in occurrences.variables) {
            if (cancellation()) return FreedVars.NONE
            cancellation.charge(1)
            if (!assumptions.isFrozenBool(variable)) candidates.add(variable)
        }
        for (i in source.softWeights.indices) {
            val violated = this@WeightedAlns.objective.violated(i, cancellation, incumbent::boolValue)
                ?: return FreedVars.NONE
            if (!violated) continue
            val weight = source.softWeights[i].toDouble()
            for (literal in source.softLiterals[i]) {
                if (cancellation()) return FreedVars.NONE
                cancellation.charge(1)
                values[Lit.variable(literal)] += weight
            }
        }
        candidates.sortByIntKey(descending = true) {
            if (cancellation.stoppedAfter()) return FreedVars.NONE
            values[it].toFloat().toBits()
        }
        if (cancellation()) return FreedVars.NONE
        val width = (fraction * problem.numBoolVars).toInt().coerceAtLeast(1)
        return FreedVars(IntArray(minOf(width, candidates.size)) { candidates[it] }, emptyIntArray())
    }
}
