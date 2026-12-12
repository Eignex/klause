package com.eignex.klause.bench.lab

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.BigFraction
import kotlinx.serialization.json.JsonObject
import kotlinx.serialization.json.buildJsonObject
import kotlinx.serialization.json.put
import kotlin.time.TimeSource

internal object PreparedFiniteBlockSolve {
    fun measure(
        problem: BakedProblem,
        objective: LinearObjective,
        cancellation: ExecutionControl,
        seed: Long,
        split: Boolean,
        originalObjective: (Sample, ExecutionControl) -> String?,
    ): JsonObject {
        val budget = PresolveBudget(40_000_000L)
        val stop = budget.orSpent(cancellation)
        val search = SearchFunding(40_000L)
        val nodeAllowance = 2_000L
        var spentNodes = 0L
        val started = TimeSource.Monotonic.markNow()
        val splitBlocks = if (split) supports(problem, stop) else null
        var completedBlocks = 0
        var optimalBlocks = 0
        var combined: Sample? = null
        var aggregated: BigFraction? = null
        if (!stop() && !split) {
            val nodes = NodeBudget(nodeAllowance)
            val result = search.optimize(problem, objective, nodes, seed, stop)
            spentNodes = nodes.spent
            combined = result?.assignment
            completedBlocks = if (combined == null) 0 else 1
            optimalBlocks = if (result is MinimizeResult.Optimal) 1 else 0
        } else if (splitBlocks != null && splitBlocks.size >= 2 && !stop()) {
            val costs = objective.intCoefficients
            val coordinates = LongArray(problem.numIntVars) { id ->
                val domain = problem.rootIntDomain(id)
                if (costs.getOrElse(id) { 0L } < 0L) domain.max else domain.min
            }
            val owned = BooleanArray(coordinates.size)
            var costSum = BigFraction.ofLong(objective.constant)
            for ((index, factors) in splitBlocks.withIndex()) {
                if (stop()) break
                val block = restrict(problem, factors, stop) ?: break
                val localCost = LinearObjective(intCoefficients = LongArray(block.columns.size) {
                    val id = block.columns[it]
                    if (problem.rootIntDomain(id).isFixed) 0L else costs.getOrElse(id) { 0L }
                })
                val nodes = NodeBudget(((nodeAllowance - spentNodes) / (splitBlocks.size - index)).coerceAtLeast(0L))
                val result = search.optimize(block.model, localCost, nodes, seed, stop)
                spentNodes += nodes.spent
                val point = result?.assignment ?: break
                stop.charge(2L * block.columns.size)
                if (stop()) break
                for ((local, id) in block.columns.withIndex()) {
                    if (problem.rootIntDomain(id).isFixed) continue
                    check(!owned[id])
                    owned[id] = true
                    coordinates[id] = point.intValue(local)
                }
                costSum += localCost.evaluateExact(point)
                completedBlocks++
                if (result is MinimizeResult.Optimal) optimalBlocks++
            }
            stop.charge(3L * problem.numIntVars)
            if (completedBlocks == splitBlocks.size && !stop()) {
                for (id in coordinates.indices) {
                    if (owned[id]) continue
                    costSum += BigFraction.ofLong(costs.getOrElse(id) { 0L }) * BigFraction.ofLong(coordinates[id])
                }
                val joined = Sample(BooleanArray(0), coordinates)
                check(objective.evaluateExact(joined) == costSum)
                combined = joined
                aggregated = costSum
            }
        }
        val recovered = combined
        val originalValue = recovered?.let { originalObjective(it, stop) }
        return buildJsonObject {
            put("split", split)
            put("declaredBlocks", splitBlocks?.size ?: if (split) 0 else 1)
            put("completedBlocks", completedBlocks)
            put("locallyOptimalBlocks", optimalBlocks)
            put("objective", originalValue)
            put("aggregateWorkingObjective", aggregated?.toString())
            put("acceptedPoint", originalValue != null)
            put("work", budget.spent())
            put("workAllowance", budget.allowance)
            put("searchWork", search.spent)
            put("searchWorkAllowance", search.allowance)
            put("nodes", spentNodes)
            put("nodeAllowance", nodeAllowance)
            put("elapsedNs", started.elapsedNow().inWholeNanoseconds)
        }
    }

    private class SearchFunding(val allowance: Long) {
        var spent = 0L
            private set

        fun optimize(
            problem: BakedProblem,
            objective: LinearObjective,
            nodes: NodeBudget,
            seed: Long,
            stop: ExecutionControl,
        ): MinimizeResult? {
            val remaining = allowance - spent
            if (remaining <= 0L || stop()) return null
            val params = BacktrackParams(randomSeed = seed, nodeBudget = nodes,
                lpPlan = LpPlan(bounding = true), cancellation = stop)
            return BacktrackSolver(problem).resumable(objective, params).use { search ->
                var accepted: MinimizeResult.WithSample? = null
                try {
                    search.runSlice(stop, Long.MAX_VALUE, remaining) { accepted = it } ?: accepted
                } finally {
                    spent += search.work
                }
            }
        }
    }

    private fun supports(problem: BakedProblem, stop: ExecutionControl): List<List<Int>>? {
        stop.charge(problem.numIntVars.toLong() + problem.numFactors)
        if (stop()) return null
        val free = BooleanArray(problem.numIntVars) { !problem.rootIntDomain(it).isFixed }
        val owners = IntDisjointSet(problem.numIntVars)
        val anchor = IntArray(problem.numFactors) { -1 }
        for ((index, factor) in problem.factors.withIndex()) {
            val integers = factor.intVars
            stop.charge(1L + 2L * integers.size)
            if (stop()) return null
            for (column in integers) {
                if (!free[column]) continue
                val before = anchor[index]
                if (before < 0) anchor[index] = column else owners.union(before, column)
            }
        }
        val groups = LinkedHashMap<Int, MutableList<Int>>()
        for ((index, leader) in anchor.withIndex()) {
            stop.charge(1L)
            if (stop()) return null
            if (leader >= 0) groups.getOrPut(owners.find(leader)) { ArrayList() }.add(index)
        }
        return groups.values.toList()
    }

    private class Block(val model: BakedProblem, val columns: IntArray)

    private fun restrict(problem: BakedProblem, factors: List<Int>, stop: ExecutionControl): Block? {
        stop.charge(problem.numIntVars.toLong() + factors.size)
        if (stop()) return null
        val oldToNew = IntArray(problem.numIntVars) { -1 }
        val columns = ArrayList<Int>()
        for (index in factors) {
            val factor = problem.factors[index]
            val variables = factor.intVars
            stop.charge(1L + 2L * variables.size + factor.structuralKeyWeight)
            if (stop()) return null
            for (column in variables) if (oldToNew[column] < 0) {
                oldToNew[column] = columns.size
                columns.add(column)
            }
        }
        val remap = VarRemap(IntArray(0), oldToNew)
        val model = Problem.of(0, columns.size, Array(columns.size) { problem.rootIntDomain(columns[it]) },
            factors.map { problem.factors[it].remap(remap) }, settings = problem.settings, semantics = problem.semantics)
        if (stop()) return null
        return Block(model.bake(stop), columns.toIntArray()).takeUnless { stop() }
    }
}
