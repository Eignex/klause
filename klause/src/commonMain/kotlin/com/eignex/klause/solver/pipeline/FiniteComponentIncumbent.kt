package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.fitsPresolveEntry
import com.eignex.klause.presolve.observe
import com.eignex.klause.presolve.presolveSize
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntDisjointSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedMul
import kotlin.coroutines.cancellation.CancellationException
import kotlin.time.Duration
import kotlin.time.TimeSource

internal class FiniteComponentOffer(val sample: Sample?, val elapsed: Duration)

internal class FiniteComponentIncumbent(
    private val problem: BakedProblem,
    private val objective: LinearObjective,
    private val context: LpSolveContext,
    private val budget: PresolveBudget,
    private val callerNodes: NodeBudget?,
    private val seed: Long,
    private val cancellation: ExecutionControl,
) {
    private val costs = objective.intCoefficientValues
    private val nodeAllowance = minOf(callerNodes?.decisionsLeft()?.div(2L) ?: NODE_LIMIT, NODE_LIMIT)
    private var usedNodes = 0L
    private var completed = 0L

    fun offer(checkSource: (Sample, ExecutionControl) -> Boolean): FiniteComponentOffer? {
        if (problem.numBoolVars != 0 || problem.numRealVars != 0 || problem.intBounds.hasOpenSides ||
            problem.factorProjections?.nativePropagation == false ||
            problem.factorProjections?.builtInRelaxation == false ||
            nodeAllowance <= 0L
        ) return null
        val work = minOf(budget.remaining() / 16L, WORK_LIMIT)
        if (work <= 0L || cancellation()) return null
        val started = TimeSource.Monotonic.markNow()
        val token = budget.slice(work) or cancellation
        val point = budget.observe("independent-component-incumbent", PresolveLane.FINITE,
            { problem.presolveSize() }, null) { observation ->
            val components = partition(token) ?: return@observe null
            val point = try {
                if (components.size >= 2) complete(components, token) else null
            } catch (failure: CancellationException) {
                if (!token()) throw failure
                null
            }
            observation?.structuralImpact = mapOf("blocks" to components.size.toLong(),
                "completedBlocks" to completed, "nodes" to usedNodes,
                "numericalLp" to if (context.numericalDeductions) 1L else 0L)
            if (point == null || token()) return@observe null
            if (!checkWorkingPoint(point, token) || !checkSource(point, token) || token()) return@observe null
            observation?.outcome = PresolveInvocationOutcome.COMPLETE
            point
        }
        return FiniteComponentOffer(point, started.elapsedNow())
    }

    private fun partition(token: ExecutionControl): List<IntArrayList>? {
        val work = 2L * problem.numIntVars + 2L * problem.numFactors
        if (!token.fitsPresolveEntry(work)) return null
        token.charge(work)
        if (token()) return null
        val connected = IntDisjointSet(problem.numIntVars)
        val anchors = IntArray(problem.numFactors) { -1 }
        for ((index, factor) in problem.factors.withIndex()) {
            val columns = factor.intVars
            token.charge(1L + 2L * columns.size)
            if (token()) return null
            for (column in columns) {
                if (problem.rootIntDomain(column).isFixed) continue
                val anchor = anchors[index]
                if (anchor < 0) anchors[index] = column else connected.union(anchor, column)
            }
        }
        val factors = LinkedHashMap<Int, IntArrayList>()
        for ((index, anchor) in anchors.withIndex()) {
            if (token()) return null
            if (anchor >= 0) factors.getOrPut(connected.find(anchor)) { IntArrayList() }.add(index)
        }
        return factors.values.toList()
    }

    private fun complete(components: List<IntArrayList>, token: ExecutionControl): Sample? {
        token.charge(3L * problem.numIntVars)
        if (token()) return null
        val coordinates = LongArray(problem.numIntVars) {
            val domain = problem.rootIntDomain(it)
            if (costs.getOrElse(it) { 0L } < 0L) domain.max else domain.min
        }
        val assigned = BooleanArray(coordinates.size)
        var value = BigFraction.ofLong(objective.constant)
        for ((index, factors) in components.withIndex()) {
            val remaining = components.size - index
            val block = restrict(factors, token) ?: return null
            val localObjective = LinearObjective(intCoefficients = LongArray(block.columns.size) {
                val column = block.columns[it]
                if (problem.rootIntDomain(column).isFixed) 0L else costs.getOrElse(column) { 0L }
            })
            val point = firstPoint(block.model, localObjective, remaining, token) ?: return null
            token.charge(2L * block.columns.size)
            if (token()) return null
            for ((local, column) in block.columns.withIndex()) {
                if (problem.rootIntDomain(column).isFixed) continue
                if (assigned[column]) return null
                assigned[column] = true
                coordinates[column] = point.intValue(local)
            }
            value += localObjective.evaluateExact(point)
            completed++
        }
        token.charge(3L * coordinates.size)
        if (token()) return null
        for (column in coordinates.indices) {
            if (assigned[column]) continue
            value += BigFraction.ofLong(costs.getOrElse(column) { 0L }) * BigFraction.ofLong(coordinates[column])
        }
        val point = Sample(BooleanArray(0), coordinates)
        return point.takeIf { objective.evaluateExact(it) == value }
    }

    private class Block(val model: BakedProblem, val columns: IntArray)

    private fun restrict(factors: IntArrayList, token: ExecutionControl): Block? {
        val work = 2L * problem.numIntVars + factors.size
        if (!token.fitsPresolveEntry(work)) return null
        token.charge(work)
        if (token()) return null
        val local = IntArray(problem.numIntVars) { -1 }
        val columns = IntArrayList()
        factors.forEach { index ->
            val factor = problem.factors[index]
            val variables = factor.intVars
            token.charge(1L + 2L * variables.size + factor.structuralKeyWeight)
            if (token()) return null
            for (column in variables) {
                if (local[column] >= 0) continue
                local[column] = columns.size
                columns.add(column)
            }
        }
        val remap = VarRemap(IntArray(0), local)
        val model = Problem.of(0, columns.size, Array(columns.size) { problem.rootIntDomain(columns[it]) },
            Array(factors.size) { problem.factors[factors[it]].remap(remap) }, settings = problem.settings,
            semantics = problem.semantics)
        if (token()) return null
        return Block(model.bake(token), columns.toIntArray()).takeUnless { token() }
    }

    private fun firstPoint(
        model: BakedProblem,
        objective: LinearObjective,
        remainingBlocks: Int,
        token: ExecutionControl,
    ): Sample? {
        val workShare = (token.admission?.quotaAvailable ?: return null) / LP_WORK_PER_NODE / remainingBlocks
        val nodeShare = (nodeAllowance - usedNodes) / remainingBlocks
        if (workShare <= 0L || nodeShare <= 0L || token()) return null
        val nodes = NodeBudget(nodeShare)
        var accepted: Sample? = null
        val params = BacktrackParams(randomSeed = seed, nodeBudget = nodes, lpPlan = LpPlan(bounding = true),
            cancellation = token)
        return BacktrackSolver(model, context).resumable(objective, params).use { search ->
            try {
                val stop = token or ExecutionControl { accepted != null }
                val terminal = search.runSlice(stop, Long.MAX_VALUE, workShare) { accepted = it.sample }
                terminal?.assignment ?: accepted
            } finally {
                token.charge(saturatedMul(search.work, LP_WORK_PER_NODE))
                usedNodes += nodes.spent
                callerNodes?.allowance?.spendWork(nodes.spent)
            }
        }
    }

    private fun checkWorkingPoint(point: Sample, token: ExecutionControl): Boolean {
        var visits: (() -> Long)? = null
        val stop = token or ExecutionControl {
            (visits?.invoke() ?: 0L) >= (token.admission?.quotaAvailable ?: 0L)
        }
        token.charge(problem.numFactors.toLong() + 2L * problem.numIntVars)
        if (stop()) return false
        return FinitePointCheck(problem).check(Candidate(point, objective.evaluateExact(point)), stop,
            assumptions = Assumptions.None,
            onPropagationWork = { visits = it }, onWork = token::charge) is Verification.Accepted && !token()
    }

    private companion object {
        const val WORK_LIMIT = 40_000L * LP_WORK_PER_NODE
        const val NODE_LIMIT = 2_000L
    }
}
