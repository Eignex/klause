package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.VarRemap
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.LpSourcePreparation
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.fitsPresolveEntry
import com.eignex.klause.presolve.observe
import com.eignex.klause.presolve.presolveSize
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.solver.search.SearchInvocationResources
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
    private val lpSourcePreparation: LpSourcePreparation = LpSourcePreparation.ADMITTED,
) {
    private val boolCount = problem.numBoolVars
    private val intCosts = objective.intCoefficientValues
    private val boolCosts = objective.boolWeightValues
    private val nodeAllowance = minOf(callerNodes?.decisionsLeft()?.div(2L) ?: NODE_LIMIT, NODE_LIMIT)
    private var usedNodes = 0L
    private var completed = 0L
    private var improved = 0L

    fun offer(
        incumbent: Sample? = null,
        callerStartupDecisions: Long = 0L,
        checkSource: (Sample, ExecutionControl) -> Boolean,
    ): FiniteComponentOffer? {
        val width = boolCount.toLong() + problem.numIntVars
        if (!applicable(problem) || nodeAllowance <= 0L) return null
        val work = workAllowance(budget)
        if (work <= 0L || cancellation()) return null
        val started = TimeSource.Monotonic.markNow()
        val token = budget.slice(work) or cancellation
        val point = budget.observe("independent-component-incumbent", PresolveLane.FINITE,
            { problem.presolveSize() }, null) { observation ->
            val split = partition(width.toInt(), token) ?: return@observe null
            var seeded = false
            val point = try {
                if (split.blocks.size < 2 || split.dominant) {
                    observation?.outcome = PresolveInvocationOutcome.ELIGIBILITY_SKIP
                    null
                } else {
                    val checkedIncumbent = incumbent?.takeIf {
                        it.numBoolVars == boolCount && it.numIntVars == problem.numIntVars && checkSource(it, token)
                    }
                    seeded = checkedIncumbent != null
                    when {
                        token() -> null
                        checkedIncumbent != null -> improve(split, width.toInt(), checkedIncumbent, token)
                        else -> complete(split, width.toInt(), token)
                    }
                }
            } catch (failure: CancellationException) {
                if (!token()) throw failure
                null
            }
            observation?.structuralImpact = mapOf("blocks" to split.blocks.size.toLong(),
                "completedBlocks" to completed, "improvedBlocks" to improved, "nodes" to usedNodes,
                "seeded" to if (seeded) 1L else 0L,
                "callerStartupDecisions" to callerStartupDecisions,
                "dominantBlock" to if (split.dominant) 1L else 0L,
                "numericalLp" to if (context.numericalDeductions) 1L else 0L)
            if (point == null || token()) return@observe null
            if (!checkWorkingPoint(point, token) || !checkSource(point, token) || token()) return@observe null
            observation?.outcome = PresolveInvocationOutcome.COMPLETE
            point
        }
        return FiniteComponentOffer(point, started.elapsedNow())
    }

    private class Partition(
        val blocks: List<IntArrayList>,
        val fixedBools: ByteArray,
        val dominant: Boolean,
        val hasActiveBooleans: Boolean,
    )

    private fun partition(width: Int, token: ExecutionControl): Partition? {
        val work = 2L * width + 2L * problem.numFactors + 2L * boolCount
        if (!token.fitsPresolveEntry(work)) return null
        token.charge(work)
        if (token()) return null
        val fixedBools = ByteArray(boolCount)
        (problem.rootDeductions as? PropagationResult.Implied)?.forEachBool { id, value ->
            fixedBools[id] = if (value) FIXED_TRUE else FIXED_FALSE
        }
        val connected = IntDisjointSet(width)
        val anchors = IntArray(problem.numFactors) { -1 }
        var hasActiveBooleans = false
        for ((index, factor) in problem.factors.withIndex()) {
            val ints = factor.intVars
            val bools = factor.boolVars
            token.charge(1L + 2L * (ints.size.toLong() + bools.size))
            if (token()) return null
            var anchor = -1
            for (column in bools) {
                if (fixedBools[column] != UNFIXED) continue
                hasActiveBooleans = true
                if (anchor < 0) anchor = column else connected.union(anchor, column)
            }
            for (column in ints) {
                if (problem.rootIntDomain(column).isFixed) continue
                val slot = boolCount + column
                if (anchor < 0) anchor = slot else connected.union(anchor, slot)
            }
            anchors[index] = anchor
        }
        val factors = LinkedHashMap<Int, IntArrayList>()
        var activeFactors = 0
        for ((index, anchor) in anchors.withIndex()) {
            if (token()) return null
            if (anchor >= 0) {
                factors.getOrPut(connected.find(anchor)) { IntArrayList() }.add(index)
                activeFactors++
            }
        }
        val largest = factors.entries.firstOrNull { it.value.size > activeFactors / 2 }
        val dominant = if (factors.size < 2 || largest == null) false else {
            hasColumnMajority(largest.key, connected, factors, width, token) ?: return null
        }
        return Partition(factors.values.toList(), fixedBools, dominant, hasActiveBooleans)
    }

    private fun hasColumnMajority(
        root: Int,
        connected: IntDisjointSet,
        factors: Map<Int, IntArrayList>,
        width: Int,
        token: ExecutionControl,
    ): Boolean? {
        val work = 2L * width
        if (!token.fitsPresolveEntry(work)) return null
        token.charge(work)
        var active = 0
        var owned = 0
        for (column in 0 until width) {
            if (token()) return null
            val owner = connected.find(column)
            if (owner !in factors) continue
            active++
            if (owner == root) owned++
        }
        return owned > active / 2
    }

    private fun complete(split: Partition, width: Int, token: ExecutionControl): Sample? {
        token.charge(3L * width)
        if (token()) return null
        val retained = if (split.hasActiveBooleans) coverAndImprove(split, width, token) ?: return null else null
        val bools = BooleanArray(boolCount) { column ->
            val fixed = split.fixedBools[column]
            fixed == FIXED_TRUE || (fixed == UNFIXED && boolCosts.getOrElse(column) { 0L } < 0L)
        }
        val ints = LongArray(problem.numIntVars) {
            val domain = problem.rootIntDomain(it)
            if (intCosts.getOrElse(it) { 0L } < 0L) domain.max else domain.min
        }
        val assigned = BooleanArray(width)
        var value = BigFraction.ofLong(objective.constant)
        for ((index, factors) in split.blocks.withIndex()) {
            val remaining = split.blocks.size - index
            val saved = retained?.get(index)
            val block = saved?.block ?: restrict(factors, split.fixedBools, width, token) ?: return null
            val localObjective = saved?.objective ?: localObjective(block, split.fixedBools)
            val point = saved?.point ?: bestPoint(block.model, localObjective, remaining, token) ?: return null
            token.charge(2L * (block.bools.size.toLong() + block.ints.size))
            if (token()) return null
            for ((local, column) in block.bools.withIndex()) {
                if (split.fixedBools[column] != UNFIXED) continue
                if (assigned[column]) return null
                assigned[column] = true
                bools[column] = point.boolValue(local)
            }
            for ((local, column) in block.ints.withIndex()) {
                if (problem.rootIntDomain(column).isFixed) continue
                val slot = boolCount + column
                if (assigned[slot]) return null
                assigned[slot] = true
                ints[column] = point.intValue(local)
            }
            value += localObjective.evaluateExact(point)
            if (retained == null) completed++
        }
        token.charge(3L * width)
        if (token()) return null
        for (column in bools.indices) {
            if (!assigned[column] && bools[column]) value += BigFraction.ofLong(boolCosts.getOrElse(column) { 0L })
        }
        for (column in ints.indices) {
            if (assigned[boolCount + column]) continue
            value += BigFraction.ofLong(intCosts.getOrElse(column) { 0L }) * BigFraction.ofLong(ints[column])
        }
        val point = Sample(bools, ints)
        return point.takeIf { objective.evaluateExact(it) == value }
    }

    private class Block(val model: BakedProblem, val bools: IntArray, val ints: IntArray)

    private fun localObjective(block: Block, fixedBools: ByteArray): LinearObjective = LinearObjective(
        boolWeights = LongArray(block.bools.size) {
            val column = block.bools[it]
            if (fixedBools[column] != UNFIXED) 0L else boolCosts.getOrElse(column) { 0L }
        },
        intCoefficients = LongArray(block.ints.size) {
            val column = block.ints[it]
            if (problem.rootIntDomain(column).isFixed) 0L else intCosts.getOrElse(column) { 0L }
        },
    )

    private class BlockPoint(val block: Block, val objective: LinearObjective, val point: Sample)

    private fun improve(split: Partition, width: Int, incumbent: Sample, token: ExecutionControl): Sample? {
        token.charge(4L * width)
        if (token()) return null
        val bools = BooleanArray(boolCount, incumbent::boolValue)
        val ints = LongArray(problem.numIntVars, incumbent::intValue)
        val initialScore = objective.evaluateExact(incumbent)
        var score = initialScore
        val nodes = callerNodes?.trackedChild(nodeAllowance) ?: NodeBudget(nodeAllowance)
        val decisionLedger = callerNodes ?: nodes
        // A joined point still needs space for prepared and original-source validation.
        val searchToken = budget.sliceWithoutStopObservation((token.admission?.quotaAvailable ?: 0L) / 2L) or token
        val probeToken = budget.sliceWithoutStopObservation((searchToken.admission?.quotaAvailable ?: 0L) / 8L) or
            searchToken
        for ((index, factors) in split.blocks.withIndex()) {
            val remaining = split.blocks.size - index
            val probing = improved == 0L
            val childToken = if (probing) probeToken else searchToken
            val decisions = nodes.decisionsLeft() / remaining
            if (decisions <= 0L || childToken()) break
            val block = restrict(factors, split.fixedBools, width, childToken) ?: break
            childToken.charge(6L * (block.bools.size.toLong() + block.ints.size))
            if (childToken() || !budget.payRootConstruction(block.model, childToken)) break
            // Share the initial grant across multiple probes without thinning it over every block.
            val work = remainingSearchWork(childToken, if (probing) minOf(remaining, 3) else remaining)
            if (work <= 0L || childToken()) break
            val objective = localObjective(block, split.fixedBools)
            val seed = Sample(BooleanArray(block.bools.size) { bools[block.bools[it]] },
                LongArray(block.ints.size) { ints[block.ints[it]] })
            val seedScore = objective.evaluateExact(seed)
            val childNodes = nodes.trackedChild(decisions)
            val point = openSearch(block.model, objective, childNodes, childToken, seed).use { search ->
                val child = OpenBlock(block, objective, childNodes, search)
                runBlock(child, work, decisions, childToken, token, decisionLedger)
                child.point
            } ?: continue
            val delta = objective.evaluateExact(point) - seedScore
            completed++
            if (delta >= BigFraction.ZERO) continue
            improved++
            score += delta
            block.bools.forEachIndexed { local, column -> bools[column] = point.boolValue(local) }
            block.ints.forEachIndexed { local, column -> ints[column] = point.intValue(local) }
        }
        if (score >= initialScore || token()) return null
        val point = Sample(bools, ints)
        return point.takeIf { objective.evaluateExact(it) == score }
    }

    private class OpenBlock(
        val block: Block,
        val objective: LinearObjective,
        val nodes: NodeBudget,
        val search: ResumableSearch,
    ) {
        var point: Sample? = null
    }

    private fun coverAndImprove(split: Partition, width: Int, token: ExecutionControl): List<BlockPoint>? {
        token.charge(3L * split.blocks.size)
        if (token()) return null
        val nodes = callerNodes?.trackedChild(nodeAllowance) ?: NodeBudget(nodeAllowance)
        val decisionLedger = callerNodes ?: nodes
        val handles = ArrayList<OpenBlock>(split.blocks.size)
        return SearchInvocationResources().use { resources ->
            for ((index, factors) in split.blocks.withIndex()) {
                val remaining = split.blocks.size - index
                val block = restrict(factors, split.fixedBools, width, token) ?: return null
                val objective = localObjective(block, split.fixedBools)
                val childNodes = nodes.trackedChild()
                token.charge(handles.size.toLong())
                if (token() || !budget.payRootConstruction(block.model, token)) return null
                val work = remainingSearchWork(token, remaining) / 2L
                val decisions = nodes.decisionsLeft() / remaining
                if (work <= 0L || decisions <= 0L || token()) return null
                val search = resources.own(openSearch(block.model, objective, childNodes, token))
                val child = OpenBlock(block, objective, childNodes, search)
                handles.add(child)
                val firstPoint = token or ExecutionControl { child.point != null }
                runBlock(child, work, decisions, firstPoint, token, decisionLedger)
                if (child.point == null) return null
                completed++
            }
            // Leave room for reconstructing and checking the point even if optional improvement stops at its limit.
            val polish = budget.sliceWithoutStopObservation((token.admission?.quotaAvailable ?: 0L) / 2L) or token
            val unfinished = handles.filterNot { it.search.isDone }
            for ((index, child) in unfinished.withIndex()) {
                val remaining = unfinished.size - index
                val work = remainingSearchWork(polish, remaining)
                val decisions = nodes.decisionsLeft() / remaining
                if (work <= 0L || decisions <= 0L || polish()) break
                runBlock(child, work, decisions, polish, token, decisionLedger)
            }
            handles.map { BlockPoint(it.block, it.objective, checkNotNull(it.point)) }
        }
    }

    private fun remainingSearchWork(token: ExecutionControl, remaining: Int): Long =
        (token.admission?.quotaAvailable ?: 0L) / LP_WORK_PER_NODE / remaining

    private fun runBlock(
        child: OpenBlock,
        work: Long,
        decisions: Long,
        stop: ExecutionControl,
        token: ExecutionControl,
        decisionLedger: NodeBudget,
    ) {
        val beforeWork = child.search.work
        val beforeNodes = child.nodes.spent
        val beforeChargedNodes = decisionLedger.spent
        val sliceStop = stop or ExecutionControl { child.nodes.spent - beforeNodes >= decisions }
        try {
            val terminal = child.search.runSlice(sliceStop, Long.MAX_VALUE, work) { child.point = it.sample }
            terminal?.assignment?.let { child.point = it }
        } finally {
            token.charge(saturatedMul((child.search.work - beforeWork).coerceAtLeast(0L), LP_WORK_PER_NODE))
            usedNodes += decisionLedger.spent - beforeChargedNodes
        }
    }

    private fun restrict(factors: IntArrayList, fixedBools: ByteArray, width: Int, token: ExecutionControl): Block? {
        val work = 2L * width + factors.size
        if (!token.fitsPresolveEntry(work)) return null
        token.charge(work)
        if (token()) return null
        val localBools = IntArray(boolCount) { -1 }
        val localInts = IntArray(problem.numIntVars) { -1 }
        val bools = IntArrayList()
        val ints = IntArrayList()
        factors.forEach { index ->
            val factor = problem.factors[index]
            val boolVars = factor.boolVars
            val intVars = factor.intVars
            token.charge(1L + 2L * (boolVars.size.toLong() + intVars.size) + factor.structuralKeyWeight)
            if (token()) return null
            for (column in boolVars) {
                if (localBools[column] >= 0) continue
                localBools[column] = bools.size
                bools.add(column)
            }
            for (column in intVars) {
                if (localInts[column] >= 0) continue
                localInts[column] = ints.size
                ints.add(column)
            }
        }
        val remap = VarRemap(localBools, localInts)
        token.charge(2L * bools.size)
        if (token()) return null
        val pins = buildList {
            bools.forEach { column ->
                val fixed = fixedBools[column]
                if (fixed != UNFIXED) add(Clause(intArrayOf(Lit.make(remap.bool(column), fixed == FIXED_TRUE))))
            }
        }
        val remappedFactors = Array(factors.size) { problem.factors[factors[it]].remap(remap) }
        val model = Problem.of(bools.size, ints.size, Array(ints.size) { problem.rootIntDomain(ints[it]) },
            if (pins.isEmpty()) remappedFactors else remappedFactors + pins, settings = problem.settings,
            semantics = problem.semantics)
        if (token() || !budget.admitsRootConstruction(model, token) || token()) return null
        return Block(model.bake(token), bools.toIntArray(), ints.toIntArray()).takeUnless { token() }
    }

    private fun bestPoint(
        model: BakedProblem,
        objective: LinearObjective,
        remainingBlocks: Int,
        token: ExecutionControl,
    ): Sample? {
        val nodeShare = (nodeAllowance - usedNodes) / remainingBlocks
        if (nodeShare <= 0L || token() || !budget.payRootConstruction(model, token)) return null
        val workShare = remainingSearchWork(token, remainingBlocks)
        if (workShare <= 0L || token()) return null
        val nodes = NodeBudget(nodeShare)
        var best: Sample? = null
        return openSearch(model, objective, nodes, token).use { search ->
            try {
                val terminal = search.runSlice(token, Long.MAX_VALUE, workShare) { best = it.sample }
                terminal?.assignment ?: best
            } finally {
                debitSearch(search.work, nodes.spent, token)
            }
        }
    }

    private fun openSearch(
        model: BakedProblem,
        objective: LinearObjective,
        nodes: NodeBudget,
        token: ExecutionControl,
        initialCandidate: Sample? = null,
    ): ResumableSearch {
        val params = BacktrackParams(randomSeed = seed, nodeBudget = nodes,
            lpPlan = LpPlan(bounding = true, sourcePreparation = lpSourcePreparation), cancellation = token)
        return BacktrackSolver(model, context).resumableWithDeferredPreparation(objective, params, initialCandidate)
    }

    private fun debitSearch(work: Long, nodes: Long, token: ExecutionControl) {
        token.charge(saturatedMul(work, LP_WORK_PER_NODE))
        usedNodes += nodes
        callerNodes?.allowance?.spendWork(nodes)
    }

    private fun checkWorkingPoint(point: Sample, token: ExecutionControl): Boolean {
        var visits: (() -> Long)? = null
        val stop = token or ExecutionControl {
            (visits?.invoke() ?: 0L) >= (token.admission?.quotaAvailable ?: 0L)
        }
        token.charge(problem.numFactors.toLong() + 2L * (boolCount.toLong() + problem.numIntVars))
        if (stop() || !budget.payRootConstruction(problem, token) || stop()) return false
        return FinitePointCheck(problem).check(Candidate(point, objective.evaluateExact(point)), stop,
            assumptions = Assumptions.None,
            onPropagationWork = { visits = it }, onWork = token::charge) is Verification.Accepted && !token()
    }

    companion object {
        fun applicable(problem: BakedProblem): Boolean =
            problem.numBoolVars.toLong() + problem.numIntVars <= Int.MAX_VALUE &&
                problem.numRealVars == 0 && !problem.intBounds.hasOpenSides &&
                problem.factorProjections?.nativePropagation != false &&
                problem.factorProjections?.builtInRelaxation != false

        fun workAllowance(budget: PresolveBudget): Long = minOf(budget.remaining() / 16L, WORK_LIMIT)

        private const val UNFIXED: Byte = 0
        private const val FIXED_TRUE: Byte = 1
        private const val FIXED_FALSE: Byte = -1
        private const val WORK_LIMIT = 40_000L * LP_WORK_PER_NODE
        private const val NODE_LIMIT = 2_000L
    }
}
