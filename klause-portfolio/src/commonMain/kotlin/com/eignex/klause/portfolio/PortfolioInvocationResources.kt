package com.eignex.klause.portfolio

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runAll
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.executionScope

// Resumable handles can outlive a turn. Publish its scope only while the lanes are joined to it.
@InternalKlauseApi
class PortfolioExecution(private val parent: ExecutionScope? = null) {
    var active: ExecutionScope? = null
        private set

    fun run(lanes: Int, action: (Int) -> Unit) {
        fun dispatch(scope: ExecutionScope) {
            check(active == null)
            active = scope
            try {
                scope.forkJoin(lanes, action)
            } finally {
                active = null
            }
        }
        if (parent == null) executionScope(lanes, ::dispatch) else dispatch(parent)
    }
}

@InternalKlauseApi
class PortfolioWorkerSlot(
    val index: Int,
    val baseSeed: Long,
    val cancellation: ExecutionControl,
    val nodeBudget: NodeBudget?,
    private val count: Int,
    completeSlots: Set<Int>,
    private val execution: PortfolioExecution? = null,
) : AutoCloseable {
    val executionScope: ExecutionScope get() = checkNotNull(execution?.active)
    private val complete = completeSlots.toSet()
    val seed: Long get() = baseSeed + index
    private var closed = false
    private val owned = ArrayList<AutoCloseable>()

    fun nativeAllowance(limit: Long): Long = nativeWorkerAllowances(count, limit, complete)[index]
    fun heuristicAllowance(limit: Long): Long = heuristicWorkerAllowances(count, limit, complete)[index]

    fun backtrack(params: BacktrackParams): BacktrackParams = params.copy(randomSeed = seed,
        maxDecisions = nativeAllowance(params.maxDecisions), nodeBudget = nodeBudget)

    fun localSearch(params: LocalSearchParams): LocalSearchParams = params.copy(randomSeed = seed,
        maxFlips = heuristicAllowance(params.maxFlips),
        maxInstructions = params.maxInstructions?.let(::heuristicAllowance), nodeBudget = nodeBudget)

    fun <T : AutoCloseable> own(resource: T): T {
        check(!closed) { "portfolio worker slot is closed" }
        owned.add(resource)
        return resource
    }

    override fun close() {
        if (closed) return
        closed = true
        runAll({ owned.asReversed().runAll { it.close() } }, owned::clear)
    }
}

@InternalKlauseApi
class PortfolioInvocationResources(
    count: Int,
    parallelism: Int,
    seed: Long,
    cancellation: ExecutionControl,
    nodeBudget: NodeBudget?,
    completeSlots: Set<Int> = emptySet(),
    val execution: PortfolioExecution = PortfolioExecution(),
) : AutoCloseable {
    init {
        require(count > 0 && parallelism > 0)
    }
    val lanes: Int = minOf(count, parallelism)
    private val workerSlots: List<PortfolioWorkerSlot> = List(count) { index ->
        PortfolioWorkerSlot(index, seed, cancellation, nodeBudget, count, completeSlots, execution)
    }

    val slots: List<PortfolioWorkerSlot> get() = workerSlots.toList()

    override fun close() = workerSlots.asReversed().runAll { it.close() }
}

internal fun nativeWorkerAllowances(count: Int, limit: Long, complete: Set<Int>): LongArray {
    require(count > 0 && limit >= 0 && complete.all { it in 0 until count })
    if (limit == Long.MAX_VALUE) return LongArray(count) { Long.MAX_VALUE }
    val result = LongArray(count)
    val completeSlots = (0 until count).filter { it in complete }
    val heuristicSlots = (0 until count).filter { it !in complete }
    val completeAllowance = when {
        completeSlots.isEmpty() -> 0L
        heuristicSlots.isEmpty() -> limit
        else -> limit / 4 * 3 + limit % 4 * 3 / 4
    }
    allocateNativeAllowance(completeAllowance, completeSlots, result)
    allocateNativeAllowance(limit - completeAllowance, heuristicSlots, result)
    return result
}

internal fun heuristicWorkerAllowances(count: Int, limit: Long, complete: Set<Int>): LongArray {
    require(count > 0 && limit >= 0 && complete.all { it in 0 until count })
    return LongArray(count).also {
        allocateNativeAllowance(limit, (0 until count).filter { it !in complete }, it)
    }
}

private fun allocateNativeAllowance(amount: Long, indexes: List<Int>, result: LongArray) {
    for ((position, index) in indexes.withIndex()) {
        result[index] = if (amount == Long.MAX_VALUE) Long.MAX_VALUE else
            amount / indexes.size + if (position < amount % indexes.size) 1L else 0L
    }
}
