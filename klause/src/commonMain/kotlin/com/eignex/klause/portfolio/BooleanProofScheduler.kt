package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BooleanSatisfactionRepair
import com.eignex.klause.engine.RepairSearch
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.ConditionedClauseExchange
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.BooleanProofContext
import com.eignex.klause.solver.search.BooleanProofTasks
import com.eignex.klause.solver.search.BooleanTaskCheck
import com.eignex.klause.solver.search.BooleanTaskLease
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runAll
import com.eignex.klause.util.suppressing
import com.eignex.util.concurrent.Mutex

internal data class BooleanProofStep(
    val task: Int?,
    val sample: Sample? = null,
    val reason: TerminationReason? = null,
)

@Suppress("TooGenericExceptionCaught") // retire every owned handle while preserving primary engine failures
internal class BooleanProofScheduler(
    private val problem: BakedProblem,
    context: BooleanProofContext,
    splitVariables: List<Int>,
    parameters: List<BacktrackParams>,
    private val satisfactionQueries: Boolean = false,
    private val solvers: List<BacktrackSolver>? = null,
    concurrent: Boolean = false,
) : AutoCloseable {
    private val lock = Mutex(concurrent = concurrent)
    private class Worker {
        var search: RepairSearch? = null
        var lease: BooleanTaskLease? = null
        var retiredWork = 0L
        var retiredStats = SolveStats.EMPTY
    }

    private val parameters = parameters.toList()
    private val sourceRevision = context.scope.revision
    private val sourceMapping = context.mapping
    private val splitVariablesForValidation = splitVariables.toSet()
    private val tasks = BooleanProofTasks(context, splitVariables)
    private val workers = parameters.map { Worker() }
    private val objective = LinearObjective(boolWeights = LongArray(problem.numBoolVars))
    private var closed = false
    private var witness: Sample? = null
    var chargedWork: Long = 0L
        private set

    val context: BooleanProofContext get() = lock.withLock { tasks.context }
    val nativeCoverageComplete: Boolean get() = lock.withLock { tasks.nativeCoverageComplete }
    val pending: Int get() = lock.withLock { tasks.pending }
    val completed: Int get() = lock.withLock { tasks.closed }
    val size: Int get() = lock.withLock { tasks.size }
    val work: Long get() = lock.withLock { workers.sumOf { it.retiredWork + (it.search?.work ?: 0L) } }
    val stats: SolveStats get() = lock.withLock {
        workers.fold(SolveStats.EMPTY) { result, worker ->
            result.mergedWith(worker.retiredStats).mergedWith(worker.search?.stats ?: SolveStats.EMPTY)
        }
    }

    init {
        require(parameters.size in 1..64)
        require(solvers == null || (solvers.size == parameters.size && solvers.all { it.problem === problem }))
        require(problem.numBoolVars in 1..BOOLEAN_PROOF_MAX_VARS && problem.numIntVars == 0 && problem.numRealVars == 0)
        require(problem.factors.all { it is Clause } && !problem.hasSymmetryBreaking)
        require(splitVariables.all { it in 0 until problem.numBoolVars })
        validate(context)
        for (params in parameters) {
            require(params.assumptions.bools == context.scope.condition.bools && params.assumptions.numInts == 0 &&
                params.assumptions.deductions.isEmpty)
            require(params.componentFactory == null && params.objectiveBoundSupplier == null &&
                params.sharedIncumbents == null && params.objectiveLowerBoundSupplier == null &&
                params.globalVarLowerSupplier == null && params.globalVarUpperSupplier == null &&
                params.toleranceCheck == null &&
                params.cutExchange == null &&
                (params.clauseExchange == null || params.clauseExchange is ConditionedClauseExchange) &&
                params.improvedSolutionSink == null && params.pooledIncumbents == null)
        }
    }

    // Shared board transitions serialize under `lock`; per-worker slice search executes outside the lock.
    fun runSlice(worker: Int, cancellation: ExecutionControl, millis: Long, offeredWork: Long): BooleanProofStep {
        require(worker in workers.indices && offeredWork > 0L && millis > 0L)
        val slot = workers[worker]
        val lease = acquireLease(worker, slot, cancellation) ?: return earlyStep(cancellation)
        try {
            val search = prepareSearch(worker, slot, lease, cancellation)
            val result = search.runSlice(cancellation, millis, offeredWork)
            return settleStep(slot, lease, result.sample, result.reason)
        } catch (failure: Throwable) {
            releaseFailedSlice(worker, slot, lease, failure)
            throw failure
        }
    }

    private fun acquireLease(worker: Int, slot: Worker, cancellation: ExecutionControl): BooleanTaskLease? =
        lock.withLock {
            check(!closed)
            if (witness != null || cancellation()) return@withLock null
            slot.lease ?: tasks.acquire(worker)?.also { slot.lease = it }
        }

    private fun earlyStep(cancellation: ExecutionControl): BooleanProofStep = lock.withLock {
        val found = witness
        when {
            found != null -> BooleanProofStep(null, sample = found)
            cancellation() -> BooleanProofStep(null, reason = TerminationReason.Cancelled)
            else -> BooleanProofStep(null)
        }
    }

    private fun prepareSearch(
        worker: Int,
        slot: Worker,
        lease: BooleanTaskLease,
        cancellation: ExecutionControl,
    ): RepairSearch {
        val search = slot.search ?: run {
            val solver = solvers?.get(worker) ?: BacktrackSolver(problem)
            val params = parameters[worker].copy(assumptions = Assumptions.None)
            (if (satisfactionQueries) solver.openBooleanProof(params) else solver.openRepair(objective, params))
                .also { slot.search = it }
        }
        if (started[worker] !== lease) {
            search.begin(assumptions(lease), parameters[worker].maxDecisions, Double.POSITIVE_INFINITY, cancellation)
            started[worker] = lease
        }
        return search
    }

    private fun settleStep(
        slot: Worker,
        lease: BooleanTaskLease,
        sample: Sample?,
        reason: TerminationReason?,
    ): BooleanProofStep {
        // The task search propagated its lease pins; its model needs no second derivation.
        if (sample != null) {
            lock.withLock {
                if (witness == null) witness = sample
                tasks.release(lease)
                slot.lease = null
            }
            return BooleanProofStep(lease.task, sample, reason)
        }
        if (reason != null) {
            lock.withLock {
                tasks.complete(lease) {
                    if (reason == TerminationReason.SearchExhausted) BooleanTaskCheck.NativeRefutation
                    else BooleanTaskCheck.Unresolved
                }
                slot.lease = null
            }
        }
        return BooleanProofStep(lease.task, reason = reason)
    }

    private fun releaseFailedSlice(worker: Int, slot: Worker, lease: BooleanTaskLease, failure: Throwable) {
        lock.withLock {
            if (slot.search == null && failure is SearchInitializationCancelled) {
                slot.retiredWork += failure.work
                slot.retiredStats = slot.retiredStats.mergedWith(failure.stats)
            }
            tasks.release(lease)
            slot.lease = null
            retire(worker, failure)
        }
    }

    fun run(
        cancellation: ExecutionControl,
        workLimit: Long,
        baseSliceWork: Long = 5000L,
        maxSliceWork: Long = 150000L,
    ): SolveResult {
        check(!closed)
        require(workLimit >= 0L && baseSliceWork > 0L && maxSliceWork >= baseSliceWork)
        witness?.let { return SolveResult.Sat(it, stats = stats) }
        val stopped = BooleanArray(workers.size)
        var allowance = baseSliceWork
        var cursor = 0
        while (!cancellation() && chargedWork < workLimit && !nativeCoverageComplete) {
            if (workers.indices.none { !stopped[it] && (workers[it].lease != null || pending > 0) }) break
            val worker = cursor
            cursor = (cursor + 1) % workers.size
            if (stopped[worker] || (workers[worker].lease == null && pending == 0)) continue
            val offered = minOf(allowance, workLimit - chargedWork)
            val before = work
            val step = try {
                runSlice(worker, cancellation, Long.MAX_VALUE, offered)
            } finally {
                val spent = (work - before).coerceAtLeast(0L)
                val debit = if (spent == 0L) offered else spent
                chargedWork = if (debit > Long.MAX_VALUE - chargedWork) Long.MAX_VALUE else chargedWork + debit
            }
            if (step.sample != null) return SolveResult.Sat(step.sample, stats = stats)
            if (step.reason != null && step.reason != TerminationReason.SearchExhausted) stopped[worker] = true
            allowance = (allowance.toDouble() * 1.5).toLong().coerceIn(baseSliceWork, maxSliceWork)
        }
        return if (nativeCoverageComplete) SolveResult.Unsat(
            stats = stats, assumptionCore = Assumptions(bools = context.scope.condition.bools),
            semantics = problem.semantics,
        ) else SolveResult.Unknown(
            if (cancellation()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
            stats = stats, semantics = problem.semantics,
        )
    }

    internal fun adopt(worker: Int, search: BooleanSatisfactionRepair, literal: Int): Boolean = lock.withLock {
        check(!closed && satisfactionQueries)
        require(worker in workers.indices && workers[worker].search == null && workers[worker].lease == null)
        require(splitVariablesForValidation == setOf(Lit.variable(literal)))
        require(search.matches(problem, parameters[worker].copy(assumptions = Assumptions.None)))
        require(search.matchesCondition(Assumptions(bools = context.scope.condition.bools)))
        require(search.splitLiteral() == literal)
        val lease = checkNotNull(tasks.acquire(worker, if (Lit.isPositive(literal)) 1 else 0))
        val retained = try {
            search.retainPartition(literal)
        } catch (failure: Throwable) {
            tasks.release(lease)
            throw failure
        }
        workers[worker].search = search
        workers[worker].lease = lease
        if (retained) started[worker] = lease
        retained
    }

    internal fun hasTask(worker: Int): Boolean = lock.withLock { workers[worker].lease != null || tasks.pending > 0 }

    internal fun workerWork(worker: Int): Long = lock.withLock {
        workers[worker].let { it.retiredWork + (it.search?.work ?: 0L) }
    }

    internal fun workerStats(worker: Int): SolveStats = lock.withLock {
        workers[worker].let { it.retiredStats.mergedWith(it.search?.stats ?: SolveStats.EMPTY) }
    }

    private val started = arrayOfNulls<BooleanTaskLease>(parameters.size)

    fun loseWorker(worker: Int) = lock.withLock {
        check(!closed)
        require(worker in workers.indices)
        tasks.loseWorker(worker)
        workers[worker].lease = null
        retire(worker)
    }

    fun replaceContext(replacement: BooleanProofContext) = lock.withLock {
        check(!closed)
        validate(replacement)
        // Private learned state and permanent cutoffs belong to the preceding authority.
        for (worker in workers.indices) {
            tasks.loseWorker(worker)
            workers[worker].lease = null
            retire(worker)
        }
        tasks.replaceContext(replacement)
        witness = null
    }

    private fun validate(value: BooleanProofContext) {
        require(value.scope.condition.bools.keys.none { id ->
            id in splitVariablesForValidation
        })
        require(value.scope.revision == sourceRevision && value.mapping == sourceMapping) {
            "a changed source or mapping requires a fresh scheduler"
        }
        require(value.scope.objective == null && value.cutoff == null) { "objective tasks are unavailable" }
        val condition = value.scope.condition
        require(condition.lower.isEmpty() && condition.upper.isEmpty())
        require(condition.bools.keys.all { it in 0 until problem.numBoolVars })
    }

    private fun assumptions(lease: BooleanTaskLease): Assumptions = Assumptions(
        bools = lease.context.scope.condition.bools + lease.cube.literals.associate {
            Lit.variable(it) to Lit.isPositive(it)
        },
    )

    private fun retire(worker: Int, primary: Throwable? = null) {
        val slot = workers[worker]
        val search = slot.search ?: return
        slot.search = null
        started[worker] = null
        try {
            primary.suppressing { search.close() }
        } finally {
            slot.retiredWork += search.work
            slot.retiredStats = slot.retiredStats.mergedWith(search.stats)
        }
    }

    override fun close() {
        lock.withLock {
            if (closed) return@withLock
            closed = true
            tasks.cancel()
            workers.indices.runAll { worker ->
                try {
                    retire(worker)
                } finally {
                    workers[worker].lease = null
                }
            }
        }
    }
}
