package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BooleanSatisfactionRepair
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceRevision
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withStats
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.search.BooleanProofContext
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runAll
import com.eignex.klause.util.suppressing
import com.eignex.klause.util.workScheduled
import com.eignex.util.concurrent.Mutex
import kotlin.uuid.Uuid

@Suppress("TooGenericExceptionCaught") // preserve primary failures while releasing retained worker state
internal class BooleanProofPortfolio private constructor(
    private val problem: BakedProblem,
    private val condition: SourceCondition,
    private val createContext: () -> BooleanProofContext,
    splitVariables: List<Int>,
    parameters: List<BacktrackParams>,
    private val reservations: List<(ExecutionControl, () -> ResumableSolve) -> ResumableSolve>? = null,
    private val probeFirst: Boolean = false,
    private val solvers: List<BacktrackSolver>? = null,
    private val concurrent: Boolean = false,
) : AutoCloseable {
    constructor(
        problem: BakedProblem,
        context: BooleanProofContext,
        splitVariables: List<Int>,
        parameters: List<BacktrackParams>,
        reservations: List<(ExecutionControl, () -> ResumableSolve) -> ResumableSolve>? = null,
        probeFirst: Boolean = false,
        solvers: List<BacktrackSolver>? = null,
        concurrent: Boolean = false,
    ) : this(problem, context.scope.condition, { context }, splitVariables, parameters,
        reservations, probeFirst, solvers, concurrent) {
        require(context.scope.objective == null && context.cutoff == null)
    }

    private val lock = Mutex(concurrent = concurrent)

    private var taskContext: BooleanProofContext? = null
    private val openingTokens = Array(parameters.size) { ExecutionControl.Never }
    private val parameters = parameters.mapIndexed { worker, params ->
        params.withCancellation(object : ExecutionControl() {
            override val workScheduled: Boolean get() = openingTokens[worker].workScheduled()
            override fun isCancelled(): Boolean = openingTokens[worker]()
            override fun deadline() = openingTokens[worker].deadline()
            override val accounting get() = openingTokens[worker].accounting
            override val admission get() = admissionFrom(openingTokens[worker])
        })
    }
    private var scheduler: BooleanProofScheduler? = if (probeFirst) null else board(splitVariables)
    private val probes = arrayOfNulls<BooleanSatisfactionRepair>(parameters.size)
    private val retiredWork = LongArray(parameters.size)
    private val retiredStats = Array(parameters.size) { SolveStats.EMPTY }
    private var probeOwner: Int? = null
    private var terminal = false
    var probeWork: Long = 0L
        private set
    var probeSegments: Int = 0
        private set
    var retainedProbes: Int = 0
        private set
    var partitionLiteral: Int? = null
        private set
    private val handles = arrayOfNulls<Lane>(parameters.size)
    private var closed = false
    val size: Int get() = scheduler?.size ?: 0
    val completed: Int get() = scheduler?.completed ?: 0
    val work: Long get() = this.parameters.indices.sumOf(::workerWork)

    init {
        require(parameters.size in 1..64)
        require(solvers == null || (solvers.size == parameters.size && solvers.all { it.problem === problem }))
        require(reservations == null || reservations.size == parameters.size)
        require(condition.lower.isEmpty() && condition.upper.isEmpty())
        require(condition.bools.keys.all { it in 0 until problem.numBoolVars })
        require(parameters.all {
            it.assumptions.numInts == 0 && it.assumptions.deductions.isEmpty &&
                it.assumptions.bools == condition.bools
        })
    }

    private fun board(splits: List<Int>): BooleanProofScheduler {
        val context = taskContext ?: createContext().also {
            require(it.scope.condition == condition && it.scope.objective == null && it.cutoff == null)
            taskContext = it
        }
        return BooleanProofScheduler(problem, context, splits, parameters, true, solvers, concurrent = concurrent)
    }

    private fun workerWork(worker: Int): Long = lock.withLock {
        retiredWork[worker] + (scheduler?.workerWork(worker) ?: probes[worker]?.work ?: 0L)
    }

    private fun workerStats(worker: Int): SolveStats = lock.withLock {
        retiredStats[worker].mergedWith(scheduler?.workerStats(worker) ?: probes[worker]?.stats ?: SolveStats.EMPTY)
    }

    fun available(worker: Int): Boolean = lock.withLock {
        !closed && !terminal && handles[worker]?.closed != true &&
            (scheduler?.hasTask(worker) ?: (probeOwner == null || probeOwner == worker))
    }

    fun open(worker: Int, cancellation: ExecutionControl): ResumableSolve {
        lock.withLock {
            check(!closed && handles[worker] == null)
            openingTokens[worker] = cancellation
        }
        val open = {
            lock.withLock {
                check(!closed && handles[worker] == null)
                Lane(worker).also { handles[worker] = it }
            }
        }
        return reservations?.get(worker)?.invoke(cancellation, open) ?: open()
    }

    private fun retireProbe(worker: Int) {
        val search = probes[worker] ?: return
        probes[worker] = null
        try {
            search.close()
        } finally {
            retiredWork[worker] += search.work
            retiredStats[worker] = retiredStats[worker].mergedWith(search.stats)
        }
    }

    private inner class Lane(private val worker: Int) : ResumableSolve {
        var closed = false
            private set
        private var done: SolveResult? = null
        override val isDone: Boolean get() = done != null
        override val work: Long get() = workerWork(worker)
        override val stats: SolveStats get() = workerStats(worker)

        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
            done?.let { return it }
            val (board, canRun) = lock.withLock {
                check(!closed && !this@BooleanProofPortfolio.closed) { "search is closed" }
                val active = !closed && !terminal && !this@BooleanProofPortfolio.closed &&
                    (scheduler?.hasTask(worker) ?: (probeOwner == null || probeOwner == worker))
                scheduler to active
            }
            if (global()) return finish(SolveResult.Unknown(TerminationReason.Cancelled, semantics = problem.semantics))
            if (sliceMillis <= 0L || sliceNodes == 0L || !canRun) return null
            if (board == null) return probe(global, sliceMillis, if (sliceNodes < 0L) 5000L else sliceNodes)
            val step = board.runSlice(worker, global, sliceMillis, if (sliceNodes < 0L) 5000L else sliceNodes)
            step.sample?.let { return finish(SolveResult.Sat(it, semantics = problem.semantics)) }
            if (board.nativeCoverageComplete) return finish(SolveResult.Unsat(
                assumptionCore = Assumptions(bools = condition.bools), semantics = problem.semantics,
            ))
            if (step.reason != null && step.reason != TerminationReason.SearchExhausted) return finish(
                SolveResult.Unknown(step.reason, semantics = problem.semantics),
            )
            return null
        }

        private fun probe(global: ExecutionControl, millis: Long, work: Long): SolveResult? {
            val before = workerWork(worker)
            lock.withLock { probeSegments++ }
            return try {
                probeStep(global, millis, work)
            } finally {
                val delta = (workerWork(worker) - before).coerceAtLeast(0L)
                lock.withLock { probeWork += delta }
            }
        }

        private fun probeStep(global: ExecutionControl, millis: Long, work: Long): SolveResult? {
            lock.withLock { if (probeOwner == null) probeOwner = worker }
            val search = lock.withLock { probes[worker] } ?: try {
                val params = parameters[worker].copy(assumptions = Assumptions.None)
                (solvers?.get(worker) ?: BacktrackSolver(problem)).openBooleanProof(params).also {
                    lock.withLock { probes[worker] = it }
                    it.begin(Assumptions(bools = condition.bools), params.maxDecisions,
                        Double.POSITIVE_INFINITY, global)
                }
            } catch (failure: SearchInitializationCancelled) {
                lock.withLock {
                    if (probes[worker] == null) {
                        retiredWork[worker] += failure.work
                        retiredStats[worker] = retiredStats[worker].mergedWith(failure.stats)
                    }
                }
                throw failure
            }
            val step = search.runSlice(global, millis, work)
            step.sample?.let { sample -> return finish(SolveResult.Sat(sample, semantics = problem.semantics)) }
            if (step.reason != null) return finish(
                if (step.reason == TerminationReason.SearchExhausted) SolveResult.Unsat(
                    assumptionCore = Assumptions(bools = condition.bools), semantics = problem.semantics,
                ) else SolveResult.Unknown(step.reason, semantics = problem.semantics),
            )
            if (!global()) search.splitLiteral()?.let { literal ->
                lock.withLock {
                    val replacement = board(listOf(Lit.variable(literal)))
                    try {
                        if (replacement.adopt(worker, search, literal)) retainedProbes++
                    } catch (failure: Throwable) {
                        failure.suppressing { replacement.close() }
                        throw failure
                    }
                    scheduler = replacement
                    partitionLiteral = literal
                    probes[worker] = null
                    probeOwner = null
                }
            }
            return null
        }

        private fun finish(result: SolveResult): SolveResult {
            lock.withLock { if (result is SolveResult.Sat || result is SolveResult.Unsat) terminal = true }
            close()
            return result.withStats(stats).also { done = it }
        }

        override fun close() {
            lock.withLock {
                if (closed) return@withLock
                closed = true
                if (!this@BooleanProofPortfolio.closed) {
                    scheduler?.loseWorker(worker)
                    retireProbe(worker)
                    if (probeOwner == worker) probeOwner = null
                }
            }
        }
    }

    override fun close() {
        var shouldClose = false
        val board = lock.withLock {
            if (!closed) {
                closed = true
                shouldClose = true
                scheduler
            } else null
        }
        if (!shouldClose) return
        runAll({ parameters.indices.runAll { lock.withLock { retireProbe(it) } } }, { board?.close() })
    }

    companion object {
        private inline fun BakedProblem.matchesPreparedModel(model: Problem?, poll: () -> Unit): Boolean =
            model === this || (model != null && model !is BakedProblem && model.numBoolVars == numBoolVars &&
                model.numIntVars == 0 && model.numRealVars == 0 && !model.hasSymmetryBreaking &&
                model.semantics === semantics && model.settings === settings &&
                model.impliedFactorMask === impliedFactorMask &&
                model.numFactors == numFactors && factors.indices.all { index ->
                    if (index and 63 == 0) poll()
                    factors[index] === model.factors[index]
                })

        fun forWorkers(
            workers: List<PortfolioWorker>,
            probeFirst: Boolean = false,
            nativeOnly: Boolean = false,
            cancellation: ExecutionControl = ExecutionControl.Never,
            newIdentity: () -> String = { Uuid.random().toString() },
            concurrent: Boolean = false,
            declined: (String) -> Unit = {},
        ): BooleanProofPortfolio? {
            fun decline(reason: String): BooleanProofPortfolio? {
                declined(reason)
                return null
            }
            if (cancellation()) return decline("source-admission-cancelled")
            if (workers.size != 2 || workers.any {
                    !it.permitsSourceProofs || it.improvementOnly ||
                        it.auxiliaryProof || it.startAfterIncumbent || it.firstWitnessOnly
                })
                return decline("workers-not-two-canonical-complete")
            val recipes = workers.map { it.booleanProofRecipe ?: return decline("builder-ownership-unavailable") }
            val problem = recipes.first().problem
            if (recipes.any {
                    it.problem !== problem || !it.deterministicClauseQuery(nativeOnly) ||
                        !it.matches(recipes.first())
                })
                return decline("worker-model-or-recipe-mismatch")
            if (problem.numBoolVars !in 2..BOOLEAN_PROOF_MAX_VARS || problem.numIntVars != 0 ||
                problem.numRealVars != 0 ||
                problem.hasSymmetryBreaking || problem.rootDeductions is PropagationResult.Unsat
            )
                return decline("model-ineligible")
            for (index in problem.factors.indices) {
                if (index and 63 == 0 && cancellation()) return decline("source-admission-cancelled")
                if (problem.factors[index] !is Clause) return decline("model-ineligible")
            }
            val invocation = workers.first().evidenceInvocation ?: return decline("runtime-invocation-unavailable")
            if (workers.any { worker ->
                    worker.evidenceInvocation?.let(invocation::matches) != true ||
                        worker.evidenceModel?.matches(ModelIdentity.of(problem)) != true
                }) return decline("runtime-invocation-mismatch")
            val plan = invocation.preparedPlan
            val sourceScope = invocation.scope
            if (invocation.hasSourceObjective || invocation.executionObjective != null ||
                sourceScope?.objective != null || invocation.hasUncapturedSourceRestrictions ||
                plan.sourceBoolCount != problem.numBoolVars || plan.sourceIntCount != 0 || plan.sourceRealCount != 0
            ) return decline("source-plan-or-objective-ineligible")
            if (!problem.matchesPreparedModel(plan.model) {
                    if (cancellation()) return decline("source-admission-cancelled")
                }) return decline("source-plan-or-objective-ineligible")
            val condition = invocation.executionCondition
            if (condition != invocation.sourceCondition || condition.lower.isNotEmpty() ||
                condition.upper.isNotEmpty())
                return decline("uncaptured-worker-condition")
            val pins = condition.bools
            val params = recipes.map { recipe ->
                if (recipe.params.assumptions.numInts != 0 || !recipe.params.assumptions.deductions.isEmpty ||
                    recipe.params.assumptions.bools != pins) return decline("worker-assumption-mismatch")
                recipe.conditioned() ?: return decline("conditioned-sharing-unavailable")
            }
            val count = if (probeFirst) 1 else 2
            val splits = ArrayList<Int>(count)
            for (variable in 0 until problem.numBoolVars) {
                if (variable !in pins) splits.add(variable)
                if (splits.size == count) break
            }
            if (splits.size != count) return decline("insufficient-free-booleans")
            val createContext = {
                // Runtime bindings own source identity; fresh board ids prevent cross-invocation leases.
                val identity = newIdentity()
                val scope = sourceScope?.copy(condition = condition) ?: SourceScope(
                    SourceRevision(identity, "klause-ir-clauses-v1"), condition,
                )
                BooleanProofContext(scope, identity + "/identity-bool-v1")
            }
            return BooleanProofPortfolio(problem, condition, createContext,
                splits, params, recipes.map { it.reserve }, probeFirst, recipes.map { it.solver },
                concurrent = concurrent)
        }
    }
}
