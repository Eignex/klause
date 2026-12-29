package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.meta.alns.NeighborhoodAllowance
import com.eignex.klause.meta.alns.NeighborhoodAlns
<<<<<<< HEAD
import com.eignex.klause.portfolio.LocalSearchArm
=======
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodRepair
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.meta.alns.alnsNativeWork
>>>>>>> origin/main
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.labelPrefix
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runAll
import com.eignex.util.numbers.BigFraction
import kotlin.random.Random

// One neighborhood repair. It keeps its open search between turns until it is closed.
internal interface QuadraticRepair : AutoCloseable {
    // Pauses once `turn` fires or `work` units are spent.
    fun advance(turn: ExecutionControl, work: Long): NeighborhoodResult
}

// Runs one exact quadratic objective to an end or by portfolio slice, as a complete traversal or as neighborhoods
// around the incumbent. The subclass owns the source: its traversal, its branch completion and its neighborhoods.
internal abstract class QuadraticWorker(
    private val label: String,
    statsBackend: String,
    private val plan: PreparedSourcePlan,
    protected val objective: QuadraticObjectiveSpec,
    protected val sense: ObjectiveSense,
    limitSense: ObjectiveSense,
    gapTolerance: OptimalityTolerance?,
    private val controls: PolynomialTheoryParams,
    protected val native: QuadraticNativeScope,
    private val engine: FiniteEngine,
) : AutoCloseable {
    private val identity = ModelIdentity.of(plan.originalSource, objective)
    protected val assumptions = quadraticAssumptions(controls, engine)
    protected val scope = plan.quadraticEngineInvocation(objective, sense, assumptions)
    protected val sink = SolveStatsSink(statsBackend).also { it.start() }
    private var neighborhood: NeighborhoodAlns? = null
    private var localSearch: InstructionSlicedSearch? = null
<<<<<<< HEAD
    private var localSearchArm: LocalSearchArm? = null
=======
    private var repair: QuadraticRepair? = null

    // The incumbent the latest repair started from, and the best point that repair has found.
    protected var repairStart: QuadraticIncumbent? = null
        private set
    protected var repairPoint: QuadraticIncumbent? = null
>>>>>>> origin/main
    private val runtime = QuadraticWorkerRuntime(native, sense, { stats }, ::partial) {
        runAll(
            { traversal?.close() }, ::closeRepair, { neighborhood?.close() }, { localSearch?.close() }, sink::stop,
        )
    }
    protected val ledger = QuadraticIncumbentLedger(
        identity, scope, sense, limitSense, gapTolerance, controls.strategy, engine, native, runtime, sink,
        { stats }, { algebraic },
    )
    protected var terminal: QuadraticOptimizationResult? by runtime::terminal
    var readIncumbent: () -> QuadraticIncumbent? = { null }
    var onAccepted: ((QuadraticIncumbent) -> Unit)? by ledger::onAccepted
    private val stats: SolveStats get() =
        (neighborhood?.stats ?: localSearch?.stats)?.let { sink.snapshot().mergedWith(it) } ?: sink.snapshot()

    protected abstract val algebraic: AlgebraicArithmetic
    protected abstract val traversal: AutoCloseable?

    // Work spent by the complete traversal and its preparation.
    protected abstract fun countedWork(): Long

    // Prepares the source, or returns false when its assumptions leave nothing to run.
    protected abstract fun ready(): Boolean

    protected abstract fun complete(): QuadraticOptimizationResult

    protected abstract fun advanceComplete(global: ExecutionControl, millis: Long, work: Long)

    protected abstract fun openNeighborhood(): NeighborhoodAlns

    // Opens the repair of `neighborhood`, or returns null when the neighborhood contradicts the assumptions.
    protected abstract fun openRepair(neighborhood: NeighborhoodCondition, stop: ExecutionControl): QuadraticRepair?

    protected abstract fun openLocalSearch(lsArm: LocalSearchArm? = null): InstructionSlicedSearch

    protected abstract fun neighborhoodStop(): ExecutionControl

    fun execute(): QuadraticOptimizationResult = runtime.execute {
        if (!ready()) partial() else when (engine) {
            FiniteEngine.LOCAL_SEARCH -> {
                retainedLocalSearch().runSlice(
                    SliceAllowance(neighborhoodStop(), Long.MAX_VALUE, -1L, Long.MAX_VALUE),
                ) { }
                partial()
            }
            FiniteEngine.ALNS -> {
                retainedNeighborhood().advance(neighborhoodStop(), Long.MAX_VALUE)
                partial()
            }
            FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> complete()
        }
    }

    fun worker(
        strategy: ExecutionStrategy,
        prepared: PreparedSourcePlan = plan,
        armId: Int = strategy.arm,
        labelOverride: String? = null,
        lsArm: LocalSearchArm? = null,
    ): PortfolioWorker {
        val complete = strategy == ExecutionStrategy.COMPLETE
        localSearchArm = lsArm
        return PortfolioWorker.ofMinimize(labelOverride ?: "${strategy.labelPrefix}+$label", armId,
            countsInstructions = !complete,
            resumable = {
                when (strategy) {
                    ExecutionStrategy.COMPLETE -> runtime.completeHandle(::countedWork, ::advanceComplete)
                    ExecutionStrategy.LOCAL_SEARCH -> runtime.localSearchHandle(
                        controls.strategy.localSearch.cancellation, { localSearch }, ::retainedLocalSearch,
                    )
                    ExecutionStrategy.ALNS -> runtime.neighborhoodHandle(
                        controls.strategy.localSearch.cancellation, { neighborhood }, ::retainedNeighborhood,
                    )
                    ExecutionStrategy.MIXED -> error("mixed execution requires the shared invocation")
                }
            }) { _, _, _, _ -> error("quadratic search runs by slice") }
            .bindSource(SourceWorkerBinding(identity, provesResults = complete, preparedPlan = prepared,
                quadraticInvocation = scope))
    }

    override fun close() = runtime.close()

    protected fun repairingNeighborhood(
        seed: Long,
        allowance: NeighborhoodAllowance,
        coordinateCount: Int,
        releaseFirst: Boolean = false,
        releaseProposal: (Set<Int>, BigFraction, Random) -> NeighborhoodCondition,
    ): NeighborhoodAlns = NeighborhoodAlns(
        boolCount = 0,
        centers = emptyList(),
        repair = NeighborhoodRepair { _, _ -> error("a quadratic repair requires a live work grant") },
        seed = seed,
        allowance = allowance,
        nativeWork = { native.work },
        coordinateCount = coordinateCount,
        releaseProposal = releaseProposal,
        releaseFirst = releaseFirst,
        acceptWitness = {
            ledger.accept(requireNotNull(repairPoint), heuristic = true)
            ledger.incumbent !== repairStart
        },
        repairWithinWork = ::advanceRepair,
        finishesStartedRepairs = true,
        statsBackend = "quadratic-alns",
    )

    // Goes on with the paused repair, or opens the one of `condition`. At least one unit of work is granted, so that
    // turns shorter than one step of arithmetic still finish a repair.
    private fun advanceRepair(
        condition: NeighborhoodCondition,
        turn: ExecutionControl,
        remainingWork: () -> Long,
    ): NeighborhoodResult {
        var paused = false
        try {
            val current = repair ?: startRepair(condition) ?: return NeighborhoodResult.Refuted
            val result = current.advance(turn, alnsNativeWork(remainingWork()).coerceAtLeast(1L))
            paused = result == NeighborhoodResult.Paused
            return result
        } finally {
            if (!paused) closeRepair()
        }
    }

    private fun startRepair(condition: NeighborhoodCondition): QuadraticRepair? {
        repairStart = ledger.incumbent
        repairPoint = null
        return openRepair(condition, runtime.lifetime(neighborhoodStop())).also { repair = it }
    }

    private fun closeRepair() {
        val current = repair
        repair = null
        current?.close()
    }

    protected fun partial(): QuadraticOptimizationResult = ledger.partial()

    private fun retainedNeighborhood(): NeighborhoodAlns =
        neighborhood ?: openNeighborhood().also { neighborhood = it }

    private fun retainedLocalSearch(): InstructionSlicedSearch =
        localSearch ?: openLocalSearch(localSearchArm).also { localSearch = it }
}
