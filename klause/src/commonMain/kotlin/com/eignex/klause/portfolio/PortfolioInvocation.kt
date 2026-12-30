package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.ResumableHandle
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.withStats
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.stats.ProblemClass
import com.eignex.klause.stats.ProblemProfile
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.klause.util.runAll
import com.eignex.klause.util.suppressing
import com.eignex.klause.util.workScheduled
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal data class PortfolioInvocationControls(
    val parallelism: Int = 1,
    val seed: Long = 0,
    val workerSeed: Long = seed,
    val cancellation: ExecutionControl = ExecutionControl.Never,
    val nodeBudget: NodeBudget? = null,
    val baseSliceWork: Long = 5_000,
    val maxSliceWork: Long = DEFAULT_MAX_SLICE_WORK,
    val explicitMaxSliceWork: Boolean = maxSliceWork != DEFAULT_MAX_SLICE_WORK,
    val sliceGrowth: Double = 1.5,
    val baseSliceMillis: Long = 2_000,
    val maxSliceMillis: Long = 60_000,
    val probeSliceMillis: Long = DEFAULT_PROBE_SLICE_MILLIS,
    val probeSliceWork: Long = baseSliceWork,
    val reseedStaleThreshold: Int = DEFAULT_RESEED_STALE_THRESHOLD,
    val phaseRetention: Double = Portfolio.DEFAULT_PHASE_RETENTION,
    val diagnostics: PortfolioDiagnostics? = null,
    val onProgress: ((PortfolioEvent) -> Unit)? = null,
    val booleanProofTasks: Boolean? = false,
    val reproducible: Boolean = false,
    val executionScope: ExecutionScope? = null,
)

// Reserves `share` of the schedule for the backtrack arms of the engines, which divide it evenly.
internal fun completeShares(workers: List<PortfolioWorker>, share: Double): DoubleArray {
    val complete = workers.indices.filter {
        workers[it].family == ArmFamily.Backtrack && !workers[it].leads && !workers[it].standbyForLp
    }
    if (complete.isEmpty() || share <= 0.0) return doubleArrayOf()
    return DoubleArray(workers.size) { if (it in complete) share / complete.size else 0.0 }
}

// Gives the leading complete proof arm extra initial probe weight so fast exact solves finish before heuristic arms
// materialize on a single lane.
internal fun leadingCompleteProbeWeights(workers: List<PortfolioWorker>): IntArray {
    val initial = workers.indices.filter {
        !workers[it].startAfterIncumbent && !workers[it].improvementOnly && !workers[it].auxiliaryProof &&
            !workers[it].leads && !workers[it].standbyForLp
    }
    val leader = initial.firstOrNull {
        workers[it].family == ArmFamily.Backtrack && workers[it].permitsSourceProofs
    } ?: return intArrayOf()
    return IntArray(workers.size) { if (it == leader) (initial.size - 1).coerceAtLeast(1) else 1 }
}

// Shared policy for non-finite mixed portfolios: applies the model's `ProblemProfile` prior, reserves the
// complete-search floor when a complete arm is seated, and optionally lets complete search lead the probe round.
internal fun routePortfolioPolicy(
    workers: List<PortfolioWorker>,
    profile: ProblemProfile,
    completeShare: Double = ROUTE_COMPLETE_SHARE,
    leadWithComplete: Boolean = false,
): PortfolioInvocationPolicy = PortfolioInvocationPolicy(
    profile = profile,
    shares = completeShares(workers, completeShare),
    probeWeights = if (leadWithComplete) leadingCompleteProbeWeights(workers) else intArrayOf(),
)

internal class PortfolioInvocationPolicy(
    val profile: ProblemProfile? = null,
    shares: DoubleArray = doubleArrayOf(),
    preIncumbentShares: DoubleArray = doubleArrayOf(),
    val reserveBeforeIncumbentOnly: Boolean = false,
    probes: Set<Int> = emptySet(),
    probeWeights: IntArray = intArrayOf(),
    val onProgress: ((PortfolioEvent) -> Unit)? = null,
) {
    private val minimumShares = shares.copyOf()
    private val initialShares = preIncumbentShares.copyOf()
    private val improvingProbes = probes.toSet()
    private val initialWeights = probeWeights.copyOf()
    val shares: DoubleArray get() = minimumShares.copyOf()
    val preIncumbentShares: DoubleArray get() = initialShares.copyOf()
    val probes: Set<Int> get() = improvingProbes.toSet()
    val probeWeights: IntArray get() = initialWeights.copyOf()
}

@Suppress("TooGenericExceptionCaught") // construction failure closes every allocated worker and source service
internal class PortfolioInvocation(
    val preparedPlan: PreparedSourcePlan,
    factories: List<PortfolioArmFactory>,
    private val controls: PortfolioInvocationControls,
    evidence: PortfolioEvidence,
    objective: LinearObjective? = null,
    onFault: ((ArmFault) -> Unit)? = null,
    private val optimizationIncumbents: PortfolioIncumbents<BigFraction>? = null,
    preparationStages: Map<String, Long> = emptyMap(),
    private val objectiveBound: (() -> SourceEvidence?)? = null,
    policy: (List<PortfolioWorker>) -> PortfolioInvocationPolicy = { PortfolioInvocationPolicy() },
) : PortfolioExecutor {
    private val factories = factories.toList()
    private val primaryFactories = this.factories.filter { it.descriptor?.standbyForLp != true }
    private val standbyFactories = this.factories.filter { it.descriptor?.standbyForLp == true }
    private val preparationStages = preparationStages.toMap()
    private val started = TimeSource.Monotonic.markNow()

    init {
        require(factories.isNotEmpty()) { "portfolio invocation requires admitted arm factories" }
        require(primaryFactories.isNotEmpty()) { "portfolio invocation requires non-standby arm factories" }
    }

    private val primarySlotCount = maxOf(primaryFactories.size, controls.parallelism)
    private val totalSlotCount = primarySlotCount + standbyFactories.size

    private fun factoryFor(slotIndex: Int): PortfolioArmFactory = if (slotIndex < primarySlotCount) {
        primaryFactories[slotIndex % primaryFactories.size]
    } else {
        standbyFactories[slotIndex - primarySlotCount]
    }

    val resources = PortfolioInvocationResources(
        totalSlotCount, controls.parallelism,
        controls.workerSeed, controls.cancellation, controls.nodeBudget,
        (0 until totalSlotCount).filter { factoryFor(it).family == ArmFamily.Backtrack }.toSet(),
        PortfolioExecution(controls.executionScope),
    )
    private val workers = ArrayList<PortfolioWorker>()
    private val portfolio: Portfolio = try {
        for (slot in resources.slots) {
            val factory = factoryFor(slot.index)
            val descriptor = factory.descriptor
            fun materialized(): PortfolioWorker {
                val construction = TimeSource.Monotonic.markNow()
                return factory.materialize(preparedPlan, slot).also {
                    it.constructionNanos = construction.elapsedNow().inWholeNanoseconds
                    it.createdNanos = started.elapsedNow().inWholeNanoseconds
                }
            }
            val worker = if (descriptor != null &&
                (resources.lanes == 1 || descriptor.deferParallelMaterialization)
            ) {
                // Defer engine construction until a lane actually claims the seat on single-core runs or when the
                // factory explicitly opts into concurrent lazy materialization (such as deferred heuristic hints
                // and standby seats), keeping other parallel route factories serialized on the coordinator thread.
                PortfolioWorker.lazy(descriptor, concurrent = resources.lanes > 1) {
                    materialized().also(::requireBound)
                }.also { factory.bind(it, preparedPlan) }
            } else {
                materialized()
            }
            workers += worker
            requireBound(worker)
        }
        val selected = policy(workers.toList())
        Portfolio.thompson(
            workers, lanes = resources.lanes, seed = controls.seed,
            baseSliceWork = controls.baseSliceWork, maxSliceWork = controls.maxSliceWork,
            sliceGrowth = controls.sliceGrowth,
            baseSliceMillis = controls.baseSliceMillis, maxSliceMillis = controls.maxSliceMillis,
            probeSliceMillis = controls.probeSliceMillis,
            reseedStaleThreshold = controls.reseedStaleThreshold, phaseRetention = controls.phaseRetention,
            profile = selected.profile, minShares = selected.shares, onFault = onFault,
            diagnostics = controls.diagnostics,
            onProgress = selected.onProgress?.let { observer ->
                { event: PortfolioEvent ->
                    observer(event)
                    controls.onProgress?.invoke(event)
                }
            } ?: controls.onProgress,
        ).also {
            it.probeSliceWork = controls.probeSliceWork
            it.explicitMaxSliceWork = controls.explicitMaxSliceWork ||
                controls.maxSliceWork != DEFAULT_MAX_SLICE_WORK
            it.reproducible = controls.reproducible || controls.cancellation.workScheduled()
            it.workerExitReporting = controls.onProgress != null
            it.invocationStarted = started
            it.nodeBudget = controls.nodeBudget
            it.execution = resources.execution
            it.exactLinearObjective = objective
            it.evidenceVerification = evidence
            it.reserveBeforeIncumbentOnly = selected.reserveBeforeIncumbentOnly
            it.preIncumbentShares = selected.preIncumbentShares
            it.incumbentProbeArms = selected.probes
            it.initialProbeWeights = selected.probeWeights
            val automatic = controls.booleanProofTasks == null && objective == null &&
                selected.profile?.let { profile ->
                    profile.problemClass == ProblemClass.Sat && !profile.optimizing
                } == true
            it.disjointBooleanProof = controls.booleanProofTasks == true || automatic
            it.disjointBooleanProbe = it.disjointBooleanProof
            it.automaticBooleanProof = automatic
        }
    } catch (failure: Throwable) {
        for (worker in workers.asReversed()) failure.suppressing { worker.close() }
        failure.suppressing { resources.close() }
        throw failure
    }
    private var closed = false

    val nativeObjectiveBound: SourceEvidence? get() = objectiveBound?.invoke()

    val completeSearchAdmitted: Boolean
        get() = workers.any {
            it.family == ArmFamily.Backtrack && !it.improvementOnly && !it.auxiliaryProof &&
                !it.standbyForLp && it.permitsSourceProofs
        }

    private fun requireBound(worker: PortfolioWorker) =
        require(worker.sourceBinding?.preparedPlan === preparedPlan) {
            "source portfolio requires a complete worker binding"
        }

    private fun stopWith(cancellation: ExecutionControl): ExecutionControl {
        check(!closed) { "portfolio invocation is closed" }
        return controls.cancellation.includingStop(cancellation)
    }

    private fun withPreparationStats(stats: SolveStats): SolveStats {
        if (preparationStages.isEmpty()) return stats
        val stages = stats.smt.completeSearchStages.orEmpty().toMutableMap()
        for ((key, value) in preparationStages) stages[key] = (stages[key] ?: 0L) + value
        return stats.copy(smt = stats.smt.copy(completeSearchStages = stages))
    }

    override fun solve(cancellation: ExecutionControl): SolveResult =
        withPreparationStats(portfolio.solve(stopWith(cancellation)))

    override fun minimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
    ): MinimizeResult {
        val incumbents = optimizationIncumbents
            ?: return withPreparationStats(portfolio.minimize(stopWith(cancellation), onImprovement))
        return minimize(cancellation, onImprovement, incumbents)
    }

    fun <V> minimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)?,
        incumbents: PortfolioIncumbents<V>,
        terminalCheck: PortfolioTerminalCheck? = null,
        onAccepted: ((VerifiedIncumbent<Sample, V>) -> Unit)? = null,
    ): MinimizeResult = withPreparationStats(
        portfolio.minimize(stopWith(cancellation), onImprovement, incumbents, terminalCheck, onAccepted),
    )

    private fun withPreparationStats(result: SolveResult): SolveResult =
        if (preparationStages.isEmpty()) result else result.withStats(withPreparationStats(result.stats))

    private fun withPreparationStats(result: MinimizeResult): MinimizeResult =
        if (preparationStages.isEmpty()) result else result.withStats(withPreparationStats(result.stats))

    internal fun openSolve(cancellation: ExecutionControl): PortfolioSolveHandle {
        val inner = portfolio.openSolve(stopWith(cancellation))
        return object : PortfolioSolveHandle {
            override val isDone: Boolean get() = inner.isDone
            override val stats: SolveStats get() = withPreparationStats(inner.stats)
            override val work: Long get() = inner.work
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
                inner.runSlice(global, sliceMillis, sliceNodes)?.let(::withPreparationStats)
            override fun finish(): SolveResult = withPreparationStats(inner.finish())
            override fun close() = inner.close()
        }
    }

    internal fun openMinimize(
        cancellation: ExecutionControl,
        onImprovement: ((AttributedImprovement) -> Unit)? = null,
    ): PortfolioMinimizeHandle {
        val stop = stopWith(cancellation)
        val incumbents = optimizationIncumbents
        val inner = if (incumbents == null) portfolio.openMinimize(stop, onImprovement)
        else portfolio.openMinimize(stop, onImprovement, incumbents)
        return object : PortfolioMinimizeHandle {
            override val isDone: Boolean get() = inner.isDone
            override val stats: SolveStats get() = withPreparationStats(inner.stats)
            override val work: Long get() = inner.work
            override fun runSlice(
                allowance: SliceAllowance,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult? = inner.runSlice(allowance, onIncumbent)?.let(::withPreparationStats)
            override fun finish(): MinimizeResult = withPreparationStats(inner.finish())
            override fun close() = inner.close()
        }
    }

    // Hands this invocation to the block that [handle], opened from it, searches.
    internal fun <H : ResumableHandle> owning(handle: H): ResumableBlock<H> = ResumableBlock(
        handle = handle,
        workerLabel = if (workers.size == 1) workers[0].label else "portfolio",
        completeSearchAdmitted = completeSearchAdmitted,
        nativeBoundProvider = { finiteObjectiveBound(nativeObjectiveBound, mapping = null) },
        closeOwner = ::close,
        boundsDecisionsDirectly = true,
    )

    override fun close() {
        if (closed) return
        closed = true
        runAll(portfolio::close, resources::close)
    }
}
