package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.mapResults
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.portfolio.LocalSearchArm
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.labelPrefix
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.withSourceWitness
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.numbers.BigFraction

// The value of every source integer in [candidate], under the coordinate that names its column.
internal inline fun SymbolicLocalSearchModel.integerPins(
    candidate: Sample,
    coordinate: (Int) -> Int,
): Map<Int, BigFraction> {
    val pins = LinkedHashMap<Int, BigFraction>()
    for (id in 0 until sourceIntCount) {
        pins[coordinate(id)] = wideIntPins[id] ?: BigFraction.ofLong(candidate.intValue(id))
    }
    return pins
}

private class RefutedDiscreteKey(
    private val bools: BooleanArray,
    private val ints: List<BigFraction>,
) {
    override fun equals(other: Any?): Boolean = other is RefutedDiscreteKey &&
        bools.contentEquals(other.bools) && ints == other.ints

    override fun hashCode(): Int = 31 * bools.contentHashCode() + ints.hashCode()
}

// Decides a candidate by asking [check] for a source point with its Booleans and integers. [spent] counts the work
// that [check] reports to nobody else.
internal fun SymbolicLocalSearchModel.sourceCompletion(
    boolCount: Int,
    coordinate: (Int) -> Int,
    spent: () -> Long,
    check: (NeighborhoodCondition, ExecutionControl) -> NeighborhoodResult,
): CandidateCompletion {
    val refutedCache = LinkedHashSet<RefutedDiscreteKey>()
    return CandidateCompletion { candidate, cancellation ->
        val boolArray = BooleanArray(boolCount) { candidate.boolValue(it) }
        val intValues = List(sourceIntCount) { id ->
            wideIntPins[id] ?: BigFraction.ofLong(candidate.intValue(id))
        }
        val key = RefutedDiscreteKey(boolArray, intValues)
        if (!cancellation() && key in refutedCache) {
            return@CandidateCompletion Completion.Refuted(emptyIntArray(), work = 1L)
        }
        val bools = (0 until boolCount).associateWith { boolArray[it] }
        val pins = LinkedHashMap<Int, BigFraction>(sourceIntCount).apply {
            for (id in 0 until sourceIntCount) put(coordinate(id), intValues[id])
        }
        val before = spent()
        val checked = check(NeighborhoodCondition(bools, pins, pins), cancellation)
        val work = (spent() - before).coerceAtLeast(1L)
        when (checked) {
            is NeighborhoodResult.Witness -> {
                val witness = checked.sample
                val reals = candidate.reals
                for (id in 0 until sourceRealCount) reals[id] = witness.approximateRealValue(id)
                updateAuxReals(candidate, reals)
                Completion.Witness(candidate.copy(reals = reals).also { it.completedSourceWitness = witness }, work)
            }
            NeighborhoodResult.Refuted -> {
                if (refutedCache.size >= SYMBOLIC_LS_REFUTED_CACHE_CAPACITY) {
                    val oldest = refutedCache.iterator()
                    if (oldest.hasNext()) {
                        oldest.next()
                        oldest.remove()
                    }
                }
                refutedCache.add(key)
                Completion.Refuted(refutingFactors?.invoke(candidate) ?: emptyIntArray(), work = work)
            }
            NeighborhoodResult.Undecided, NeighborhoodResult.Paused -> Completion.Undecided(work = work)
        }
    }
}

internal data class StrategyArmSpec(
    val strategy: ExecutionStrategy,
    val armId: Int,
    val label: String,
    val lsArm: LocalSearchArm? = null,
)

// Fans out [ExecutionStrategy.LOCAL_SEARCH] across ranked catalog recipes when a multi-core portfolio has room for
// multiple heuristic workers; single-core runs retain one arm with the route's default label and lead recipe.
internal fun expandStrategyArms(
    strategies: List<ExecutionStrategy>,
    cores: Int,
    suffix: String,
    lsArms: List<LocalSearchArm>,
): List<StrategyArmSpec> {
    if (cores <= 1 || ExecutionStrategy.LOCAL_SEARCH !in strategies || lsArms.isEmpty()) {
        return strategies.map { StrategyArmSpec(it, it.arm, "${it.labelPrefix}+$suffix") }
    }
    val lsCount = if (ExecutionStrategy.COMPLETE in strategies) maxOf(1, cores - 1) else cores
    if (lsCount <= 1) {
        return strategies.map { StrategyArmSpec(it, it.arm, "${it.labelPrefix}+$suffix") }
    }
    var nextArmId = 0
    return buildList {
        for (strategy in strategies) {
            if (strategy != ExecutionStrategy.LOCAL_SEARCH) {
                add(StrategyArmSpec(strategy, nextArmId++, "${strategy.labelPrefix}+$suffix"))
            } else {
                for (i in 0 until lsCount) {
                    val arm = lsArms[i % lsArms.size]
                    val tag = if (i >= lsArms.size) "-${i + 1}" else ""
                    add(StrategyArmSpec(strategy, nextArmId++, "ls/${arm.label}+$suffix$tag", lsArm = arm))
                }
            }
        }
    }
}

internal fun SymbolicLocalSearchModel.searchEngine(
    completion: CandidateCompletion,
    tuning: LocalSearchTuning,
    optimizing: Boolean = false,
    arm: LocalSearchArm? = null,
): LocalSearchEngine = (arm?.let(LocalSearchCatalog::recipe) ?: LocalSearchCatalog.leadRecipe(
    model.problem,
    optimizing,
    preferNonlinear = true,
    linearObjective = !optimizing || linearObjective != null,
)).chargingProposalsTo(guideWork).engine(model, completion, tuning)

// The controls of a search over this model. An integer pinned beyond a machine word has no finite column to assume.
internal fun SymbolicLocalSearchModel.searchParams(
    controls: LocalSearchParams,
    assumptions: Assumptions,
    stop: ExecutionControl,
    nodeBudget: NodeBudget?,
): LocalSearchParams = controls.copy(
    assumptions = if (wideIntPins.isEmpty()) assumptions else {
        Assumptions(assumptions.bools, assumptions.ints.filterKeys { it !in wideIntPins })
    },
    initialAssignment = initialAssignment,
    cancellation = stop,
    nodeBudget = nodeBudget,
).withLifetimeCancellation(stop)

// A search for a source point, whose samples are the source witnesses behind the candidates.
internal class SymbolicSatisfaction(
    private val engine: LocalSearchEngine,
    private val params: LocalSearchParams,
    private val stopReason: () -> TerminationReason? = { null },
) {
    fun solve(): SolveResult = engine.solve(params, warm = null).withSourceWitness()

    fun open(): InstructionSlicedSolve {
        val delegate = engine.resumableSolve(params).mapResults(SolveResult::withSourceWitness)
        return object : InstructionSlicedSolve by delegate {
            private var stopped: SolveResult? = null
            override val isDone: Boolean get() = stopped != null || delegate.isDone
            override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
                runSlice(SliceAllowance(global, sliceMillis, sliceNodes))

            override fun runSlice(allowance: SliceAllowance): SolveResult? = stopped ?: when {
                params.cancellation() && !allowance.global() -> stopNow()
                else -> delegate.runSlice(allowance) ?: if (params.cancellation() && !allowance.global()) {
                    stopNow()
                } else null
            }

            private fun stopNow(): SolveResult {
                val reason = stopReason() ?: if (params.cancellation.deadline()?.hasPassedNow() == true) {
                    TerminationReason.Timeout
                } else {
                    TerminationReason.Cancelled
                }
                return SolveResult.Unknown(reason, delegate.stats).also { stopped = it }
            }
        }
    }
}

// Runs the search until it answers, ends or is stopped, and closes it.
internal fun InstructionSlicedSolve.runToEnd(
    global: ExecutionControl,
    stop: ExecutionControl,
    reason: () -> TerminationReason,
): SolveResult = use { search ->
    var solved: SolveResult? = null
    while (solved == null && !search.isDone && !global() && !stop()) {
        solved = search.runSlice(SliceAllowance(global, Long.MAX_VALUE, -1L, Long.MAX_VALUE))
    }
    solved ?: SolveResult.Unknown(reason(), search.stats)
}
