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
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.withSourceWitness
import com.eignex.klause.util.ExecutionControl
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

// Decides a candidate by asking [check] for a source point with its Booleans and integers. [spent] counts the work
// that [check] reports to nobody else.
internal fun SymbolicLocalSearchModel.sourceCompletion(
    boolCount: Int,
    coordinate: (Int) -> Int,
    spent: () -> Long,
    check: (NeighborhoodCondition, ExecutionControl) -> NeighborhoodResult,
): CandidateCompletion = CandidateCompletion { candidate, cancellation ->
    val bools = (0 until boolCount).associateWith(candidate::boolValue)
    val pins = integerPins(candidate, coordinate)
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
        NeighborhoodResult.Refuted -> Completion.Refuted(work = work)
        NeighborhoodResult.Undecided, NeighborhoodResult.Paused -> Completion.Undecided(work = work)
    }
}

internal fun SymbolicLocalSearchModel.searchEngine(
    completion: CandidateCompletion,
    tuning: LocalSearchTuning,
    optimizing: Boolean = false,
): LocalSearchEngine = LocalSearchCatalog.leadRecipe(
    model.problem,
    optimizing,
    preferNonlinear = true,
    linearObjective = !optimizing || linearObjective != null,
).chargingProposalsTo(guideWork).engine(model, completion, tuning)

// The controls of a search over this model. An integer pinned beyond a machine word has no finite column to assume.
internal fun SymbolicLocalSearchModel.searchParams(
    controls: LocalSearchParams,
    assumptions: Assumptions,
    stop: ExecutionControl,
    nodeBudget: NodeBudget?,
): LocalSearchParams = controls.copy(
    assumptions = Assumptions(assumptions.bools, assumptions.ints.filterKeys { it !in wideIntPins }),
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
