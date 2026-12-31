package com.eignex.klause.count

import com.eignex.klause.backtrack.BacktrackCompletion
import com.eignex.klause.backtrack.BacktrackCompletionRequest
import com.eignex.klause.backtrack.BacktrackFeasibilityRelaxation
import com.eignex.klause.backtrack.BacktrackFeasibilityRequest
import com.eignex.klause.backtrack.BacktrackLeafRequest
import com.eignex.klause.backtrack.BacktrackOptimizationRelaxation
import com.eignex.klause.backtrack.BacktrackOptimizationRequest
import com.eignex.klause.backtrack.BacktrackRealLeaf
import com.eignex.klause.backtrack.BacktrackRelaxationProvider
import com.eignex.klause.backtrack.NoOpBacktrackRealLeaf
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.CpSearchComponent
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.search.AssembledSearchModel
import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl

internal sealed interface LeafCandidateDecision {
    class Witness(val sample: Sample) : LeafCandidateDecision
    data object Refuted : LeafCandidateDecision
    data object Undecided : LeafCandidateDecision
}

internal fun interface LeafCandidateCompleter {
    fun complete(candidate: Sample, cancellation: ExecutionControl): LeafCandidateDecision
}

internal fun BakedProblem.approximateCountWithCompleter(
    config: ApproxCountConfig,
    completer: LeafCandidateCompleter?,
): Count {
    val relaxation = countingRelaxation(completer)
    return if (sourceLayout == null) ApproxMC.run(this, config, relaxation)
    else scopedApproximateCount(Assumptions.None, config, relaxation)
}

internal fun BakedProblem.exactCountWithCompleter(
    config: ExactCountConfig,
    completer: LeafCandidateCompleter?,
): Sequence<Count> {
    val relaxation = countingRelaxation(completer)
    return if (sourceLayout == null) AnytimeCounter.run(this, config, relaxation)
    else scopedExactCount(Assumptions.None, config, relaxation)
}

internal fun BakedProblem.scopedApproximateCountWithCompleter(
    assumptions: Assumptions,
    config: ApproxCountConfig,
    completer: LeafCandidateCompleter?,
): Count = scopedApproximateCount(assumptions, config, countingRelaxation(completer))

internal fun BakedProblem.scopedExactCountWithCompleter(
    assumptions: Assumptions,
    config: ExactCountConfig,
    completer: LeafCandidateCompleter?,
): Sequence<Count> = scopedExactCount(assumptions, config, countingRelaxation(completer))

internal fun BakedProblem.scopedCountWithCompleter(
    assumptions: Assumptions,
    config: CountConfig,
    completer: LeafCandidateCompleter?,
): Count = scopedCount(assumptions, config, countingRelaxation(completer))

internal fun BakedProblem.accurateSamplesWithCompleter(
    assumptions: Assumptions,
    config: SamplingConfig,
    completer: LeafCandidateCompleter?,
): Sequence<Sample> = accurateSamples(assumptions, config, countingRelaxation(completer))

private fun BakedProblem.countingRelaxation(completer: LeafCandidateCompleter?): BacktrackRelaxationProvider? =
    completer?.let { CandidateCountingRelaxationProvider(it, numBoolVars, numIntVars) }

private class CandidateCountingRelaxationProvider(
    private val completer: LeafCandidateCompleter,
    private val baseNumBoolVars: Int,
    private val baseNumIntVars: Int,
) : BacktrackRelaxationProvider {
    override fun openCompletion(request: BacktrackCompletionRequest): BacktrackCompletion =
        if (request.problem.numRealVars == 0) {
            BacktrackCompletion.Discrete
        } else {
            CandidateBacktrackCompletion(
                request.problem,
                request.cp,
                request.cancellation,
                completer,
                baseNumBoolVars,
                baseNumIntVars,
            )
        }

    override fun openFeasibility(request: BacktrackFeasibilityRequest): BacktrackFeasibilityRelaxation? = null

    override fun openRealLeaf(request: BacktrackLeafRequest): BacktrackRealLeaf = NoOpBacktrackRealLeaf

    override fun openOptimization(request: BacktrackOptimizationRequest): BacktrackOptimizationRelaxation {
        throw UnsupportedOperationException("candidate counting provider supports satisfaction only")
    }

    override fun standaloneWork(sink: SolveStatsSink?): Long = 0L
}

private class CandidateBacktrackCompletion(
    private val problem: Problem,
    private val cp: CpSearchComponent,
    private val cancellation: ExecutionControl,
    private val completer: LeafCandidateCompleter,
    private val baseNumBoolVars: Int,
    private val baseNumIntVars: Int,
) : BacktrackCompletion {
    private var completed: Sample? = null

    private val component = object : SearchComponent {
        override fun check(context: SearchContext): ComponentCheck {
            completed = null
            val stop = context.executionControls.cancellation or cancellation
            if (context.cancelled() || stop()) return ComponentCheck.Indeterminate
            if ((0 until problem.numRealVars).any { problem.realLower[it] > problem.realUpper[it] }) {
                return ComponentCheck.Infeasible()
            }
            val candidate = Sample.fromOwned(
                bools = BooleanArray(baseNumBoolVars) { cp.session.boolValue(it) ?: false },
                ints = LongArray(baseNumIntVars) { cp.session.intDomain(it).min },
                reals = initialReals(problem),
            )
            return when (val decision = completer.complete(candidate, stop)) {
                LeafCandidateDecision.Refuted ->
                    if (stop()) ComponentCheck.Indeterminate else ComponentCheck.Infeasible()

                LeafCandidateDecision.Undecided -> ComponentCheck.Indeterminate

                is LeafCandidateDecision.Witness -> acceptWitness(candidate, decision.sample, stop)
            }
        }

        override fun retract(decisionLevel: Int) {
            completed = null
        }
    }

    private fun acceptWitness(candidate: Sample, witness: Sample, stop: ExecutionControl): ComponentCheck {
        val compatible = !stop() &&
            witness.numBoolVars == candidate.numBoolVars &&
            witness.numIntVars == candidate.numIntVars &&
            witness.numRealVars == problem.numRealVars &&
            candidate.hammingDistanceTo(witness) == 0
        if (!compatible) return ComponentCheck.Indeterminate
        completed = if (problem.numBoolVars == baseNumBoolVars && problem.numIntVars == baseNumIntVars) {
            witness
        } else {
            Sample.fromOwned(
                bools = BooleanArray(problem.numBoolVars) { cp.session.boolValue(it) ?: false },
                ints = LongArray(problem.numIntVars) { cp.session.intDomain(it).min },
                reals = witness.reals,
                exactReals = witness.exactReals,
                exactInts = witness.exactInts?.takeIf { problem.numIntVars == baseNumIntVars },
                algebraicReals = witness.algebraicReals,
                symbolicReals = witness.symbolicReals,
            )
        }
        return ComponentCheck.Feasible
    }

    override fun addTo(components: MutableList<SearchComponent>) {
        components += component
    }

    override fun sample(model: AssembledSearchModel, cp: CpSearchComponent): Sample = requireNotNull(completed)

    override fun resetQuery() {
        completed = null
    }
}

private fun initialReals(problem: Problem): DoubleArray = DoubleArray(problem.numRealVars) { r ->
    0.0.coerceIn(problem.realLower[r], problem.realUpper[r])
}
