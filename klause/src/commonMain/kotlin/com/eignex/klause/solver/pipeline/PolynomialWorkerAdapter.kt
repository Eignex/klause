package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.meta.alns.Alns
import com.eignex.klause.meta.alns.BacktrackRepair
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.FiniteFactorEnforcement
import com.eignex.klause.solver.search.FiniteFactorEnforcer
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialSearchComponent
import com.eignex.klause.theory.qfnra.PolynomialTheoryInvocation
import com.eignex.klause.theory.qfnra.QfNraReason
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class PolynomialWorkerAdapter(
    private val model: SharedPolynomialModel,
    private val invocation: PolynomialTheoryInvocation,
    private val params: PolynomialStrategyParams,
    private val binding: EngineInvocation,
    cancellation: ExecutionControl,
) {
    private val cancellation = cancellation or ExecutionControl {
        invocation.workExhausted || invocation.lastUnknown?.reason == QfNraReason.ResourceLimit
    }
    private val finite: BakedProblem = binding.preparedPlan.finiteFactorProjections?.let { selected ->
        model.finite.bake(selected.forEngineView(model.finite), this.cancellation)
    } ?: model.finite.bake(this.cancellation)

    // The polynomial route decides exact semantics, so its LP deductions are certified exactly.
    private fun exactBacktrack() = BacktrackSolver(finite, LpSolveContext.Production)
    private val enforcingFactors = model.finiteEnforcingFactors
    private val pointCheck = FinitePointCheck(finite, enforcingFactors)

    private fun certified(sample: Sample): Sample = sample.also {
        val value = binding.executionObjective?.evaluateExact(it)?.toDouble()
        it.witnessCertificate = EvidenceCertificate.published(CompletedEnginePublication.Witness(binding, it, value))
    }

    private fun backtrackParams(): BacktrackParams = params.backtrack.withAssumptions(params.assumptions).copy(
        cancellation = params.backtrack.cancellation.withAccounting(cancellation) or cancellation,
        valueSelector = params.backtrack.valueSelector.let { values ->
            if (values is SolutionGuided) values else PolynomialWitnessValues(values, SearchCandidateHints { variable ->
                invocation.preferredBool(variable,
                    params.backtrack.cancellation.withAccounting(cancellation) or cancellation)
            })
        },
        componentFactory = {
            params.backtrack.componentFactory?.invoke().orEmpty() + PolynomialSearchComponent(
                model.service, invocation, model.integerColumns,
            ) { assignment, context ->
                certified(model.capture(
                    assignment,
                    BooleanArray(model.source.numBoolVars) { requireNotNull(context.boolValue(it)) },
                    LongArray(model.source.numIntVars) { id ->
                        val value = requireNotNull(context.intLowerBound(id))
                        check(value == context.intUpperBound(id))
                        value
                    },
                ))
            }.also { it.useFiniteEnforcement(model.finite, enforcingFactors) }
        },
    )

    private fun localParams(): LocalSearchParams = params.localSearch.withAssumptions(params.assumptions).copy(
        cancellation = params.localSearch.cancellation.withAccounting(cancellation) or cancellation,
    )

    private var refutedCondition: PolynomialCondition? = null

    private val candidateCompletion = CandidateCompletion { candidate, stop ->
        when (pointCheck.check(Candidate(candidate, Unit), cancellation or stop, params.assumptions)) {
            is Verification.Rejected -> return@CandidateCompletion Completion.Refuted(work = 1)
            is Verification.Indeterminate -> return@CandidateCompletion Completion.Undecided(work = 1)
            is Verification.Accepted -> Unit
        }
        val pins = model.integerColumns.map { (id, column) -> column to BigFraction.ofLong(candidate.intValue(id)) }
            .toMap()
        val condition = PolynomialCondition(
            (0 until model.source.numBoolVars).associateWith(candidate::boolValue), pins, pins,
        )
        val query = if (!stop() && condition == refutedCondition) QfNraResult.Unsatisfiable(QfNraStats(0, 0, 0))
        else invocation.check(condition, stop)
        when (query) {
            is QfNraResult.Satisfiable -> Completion.Witness(
                certified(model.capture(query.assignment, candidate.bools, candidate.ints)), work = 1,
            )
            is QfNraResult.Unsatisfiable -> {
                refutedCondition = condition
                Completion.Refuted(work = 1)
            }
            is QfNraResult.Unknown -> Completion.Undecided(work = 1)
        }
    }

    private val finiteEnforcement = FiniteFactorEnforcement(model.finite, enforcingFactors)
    private val completion = object : CandidateCompletion, FiniteFactorEnforcer by finiteEnforcement {
        override fun complete(candidate: Sample, cancellation: ExecutionControl): Completion =
            candidateCompletion.complete(candidate, cancellation)
    }

    private fun localSearch(): LocalSearchSolver = LocalSearchSolver(finite, completion = completion)

    fun solve(engine: FiniteEngine): SolveResult = when (engine) {
        FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> exactBacktrack().solve(backtrackParams())
        FiniteEngine.LOCAL_SEARCH -> heuristic(localSearch().solve(localParams()))
        FiniteEngine.ALNS -> alns(cancellation)
        FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
    }

    fun minimize(objective: LinearObjective, engine: FiniteEngine): MinimizeResult {
        require(objective.realCoefficientValues.none { it != 0.0 }) {
            "polynomial optimization requires a finite objective"
        }
        return when (engine) {
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> exactBacktrack().minimize(objective, backtrackParams())
            FiniteEngine.LOCAL_SEARCH -> heuristic(localSearch().minimize(objective, localParams()))
            FiniteEngine.ALNS -> heuristic(alnsMinimize(objective, cancellation))
            FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
        }
    }

    private fun alns(stop: ExecutionControl, instructions: Long? = null): SolveResult {
        if (!hasDiscreteVars) {
            val base = localParams()
            val local = base.copy(
                cancellation = base.cancellation or stop,
                maxInstructions = instructions?.let { minOf(it, params.localSearch.maxInstructions ?: it) }
                    ?: params.localSearch.maxInstructions,
            )
            return heuristic(localSearch().solve(local))
        }
        val objective = LinearObjective(intCoefficients = LongArray(finite.numIntVars) { 1L })
        val result = alnsMinimize(objective, stop, instructions)
        return result.assignment?.let { SolveResult.Sat(it, result.stats) }
            ?: SolveResult.Unknown(TerminationReason.BudgetExhausted, result.stats)
    }

    private val hasDiscreteVars: Boolean = finite.numBoolVars > 0 || finite.numIntVars > 0

    private fun alnsBacktrackParams(local: LocalSearchParams): BacktrackParams = backtrackParams().copy(
        cancellation = params.backtrack.cancellation.withAccounting(local.cancellation) or local.cancellation,
        nodeBudget = local.nodeBudget ?: params.backtrack.nodeBudget,
    )

    private fun alnsMinimize(
        objective: LinearObjective,
        stop: ExecutionControl,
        instructions: Long? = null,
    ): MinimizeResult {
        val inner = localSearch()
        val base = localParams()
        val local = base.copy(
            cancellation = base.cancellation or stop,
            maxInstructions = instructions?.let { minOf(it, params.localSearch.maxInstructions ?: it) }
                ?: params.localSearch.maxInstructions,
        )
        if (!hasDiscreteVars) {
            return when (val found = heuristic(inner.solve(local))) {
                is SolveResult.Sat -> MinimizeResult.BestFound(
                    found.assignment, objective.evaluate(found.assignment),
                    TerminationReason.BudgetExhausted, found.stats,
                )
                is SolveResult.Unknown -> MinimizeResult.Unknown(found.reason, found.stats)
                is SolveResult.Unsat -> MinimizeResult.Unknown(TerminationReason.BudgetExhausted, found.stats)
            }
        }
        return inner.session().use { session ->
            val alns = Alns(
                inner, session = session,
                backtrack = exactBacktrack(),
                backtrackParams = alnsBacktrackParams(local),
                repairOperators = BacktrackRepair.Defaults, maxIterations = params.alnsIterations,
            )
            alns.minimize(objective, local)
        }
    }

    fun worker(arm: Int, objective: LinearObjective?, slot: PortfolioWorkerSlot): PortfolioWorker = when (arm) {
        0 -> PortfolioWorker.of("bt+exact-nra", 0, exactBacktrack().session(), backtrackParams(), objective)
            .bindEvidence(ModelIdentity.of(model.source, objective))
        1 -> PortfolioWorker.of(
            "ls+exact-nra", 1, localSearch().session(), localParams(), objective,
            withInstructionBudget = { p, units -> p.copy(maxInstructions = minOf(units, p.maxInstructions ?: units)) })
            .bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
        2 -> retainedAlns(objective, slot)
        else -> error("unknown polynomial arm")
    }

    private fun retainedAlns(objective: LinearObjective?, slot: PortfolioWorkerSlot): PortfolioWorker {
        val inner = localSearch()
        val session = slot.own(inner.session())
        val local = localParams()
        if (!hasDiscreteVars && objective == null) {
            return PortfolioWorker.ofSolve("alns+exact-nra", 2, countsInstructions = true,
                resumable = { session.resumableSolve(local) },
            ) { stop, instructions ->
                alns(stop, instructions)
            }.bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
        }
        val driver = Alns(inner, session = session, backtrack = if (hasDiscreteVars) exactBacktrack() else null,
            backtrackParams = alnsBacktrackParams(local), repairOperators = BacktrackRepair.Defaults,
            maxIterations = params.alnsIterations, rng = kotlin.random.Random(params.localSearch.randomSeed ?: 0))
        if (objective != null) return PortfolioWorker.ofMinimize("alns+exact-nra", 2, countsInstructions = true,
            resumable = { driver.resumable(objective, local) }) { _, _, stop, instructions ->
            sequenceOf(heuristic(alnsMinimize(objective, stop, instructions)))
        }.bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
        val probeObjective = LinearObjective(intCoefficients = LongArray(finite.numIntVars) { 1L })
        return PortfolioWorker.ofSolve("alns+exact-nra", 2, countsInstructions = true,
            resumable = { PolynomialAlnsSolve(driver.resumable(probeObjective, local)) },
        ) { stop, instructions ->
            alns(stop, instructions)
        }.bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
    }

    private fun heuristic(result: SolveResult): SolveResult = when (result) {
        is SolveResult.Unsat -> SolveResult.Unknown(TerminationReason.BudgetExhausted, result.stats)
        else -> result
    }

    private fun heuristic(result: MinimizeResult): MinimizeResult = when (result) {
        is MinimizeResult.Optimal -> MinimizeResult.BestFound(
            result.sample, result.objective, TerminationReason.BudgetExhausted, result.stats,
        )
        is MinimizeResult.Infeasible -> MinimizeResult.Unknown(TerminationReason.BudgetExhausted, result.stats)
        else -> result
    }
}
