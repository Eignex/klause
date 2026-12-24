package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.real.approximate
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.CpSatisfactionTraversal
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialRelation
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.TranscendentalExpression
import com.eignex.klause.ir.TranscendentalFormula
import com.eignex.klause.ir.TranscendentalProblem
import com.eignex.klause.ir.randomValue
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.meta.alns.Alns
import com.eignex.klause.meta.alns.BacktrackRepair
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.evidence.quadraticEngineInvocation
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.QuadraticWitnessPublication
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.objective.quadraticBoxBound
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.TranscendentalTheoryExecution
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.open.publishedDouble
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.SharedTranscendentalModel
import com.eignex.klause.solver.result.QuadraticCertificate
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.search.FiniteFactorEnforcement
import com.eignex.klause.solver.search.FiniteFactorEnforcer
import com.eignex.klause.solver.search.SearchBranchAttemptObserver
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchDecisionBudget
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchRun
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialSearchComponent
import com.eignex.klause.theory.qfnra.PolynomialTheoryInvocation
import com.eignex.klause.theory.qfnra.QfNraReason
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.theory.transcendental.TranscendentalCheckResult
import com.eignex.klause.theory.transcendental.TranscendentalComparisonPrecision
import com.eignex.klause.theory.transcendental.TranscendentalCondition
import com.eignex.klause.theory.transcendental.TranscendentalSearchComponent
import com.eignex.klause.theory.transcendental.TranscendentalSplitDepth
import com.eignex.klause.theory.transcendental.TranscendentalTheoryService
import com.eignex.klause.theory.transcendental.TranscendentalWitness
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runAll
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

/**
 * Unified worker adapter for nonlinear real theories (quadratic objectives, exact polynomials, and
 * exact transcendentals), sharing portfolio arm mapping, finite baking, heuristic downgrading, and
 * resource lifecycle across all nonlinear real worker lanes.
 */
internal sealed class NonlinearRealWorkerAdapter : AutoCloseable {

    companion object {
        fun armEngine(arm: Int): FiniteEngine = when (arm) {
            0 -> FiniteEngine.BACKTRACK
            1 -> FiniteEngine.LOCAL_SEARCH
            else -> FiniteEngine.ALNS
        }

        fun armFamily(arm: Int): ArmFamily = when (arm) {
            0 -> ArmFamily.Backtrack
            1 -> ArmFamily.LocalSearch
            else -> ArmFamily.Lns
        }

        fun armPrefix(arm: Int): String = when (arm) {
            0 -> "bt"
            1 -> "ls"
            else -> "alns"
        }

        internal fun bakeFinite(plan: PreparedSourcePlan, finite: Problem, stop: ExecutionControl): BakedProblem =
            plan.finiteFactorProjections?.let { selected ->
                finite.bake(selected.forEngineView(finite), stop)
            } ?: finite.bake(stop)

        internal fun downgradeHeuristic(result: SolveResult): SolveResult = when (result) {
            is SolveResult.Unsat -> SolveResult.Unknown(TerminationReason.BudgetExhausted, result.stats)
            else -> result
        }

        internal fun downgradeHeuristic(result: MinimizeResult): MinimizeResult = when (result) {
            is MinimizeResult.Optimal -> MinimizeResult.BestFound(
                result.sample, result.objective, TerminationReason.BudgetExhausted, result.stats,
            )
            is MinimizeResult.Infeasible -> MinimizeResult.Unknown(TerminationReason.BudgetExhausted, result.stats)
            else -> result
        }
    }

    /** Exact quadratic-objective nonlinear real worker lane. */
    @Suppress("TooManyFunctions")
    class Quadratic(
        private val request: PolynomialTheoryRequest,
        private val model: SharedPolynomialModel,
        private val objective: QuadraticObjectiveSpec,
        private val sense: ObjectiveSense,
        private val params: PolynomialTheoryParams,
        private val native: QuadraticNativeScope,
        private val engine: FiniteEngine,
    ) : NonlinearRealWorkerAdapter() {
        private val assumptions = quadraticAssumptions(params, engine)
        private val proofScope = request.preparedPlan.quadraticEngineInvocation(objective, sense, assumptions)
        private val identity = ModelIdentity.of(request.preparedPlan.originalSource, objective)
        private val completion = QuadraticBranchCompletion(request, model, objective, sense, params, native)
        private val sink = SolveStatsSink("quadratic").also { it.start() }
        private val finite = bakeFinite(request.preparedPlan, model.finite, native.polynomial)
        private val sourceBoolCount = request.problem.sourceBoolCount
        private val sourceRealCount = request.problem.sourceRealCount
        private var incumbent: QuadraticIncumbent? = null
        private var bestLimit: AlgebraicReal? = null
        private var limitAttained = false
        private val branchProofs = mutableListOf<SourceDerivation>()
        private var incomplete = false
        private var repairPoint: QuadraticIncumbent? = null
        private var rootBound: QuadraticObjectiveBound? = null
        private var rootPrepared = false
        private var traversal: QuadraticTraversalCursor? = null
        private var neighborhood: QuadraticNeighborhoodCursor? = null
        private var preparationWork = 0L
        private val runtime = QuadraticWorkerRuntime(native, sense, { stats }, ::partial) {
            runAll({ traversal?.close() }, { neighborhood?.close() }, sink::stop)
        }
        private var terminal: QuadraticOptimizationResult? by runtime::terminal
        var readIncumbent: () -> QuadraticIncumbent? = { null }
        var onAccepted: ((QuadraticIncumbent) -> Unit)? = null
        private val stats: SolveStats get() = neighborhood?.let { sink.snapshot().mergedWith(it.stats) }
            ?: sink.snapshot()
        private val repairCompletion = ExactNeighborhoodCompletion { condition, cancellation ->
            repairNeighborhood(condition, cancellation)
        }

        private fun prepare() {
            if (rootPrepared) return
            val before = native.work
            try {
                quadraticBoxBound(model.source, objective, assumptions, sense,
                    completion.algebraic.arithmetic::step)?.let {
                    val value = completion.algebraic.rational(it.first)
                    if (!native.stopped) rootBound = QuadraticObjectiveBound(value, false,
                        certificate(QuadraticEngineDerivation.Box(it.second), QuadraticClaim.Bound))
                }
                rootPrepared = true
            } finally {
                preparationWork += minOf((native.work - before).coerceAtLeast(0), Long.MAX_VALUE - preparationWork)
            }
        }

        fun execute(): QuadraticOptimizationResult = runtime.execute {
            if (proofScope == null) partial() else {
                prepare()
                when (engine) {
                    FiniteEngine.LOCAL_SEARCH -> heuristic(adaptive = false)
                    FiniteEngine.ALNS -> heuristic(adaptive = true)
                    FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
                    FiniteEngine.FIXED, FiniteEngine.BACKTRACK -> complete()
                }
            }
        }

        fun worker(arm: Int, prepared: PreparedSourcePlan = request.preparedPlan): PortfolioWorker = if (arm == 0) {
            PortfolioWorker.ofMinimize("${armPrefix(arm)}+exact-quadratic", arm, resumable = {
                completeHandle()
            }) { _, _, _, _ ->
                error("quadratic traversal runs by slice")
            }.bindSource(SourceWorkerBinding(identity, preparedPlan = prepared,
                quadraticInvocation = proofScope))
        } else {
            PortfolioWorker.ofMinimize("${armPrefix(arm)}+exact-quadratic", arm,
                countsInstructions = true, resumable = { neighborhoodHandle(arm == 2) }) { _, _, _, _ ->
                error("quadratic neighborhood runs by slice")
            }.bindSource(SourceWorkerBinding(identity, provesResults = false, preparedPlan = prepared,
                quadraticInvocation = proofScope))
        }

        private fun completeHandle(): QuadraticPortfolioSearch = runtime.completeHandle({
            preparationWork + minOf(traversal?.work ?: 0L, Long.MAX_VALUE - preparationWork)
        }, ::advanceComplete)

        private fun neighborhoodHandle(adaptive: Boolean): QuadraticPortfolioSearch = runtime.neighborhoodHandle(
            params.strategy.localSearch.cancellation, { neighborhood },
        ) {
            neighborhood(adaptive)
        }

        override fun close() = runtime.close()

        private fun better(left: AlgebraicReal, right: AlgebraicReal): Boolean =
            completion.algebraic.compare(left, right).let { if (sense == ObjectiveSense.MINIMIZE) it < 0 else it > 0 }

        private fun accept(candidate: QuadraticIncumbent, heuristic: Boolean = false) {
            if (incumbent == null || better(candidate.value, requireNotNull(incumbent).value)) {
                if (candidate.sample.witnessCertificate?.quadraticPublication == null) {
                    candidate.sample.witnessCertificate = EvidenceCertificate.published(identity,
                        QuadraticWitnessPublication(requireNotNull(proofScope), candidate))
                }
                incumbent = candidate
                onAccepted?.invoke(candidate)
                runtime.publish(candidate)
                val approximate = candidate.value.publishedDouble()
                sink.ls.recordIncumbent(approximate, 0.0, sink.elapsedMs())
                val listener = if (heuristic) params.strategy.localSearch.onEvent else params.strategy.backtrack.onEvent
                listener?.invoke(SearchEvent.Incumbent(approximate))
            }
        }

        private fun complete(): QuadraticOptimizationResult {
            while (terminal == null && !native.stopped) advanceComplete(ExecutionControl.Never, Long.MAX_VALUE, -1)
            return terminal ?: partial()
        }

        private fun advanceComplete(global: ExecutionControl, millis: Long, nodes: Long) {
            if (proofScope == null || native.stopped) {
                terminal = partial()
                return
            }
            prepare()
            readIncumbent()?.let { accept(it) }
            val stop = params.strategy.backtrack.cancellation.withAccounting(native.polynomial) or native
                .polynomial or global
            if (closeGap(stop)) return
            val cursor = traversal ?: QuadraticTraversalCursor(finite, params.strategy.backtrack.copy(
                assumptions = assumptions, cancellation =
                params.strategy.backtrack.cancellation.withAccounting(native.polynomial) or native.polynomial,
                minHammingDistance = 0, recentWindow = 0,
            ), sink, { native.work }) { sample, cancellation ->
                completion.prepare(sample, condition(sample), cancellation)
            }.also { traversal = it }
            val event = cursor.advance(global, millis, nodes) { result ->
                when (result) {
                    is QuadraticBranchResult.Optimal -> record(result.incumbent, result.limit, true, result.proof)
                    is QuadraticBranchResult.Limit -> record(result.incumbent, result.limit, false, result.proof)
                    is QuadraticBranchResult.Unbounded -> {
                        accept(result.incumbent)
                        if (!stop()) terminal = QuadraticOptimizationResult.Unbounded(requireNotNull(incumbent),
                            certificate(result.proof, QuadraticClaim.Unbounded), sense, stats)
                    }
                    is QuadraticBranchResult.Infeasible -> branchProofs += result.proof
                    QuadraticBranchResult.Unknown -> incomplete = true
                }
                if (terminal == null) closeGap(stop)
                terminal == null
            }
            if (terminal != null) return
            if (event is SearchOutcome.Exhausted && !event.indeterminate && !incomplete && !stop()) {
                terminal = completed(stop)
            } else if (event != null || stop()) terminal = partial()
        }

        private fun completed(stop: ExecutionControl): QuadraticOptimizationResult {
            val proofs = QuadraticEngineDerivation.Branches(branchProofs)
            val limit = bestLimit
            if (limit == null) return QuadraticOptimizationResult.Infeasible(
                certificate(proofs, QuadraticClaim.Infeasible), sense, stats,
            )
            val point = requireNotNull(incumbent)
            val bound = QuadraticObjectiveBound(limit, !limitAttained, certificate(proofs, QuadraticClaim.Bound))
            return if (limitAttained) {
                check(completion.algebraic.compare(point.value, limit) == 0)
                if (stop()) partial() else QuadraticOptimizationResult.Optimal(
                    point, bound, certificate(proofs, QuadraticClaim.Optimal), sense, stats,
                )
            } else if (stop()) partial() else QuadraticOptimizationResult.UnattainedLimit(
                point, bound, certificate(proofs, QuadraticClaim.UnattainedLimit), sense, stats,
            )
        }

        private fun closeGap(stop: ExecutionControl): Boolean {
            val policy = request.gapTolerance
            if (policy == null || policy.isExact || stop()) return false
            val point = incumbent ?: return false
            val bound = rootBound ?: return false
            if (!policy.closesDeclaredGap(point.value, bound.value, sense, completion.algebraic) || stop()) return false
            terminal =
                QuadraticOptimizationResult.Optimal(point, bound, bound.certificate, sense, stats, gapClosed = true)
            return true
        }

        private fun record(
            point: QuadraticIncumbent,
            limit: AlgebraicReal,
            attained: Boolean,
            proof: SourceDerivation,
        ) {
            accept(point)
            branchProofs += proof
            val current = bestLimit
            if (current == null || better(limit, current)) {
                bestLimit = limit
                limitAttained = attained
            } else if (completion.algebraic.compare(limit, current) == 0) {
                limitAttained = limitAttained || attained
            }
        }

        private fun certificate(proof: SourceDerivation, claim: QuadraticClaim): QuadraticCertificate =
            QuadraticCertificate.engine(identity, requireNotNull(proofScope), claim, proof)

        private fun partial(): QuadraticOptimizationResult {
            val worker = if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) {
                params.strategy.localSearch.cancellation
            } else params.strategy.backtrack.cancellation
            val reason = if (!native.stopped && (runtime.interrupted || worker())) {
                TerminationReason.Cancelled
            } else native.reason()
            return incumbent?.let {
                QuadraticOptimizationResult.BestFound(it, rootBound, reason, sense, stats)
            } ?: QuadraticOptimizationResult.Unknown(rootBound, reason, sense, stats)
        }

        private fun condition(
            sample: Sample,
            lower: Map<Int, BigFraction> = emptyMap(),
            upper: Map<Int, BigFraction> = emptyMap(),
        ): PolynomialCondition {
            val pins = model.integerColumns.map { (id, column) ->
                column to BigFraction.ofLong(sample.intValue(id))
            }.toMap()
            return PolynomialCondition(
                (0 until model.source.numBoolVars).associateWith(sample::boolValue), lower + pins, upper + pins,
            )
        }

        private fun neighborhood(adaptive: Boolean): QuadraticNeighborhoodCursor {
            neighborhood?.let { return it }
            prepare()
            val controls = params.strategy.localSearch
            val stop = controls.cancellation.withAccounting(native.polynomial) or native.polynomial
            val centers = completion.pointFixings(completion.algebraic.arithmetic::step)
            val maximum = if (adaptive) params.strategy.alnsIterations.toLong() else Long.MAX_VALUE
            val allowance = QuadraticNeighborhoodAllowance(maximum,
                minOf(controls.maxFlips, controls.maxInstructions ?: Long.MAX_VALUE), controls.nodeBudget?.allowance)
            val total = sourceBoolCount + model.source.numIntVars + sourceRealCount
            return QuadraticNeighborhoodCursor(total, adaptive, controls.randomSeed ?: 0L, allowance, stop,
                { native.work }, propose = { released, radius, random ->
                    readIncumbent()?.let { accept(it, heuristic = true) }
                    val current = incumbent?.sample
                    val pins = mutableMapOf<Int, Boolean>()
                    val lower = mutableMapOf<Int, BigFraction>()
                    val upper = mutableMapOf<Int, BigFraction>()
                    for (id in 0 until sourceBoolCount) {
                        if (id !in released) {
                            pins[id] = assumptions.boolValueOrNull(id) ?: current?.boolValue(id) ?: random.nextBoolean()
                        }
                    }
                    for (id in 0 until model.source.numIntVars) {
                        if (sourceBoolCount + id !in released) {
                            val point = assumptions.intValueOrNull(id) ?: current?.intValue(id)
                                ?: model.source.finiteIntDomain(id).randomValue(random)
                            val value = BigFraction.ofLong(point)
                            lower[id] = value
                            upper[id] = value
                        }
                    }
                    val realStart = sourceBoolCount + model.source.numIntVars
                    val scopedCenters = completion.conditionedPointFixings(pins + assumptions.bools) {
                        if (stop()) throw PolynomialInterrupted()
                        completion.algebraic.arithmetic.step()
                    }
                    for (id in 0 until sourceRealCount) {
                        if (current != null && released.any { it < realStart }) continue
                        val value = current?.algebraicReals?.get(id)
                        val center = scopedCenters[id] ?: centers[id]
                            ?: BigFraction.ofDouble(model.source.realLower[id])?.takeIf { it > BigFraction.ZERO }
                            ?: BigFraction.ofDouble(model.source.realUpper[id])?.takeIf { it < BigFraction.ZERO }
                            ?: BigFraction.ZERO
                        val spread = if (current == null || realStart + id in released) radius else BigFraction.ZERO
                        lower[model.source.numIntVars + id] = (value?.lowerBound ?: center) - spread
                        upper[model.source.numIntVars + id] = (value?.upperBound ?: center) + spread
                    }
                    ExactNeighborhoodCondition(pins, lower, upper)
                }, completion = repairCompletion, accept = {
                    val point = requireNotNull(repairPoint)
                    val improved = incumbent == null || better(point.value, requireNotNull(incumbent).value)
                    accept(point, heuristic = true)
                    improved
                }).also { neighborhood = it }
        }

        private fun heuristic(adaptive: Boolean): QuadraticOptimizationResult {
            val cursor = neighborhood(adaptive)
            cursor.advance(params.strategy.localSearch.cancellation.withAccounting(native.polynomial) or native
                .polynomial, Long.MAX_VALUE)
            return partial()
        }

        private fun repairNeighborhood(
            neighborhood: ExactNeighborhoodCondition,
            cancellation: ExecutionControl,
        ): ExactNeighborhoodResult {
            repairPoint = null
            var repair = assumptions
            for ((id, value) in neighborhood.bools) {
                if (assumptions.boolValueOrNull(id)?.let { it != value } == true) return ExactNeighborhoodResult.Refuted
                repair = repair.withBool(id, value)
            }
            for (id in 0 until model.source.numIntVars) {
                val value = neighborhood.lower[id]
                if (value != null && value == neighborhood.upper[id]) {
                    val finiteVal = checkNotNull(value.toLongExactOrNull())
                    if (assumptions.intValueOrNull(id)?.let { it != finiteVal } ==
                        true) return ExactNeighborhoodResult.Refuted
                    repair = repair.withInt(id, finiteVal)
                }
            }
            val lower = neighborhood.lower.filterKeys { it >= model.source.numIntVars }
                .mapKeys { it.key - model.source.numIntVars }
            val upper = neighborhood.upper.filterKeys { it >= model.source.numIntVars }
                .mapKeys { it.key - model.source.numIntVars }
            val controls = params.strategy.backtrack.copy(
                assumptions = repair, cancellation = cancellation, minHammingDistance = 0, recentWindow = 0,
                nodeBudget = params.strategy.localSearch.nodeBudget ?: params.strategy.backtrack.nodeBudget,
            )
            val cursor = CpSatisfactionTraversal(finite, controls, sink, LpSolveContext.Production)
            try {
                while (!cancellation()) {
                    when (val event = cursor.next()) {
                        is SearchOutcome.Found -> {
                            val cond = condition(event.sample, lower, upper)
                            val result = completion.check(event.sample, cond, cancellation)
                            val point = when (result) {
                                is QuadraticBranchResult.Optimal -> result.incumbent
                                is QuadraticBranchResult.Limit -> result.incumbent
                                is QuadraticBranchResult.Unbounded -> result.incumbent
                                is QuadraticBranchResult.Infeasible -> null
                                QuadraticBranchResult.Unknown -> return ExactNeighborhoodResult.Undecided
                            }
                            if (point != null) {
                                if (repairPoint == null || better(point.value, requireNotNull(repairPoint).value)) {
                                    repairPoint = point
                                }
                            }
                        }
                        is SearchOutcome.Exhausted -> return repairPoint?.let {
                            ExactNeighborhoodResult.Witness(it.sample)
                        }
                            ?: if (event.indeterminate) {
                                ExactNeighborhoodResult.Undecided
                            } else ExactNeighborhoodResult.Refuted
                        is SearchOutcome.BudgetCapped, null -> return ExactNeighborhoodResult.Undecided
                    }
                }
                return ExactNeighborhoodResult.Undecided
            } finally {
                cursor.close()
            }
        }
    }

    /** Exact polynomial-real satisfaction and finite-objective optimization worker lane. */
    @Suppress("TooManyFunctions")
    class Polynomial(
        private val model: SharedPolynomialModel,
        private val invocation: PolynomialTheoryInvocation,
        private val params: PolynomialStrategyParams,
        private val binding: EngineInvocation,
        cancellation: ExecutionControl,
    ) : NonlinearRealWorkerAdapter() {
        private val cancellation = cancellation or ExecutionControl {
            invocation.workExhausted || invocation.lastUnknown?.reason == QfNraReason.ResourceLimit
        }
        private val finite: BakedProblem = bakeFinite(binding.preparedPlan, model.finite, this.cancellation)

        // The polynomial route decides exact semantics, so its LP deductions are certified exactly.
        private fun exactBacktrack() = BacktrackSolver(finite, LpSolveContext.Production)
        private val enforcingFactors = model.finiteEnforcingFactors
        private val pointCheck = FinitePointCheck(finite, enforcingFactors)

        private fun certified(sample: Sample): Sample = sample.also {
            val value = binding.linearObjective?.evaluateExact(it)?.toDouble()
            it.witnessCertificate =
                EvidenceCertificate.published(CompletedEnginePublication.Witness(binding, it, value))
        }

        private fun backtrackParams(): BacktrackParams = params.backtrack.withAssumptions(params.assumptions).copy(
            cancellation = params.backtrack.cancellation.withAccounting(cancellation) or cancellation,
            valueSelector = params.backtrack.valueSelector.let { values ->
                if (values is SolutionGuided) values else PolynomialWitnessValues(
                    values,
                    SearchCandidateHints { variable ->
                        invocation.preferredBool(
                            variable,
                            params.backtrack.cancellation.withAccounting(cancellation) or cancellation,
                        )
                    },
                )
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
            FiniteEngine.LOCAL_SEARCH -> downgradeHeuristic(localSearch().solve(localParams()))
            FiniteEngine.ALNS -> alns(cancellation)
            FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
        }

        fun minimize(objective: LinearObjective, engine: FiniteEngine): MinimizeResult {
            require(objective.realCoefficientValues.none { it != 0.0 }) {
                "polynomial optimization requires a finite objective"
            }
            return when (engine) {
                FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> exactBacktrack().minimize(objective, backtrackParams())
                FiniteEngine.LOCAL_SEARCH -> downgradeHeuristic(localSearch().minimize(objective, localParams()))
                FiniteEngine.ALNS -> downgradeHeuristic(alnsMinimize(objective, cancellation))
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
                return downgradeHeuristic(localSearch().solve(local))
            }
            val objective = LinearObjective(intCoefficients = LongArray(finite.numIntVars) { 1L })
            val result = alnsMinimize(objective, stop, instructions, iterations = WITNESS_ITERATIONS)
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
            iterations: Int = params.alnsIterations,
        ): MinimizeResult {
            val inner = localSearch()
            val base = localParams()
            val local = base.copy(
                cancellation = base.cancellation or stop,
                maxInstructions = instructions?.let { minOf(it, params.localSearch.maxInstructions ?: it) }
                    ?: params.localSearch.maxInstructions,
            )
            if (!hasDiscreteVars) {
                return when (val found = downgradeHeuristic(inner.solve(local))) {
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
                    repairOperators = BacktrackRepair.Defaults, maxIterations = iterations,
                )
                alns.minimize(objective, local)
            }
        }

        fun worker(arm: Int, objective: LinearObjective?, slot: PortfolioWorkerSlot): PortfolioWorker = when (arm) {
            0 -> PortfolioWorker.of(
                "${armPrefix(0)}+exact-nra",
                0,
                exactBacktrack().session(),
                backtrackParams(),
                objective,
            )
                .bindEvidence(ModelIdentity.of(model.source, objective))
            1 -> PortfolioWorker.of(
                "${armPrefix(1)}+exact-nra", 1, localSearch().session(), localParams(), objective,
                withInstructionBudget = { p, units ->
                    p.copy(maxInstructions = minOf(units, p.maxInstructions ?: units))
                })
                .bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
            2 -> retainedAlns(objective, slot)
            else -> error("unknown polynomial arm")
        }

        @Suppress("ReturnCount")
        private fun retainedAlns(objective: LinearObjective?, slot: PortfolioWorkerSlot): PortfolioWorker {
            val inner = localSearch()
            val session = slot.own(inner.session())
            val local = localParams()
            if (!hasDiscreteVars && objective == null) {
                return PortfolioWorker.ofSolve("${armPrefix(2)}+exact-nra", 2, countsInstructions = true,
                    resumable = { session.resumableSolve(local) },
                ) { stop, instructions ->
                    alns(stop, instructions)
                }.bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
            }
            val driver = Alns(inner, session = session, backtrack = if (hasDiscreteVars) exactBacktrack() else null,
                backtrackParams = alnsBacktrackParams(local), repairOperators = BacktrackRepair.Defaults,
                maxIterations = if (objective == null) WITNESS_ITERATIONS else params.alnsIterations,
                rng = kotlin.random.Random(params.localSearch.randomSeed ?: 0))
            if (objective !=
                null) return PortfolioWorker.ofMinimize("${armPrefix(2)}+exact-nra", 2, countsInstructions = true,
                resumable = { driver.resumable(objective, local) }) { _, _, stop, instructions ->
                sequenceOf(downgradeHeuristic(alnsMinimize(objective, stop, instructions)))
            }.bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
            val probeObjective = LinearObjective(intCoefficients = LongArray(finite.numIntVars) { 1L })
            return PortfolioWorker.ofSolve("${armPrefix(2)}+exact-nra", 2, countsInstructions = true,
                resumable = { PolynomialAlnsSolve(driver.resumable(probeObjective, local)) },
            ) { stop, instructions ->
                alns(stop, instructions)
            }.bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
        }

        override fun close() = Unit
    }

    /** Exact transcendental nonlinear real worker lane. */
    @Suppress("TooManyFunctions")
    class Transcendental(
        private val source: TranscendentalProblem,
        private val params: TranscendentalTheoryParams,
        private val engine: FiniteEngine,
        private val binding: EngineInvocation? = null,
        private val composition: SharedTranscendentalModel? = null,
    ) : NonlinearRealWorkerAdapter(), ExactNeighborhoodCompletion {
        private val started = TimeSource.Monotonic.markNow()
        private val external = params.timeout.withAccounting(params.cancellation) or params.cancellation
        private val nodeBudget = params.nodeBudget ?: params.strategy.backtrack.nodeBudget
            ?: params.strategy.localSearch.nodeBudget
        private var nativeService: TranscendentalTheoryService? = null
        private var closed = false
        private val service: TranscendentalTheoryService get() {
            check(!closed) { "transcendental worker is closed" }
            return nativeService ?: TranscendentalTheoryService(
                source, external, params.maximumWork, params.maximumBits,
                PolynomialLimits(params.maximumDenseCoefficients, params.maximumMatrixCells)).also {
                nativeService = it
            }
        }
        private var closedWork = 0L
        private var closedDecline = false
        internal val stop = external or ExecutionControl { service.exhausted || nodeBudget?.exhausted() == true }
        internal val root = assumptions()
        private var strategyStats = SolveStats.EMPTY
        private var decisions = 0L
        private val finiteCompletion: FiniteTranscendentalWorker? by lazy {
            composition?.let { FiniteTranscendentalWorker(it, service, params, root, stop, ::capture) }
        }

        private fun assumptions(): TranscendentalCondition {
            val backend = when (engine) {
                FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> params.strategy.backtrack.assumptions
                FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS -> params.strategy.localSearch.assumptions
                FiniteEngine.MIXED -> Assumptions.None
            }
            val pins = backend.mergedWith(params.strategy.assumptions)
            val integers = pins.ints.map { (id, value) ->
                require(id in source.integerCoordinates.indices) { "integer assumption id out of range" }
                source.integerCoordinates[id] to BigFraction.ofLong(value)
            }.toMap()
            fun realBounds(values: Map<Int, BigFraction>) = values.mapKeys { (id, _) ->
                require(id in source.realCoordinates.indices) { "real assumption id out of range" }
                source.realCoordinates[id]
            }
            return TranscendentalCondition(
                PolynomialCondition(
                    pins.bools, integers + realBounds(params.realLower), integers + realBounds(params.realUpper),
                ),
                params.strictRealLower.map { source.realCoordinates[it] }.toSet(),
                params.strictRealUpper.map { source.realCoordinates[it] }.toSet(),
            )
        }

        fun execute(): TranscendentalTheoryExecution {
            check(!closed) { "transcendental worker is closed" }
            val result = finiteCompletion?.solve(engine)?.let {
                strategyStats = it.stats
                when (it) {
                    is SolveResult.Sat -> OpenTheoryResult.Sat(TranscendentalAssignment(it.assignment), it.stats)
                    is SolveResult.Unsat -> OpenTheoryResult.Unsat(it.stats)
                    is SolveResult.Unknown -> OpenTheoryResult.Unknown(it.reason, it.stats)
                }
            } ?: when (engine) {
                FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> search()
                FiniteEngine.LOCAL_SEARCH -> walk(false)
                FiniteEngine.ALNS -> walk(true)
                FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
            }
            val elapsed = started.elapsedNow().inWholeMilliseconds
            val stats = strategyStats.copy(
                run = RunStats("transcendental-${engine.id}", elapsed, params.timeout()),
                search = strategyStats.search.copy(nodes = SumResult(strategyStats.search.nodes.sum + decisions)),
            )
            val published = when (val finished = result) {
                is OpenTheoryResult.Sat -> finished.copy(stats = stats)
                is OpenTheoryResult.Unsat -> finished.copy(stats = stats)
                else -> OpenTheoryResult.Unknown(reason(), stats)
            }
            return TranscendentalTheoryExecution(published, service.work, service.representationDeclined)
        }

        val nativeWork: Long get() = nativeService?.work ?: closedWork
        val representationDeclined: Boolean get() = nativeService?.representationDeclined ?: closedDecline

        override fun close() {
            if (closed) return
            closed = true
            closedWork = nativeWork
            closedDecline = representationDeclined
            nativeService = null
        }

        fun worker(arm: Int, slot: PortfolioWorkerSlot): PortfolioWorker {
            finiteCompletion?.let { return it.worker(arm, slot, requireNotNull(binding).model) }
            val worker = if (arm == 0) {
                PortfolioWorker.ofSolve("${armPrefix(arm)}+exact-transcendental", arm, resumable = {
                    completeHandle()
                }) { global, _ ->
                    completeHandle().use { requireNotNull(it.runSlice(global, Long.MAX_VALUE, -1)) }
                }
            } else exactNeighborhoodWorker(
                "${armPrefix(arm)}+exact-transcendental", arm, armFamily(arm),
                objective = null, lifetime = external or params.strategy.localSearch.cancellation,
                timeout = params.timeout, exhausted = {
                    service.exhausted || nodeBudget?.allowance?.exhausted() == true
                },
                open = { neighborhood(arm == 2) },
            )
            return worker.bindEvidence(requireNotNull(binding).model, provesResults = arm == 0)
        }

        internal fun completeHandle(
            condition: TranscendentalCondition = root,
            controls: BacktrackParams = params.strategy.backtrack,
            capture: (TranscendentalWitness) -> Sample = ::capture,
        ): ResumableSolve {
            check(!closed) { "transcendental worker is closed" }
            finiteCompletion?.let { return it.completeHandle(condition, controls, capture) }
            val depth = TranscendentalSplitDepth(params.maximumDepth)
            val precision = TranscendentalComparisonPrecision()
            var recheckRoot = true
            return DeepeningSolve(minOf(controls.maxDecisions, controls.maxInstructions ?: Long.MAX_VALUE),
                stopped = { stop() || controls.cancellation() },
                deepen = {
                    val deepenedDepth = depth.deepen()
                    val deepenedPrecision = precision.deepen()
                    recheckRoot = deepenedPrecision
                    deepenedDepth || deepenedPrecision
                }) { decisions ->
                traversal(condition, controls.copy(maxDecisions = decisions), capture, depth, precision, recheckRoot)
            }
        }

        private fun traversal(
            condition: TranscendentalCondition,
            controls: BacktrackParams,
            capture: (TranscendentalWitness) -> Sample,
            depth: TranscendentalSplitDepth,
            precision: TranscendentalComparisonPrecision,
            recheckRoot: Boolean,
        ): ResumableSolve {
            val startingDecisions = decisions
            val startingWork = nativeWork
            val branchObserver = controls.branchObserver.takeIf { condition.objective != null }
            return object : ResumableSolve, ReseedGuard {
                override val canReseed: Boolean get() = false
                private var closed = false
                private var result: SolveResult? = null
                private var global = ExecutionControl.Never
                private var deadline = ExecutionControl.Never
                private var end = Long.MAX_VALUE
                private val lifetime = stop or controls.cancellation or ExecutionControl { global() }
                private var component: TranscendentalSearchComponent? = null
                private var session: SearchSession? = null
                private var run: SearchRun? = null

                private fun openTraversal(rootUnknown: Boolean = false) {
                    component = TranscendentalSearchComponent(
                        source, service, condition, depth, rootUnknown, precision = precision,
                    )
                    session = SearchSession(listOf(requireNotNull(component)),
                        cancellation = lifetime, branchers = listOf(requireNotNull(component)))
                    run = requireNotNull(session).openRun(
                        source.boolCount,
                        SearchSolveParams(minOf(controls.maxDecisions, controls.maxInstructions ?: Long.MAX_VALUE)),
                        decisionBudget = SearchDecisionBudget {
                            if (nodeBudget?.allowance?.exhausted() == true) false else {
                                nodeBudget?.allowance?.spend()
                                true
                            }
                        },
                        observer = object : SearchBranchAttemptObserver {
                            override fun onAttempt(decision: SearchDecision, context: SearchContext) {
                                branchObserver?.onAttempt(decision, context)
                            }

                            override fun onCommit(decision: SearchDecision, decisionLevel: Int) {
                                decisions++
                                branchObserver?.onCommit(decision, decisionLevel)
                            }
                        },
                        nodePolicy = object : SearchNodePolicy {
                            override fun beforeBranch(context: SearchContext): SearchNodeDisposition =
                                if (deadline() ||
                                    work >= end) SearchNodeDisposition.Pause else SearchNodeDisposition.Expand
                        },
                    ).also { it.pauseBeforeDecision = { deadline() || work >= end } }
                }
                override val isDone: Boolean get() = result != null
                override val stats: SolveStats get() = SolveStats.EMPTY.copy(
                    search = SearchStats(nodes = SumResult((decisions - startingDecisions).toDouble())))
                override val work: Long get() {
                    val spent = nativeWork - startingWork
                    return spent + minOf(decisions - startingDecisions, Long.MAX_VALUE - spent)
                }

                override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
                    result?.let { return it }
                    check(!closed) { "transcendental traversal is closed" }
                    this.global = global
                    if (lifetime()) return finish(SolveResult.Unknown(terminationReason(), stats))
                    if (sliceNodes == 0L || sliceMillis == 0L) return null
                    deadline = if (sliceMillis == Long.MAX_VALUE) ExecutionControl.Never
                    else ExecutionControl.after(sliceMillis.milliseconds)
                    end = if (sliceNodes < 0) Long.MAX_VALUE else work + minOf(sliceNodes, Long.MAX_VALUE - work)
                    return try {
                        if (run == null) {
                            if (depth.deepened && !recheckRoot) openTraversal(rootUnknown = source.boolCount == 0)
                            else if (source.boolCount == 0) {
                                val checked = service.check(condition, lifetime, comparisonPrecision = precision)
                                when (checked) {
                                    is TranscendentalCheckResult.Witness -> return finish(SolveResult.Sat(
                                        capture(checked.value), stats))
                                    TranscendentalCheckResult.Refuted -> return finish(SolveResult.Unsat(stats = stats))
                                    TranscendentalCheckResult.Unknown -> {
                                        if (lifetime()) return finish(SolveResult.Unknown(terminationReason(), stats))
                                        openTraversal(rootUnknown = true)
                                    }
                                }
                            } else openTraversal()
                        }
                        when (val event = requireNotNull(run).next()) {
                            is SearchRunEvent.Satisfied -> {
                                val key = requireNotNull(component).witnessKey
                                val witnessVal = requireNotNull(event.model.valueOf(key))
                                finish(SolveResult.Sat(capture(witnessVal), stats))
                            }
                            SearchRunEvent.Exhausted -> finish(SolveResult.Unsat(stats = stats))
                            SearchRunEvent.Paused -> null
                            else -> finish(SolveResult.Unknown(terminationReason(), stats))
                        }
                    } finally {
                        this.global = ExecutionControl.Never
                        deadline = ExecutionControl.Never
                    }
                }
                private fun terminationReason(): TerminationReason =
                    if (global() && !stop() && !controls.cancellation()) {
                        TerminationReason.Cancelled
                    } else reason()

                private fun finish(value: SolveResult): SolveResult = value.also { result = it }
                override fun close() {
                    if (closed) return
                    closed = true
                    run = null
                    session = null
                    component = null
                    global = ExecutionControl.Never
                    deadline = ExecutionControl.Never
                }
            }
        }

        private fun search(): OpenTheoryResult = completeHandle().use { handle ->
            when (val result = requireNotNull(handle.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1))) {
                is SolveResult.Sat -> OpenTheoryResult.Sat(TranscendentalAssignment(result.assignment), result.stats)
                is SolveResult.Unsat -> OpenTheoryResult.Unsat(result.stats)
                is SolveResult.Unknown -> OpenTheoryResult.Unknown(result.reason, result.stats)
            }
        }

        private fun neighborhood(adaptive: Boolean): ExactNeighborhood {
            val local = params.strategy.localSearch
            val moves = if (adaptive) minOf(local.maxFlips, params.strategy.alnsIterations.toLong()) else local.maxFlips
            return ExactNeighborhood(source.boolCount, initialCenters(), this,
                coordinateValues = { sample -> centers(sample) }, adaptive = adaptive, seed = local.randomSeed ?: 0,
                nodeBudget = nodeBudget?.allowance, maximumMoves = moves,
                maximumInstructions = local.maxInstructions ?: Long.MAX_VALUE, nativeWork = { service.work })
        }

        private fun walk(adaptive: Boolean): OpenTheoryResult = neighborhood(adaptive).use { neighborhood ->
            neighborhood.advance(stop or params.strategy.localSearch.cancellation, Long.MAX_VALUE)
            val result = neighborhood.solveResult(reason())
            strategyStats = strategyStats.mergedWith(result.stats)
            if (result is SolveResult.Sat) {
                OpenTheoryResult.Sat(TranscendentalAssignment(result.assignment), result.stats)
            } else OpenTheoryResult.Unknown(reason(), SolveStats.EMPTY)
        }

        override fun check(
            condition: ExactNeighborhoodCondition,
            cancellation: ExecutionControl,
        ): ExactNeighborhoodResult {
            require(condition.cutoff == null) { "transcendental satisfaction has no objective cutoff" }
            val pins = root.rational
            if (condition.bools.any { (id, value) -> pins.bools[id]?.let { it != value } == true }) {
                return ExactNeighborhoodResult.Refuted
            }
            fun intersection(
                current: Map<Int, BigFraction>, fixed: Map<Int, BigFraction>, lower: Boolean,
            ): Map<Int, BigFraction> {
                val result = current.toMutableMap()
                for ((id, value) in fixed) {
                    val previous = result[id]
                    if (previous == null || if (lower) value > previous else value < previous) result[id] = value
                }
                return result
            }
            val lower = intersection(condition.lower, pins.lower, true)
            val upper = intersection(condition.upper, pins.upper, false)
            val scoped = TranscendentalCondition(PolynomialCondition(condition.bools + pins.bools, lower, upper),
                root.lowerStrict.filter { lower[it] == pins.lower[it] }.toSet(),
                root.upperStrict.filter { upper[it] == pins.upper[it] }.toSet())
            return when (val result = service.check(scoped, cancellation)) {
                is TranscendentalCheckResult.Witness -> ExactNeighborhoodResult.Witness(capture(result.value))
                TranscendentalCheckResult.Refuted -> ExactNeighborhoodResult.Refuted
                TranscendentalCheckResult.Unknown -> ExactNeighborhoodResult.Undecided
            }
        }

        internal fun capture(witness: TranscendentalWitness): Sample {
            val integers = witness.integers
            val reals = witness.reals
            val approximate = DoubleArray(reals.size) { id ->
                reals[id].approximate()
            }
            val finite = if (integers.all { it.fitsLong() }) {
                LongArray(integers.size) { integers[it].toLongExact() }
            } else longArrayOf()
            return Sample(witness.bools, finite,
                approximate, exactInts = integers, symbolicReals = reals,
                exactReals = reals.mapNotNull { it.rational }.takeIf { it.size == reals.size },
                algebraicReals = reals.mapNotNull { it.algebraic }.takeIf { it.size == reals.size }).also { sample ->
                binding?.let {
                    sample.witnessCertificate = EvidenceCertificate.published(
                        CompletedEnginePublication.Witness(it, sample, null))
                }
            }
        }

        private fun centers(sample: Sample): List<BigFraction> {
            val values = MutableList(source.numericCount) { BigFraction.ZERO }
            source.integerCoordinates.forEachIndexed { id, coordinate ->
                values[coordinate] = BigFraction.of(sample.exactIntValue(id), BIG_ONE)
            }
            source.realCoordinates.forEachIndexed { id, coordinate ->
                values[coordinate] = sample.symbolicReals?.get(id)?.rational
                    ?: BigFraction.ofDouble(sample.approximateRealValue(id)) ?: BigFraction.ZERO
            }
            return values
        }

        private fun initialCenters(): List<BigFraction> {
            val values = MutableList(source.numericCount) { BigFraction.ZERO }
            val pending = ArrayDeque<TranscendentalFormula>()
            pending.addLast(source.formula)
            while (pending.isNotEmpty() && !stop()) {
                when (val node = pending.removeLast()) {
                    is TranscendentalFormula.And -> pending.addAll(node.operands)
                    is TranscendentalFormula.Atom -> if (node.relation == PolynomialRelation.EQ) {
                        for ((target, value) in listOf(node.left to node.right, node.right to node.left)) {
                            if (target is TranscendentalExpression.Variable &&
                                value is TranscendentalExpression.Constant) {
                                values[target.id.index] = BigFraction.of(value.value.numerator, value.value.denominator)
                            }
                        }
                    }
                    else -> Unit
                }
            }
            for (id in values.indices) {
                val lower = root.rational.lower[id]
                val upper = root.rational.upper[id]
                if (lower != null && lower == upper) values[id] = lower
                else if (lower != null && values[id] <= lower) values[id] = lower + BigFraction.ONE
                else if (upper != null && values[id] >= upper) values[id] = upper - BigFraction.ONE
            }
            return values
        }

        internal fun reason(): TerminationReason = when {
            params.timeout() -> TerminationReason.Timeout
            params.cancellation() -> TerminationReason.Cancelled
            (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) &&
                params.strategy.localSearch.cancellation() -> TerminationReason.Cancelled
            (engine == FiniteEngine.BACKTRACK || engine == FiniteEngine.FIXED || engine == FiniteEngine.MIXED) &&
                params.strategy.backtrack.cancellation() -> TerminationReason.Cancelled
            else -> TerminationReason.BudgetExhausted
        }
    }
}

internal fun quadraticAssumptions(params: PolynomialTheoryParams, engine: FiniteEngine): Assumptions {
    val cp = params.strategy.backtrack.assumptions.mergedWith(params.strategy.assumptions)
    val ls = params.strategy.localSearch.assumptions.mergedWith(params.strategy.assumptions)
    if (engine == FiniteEngine.MIXED) {
        require(cp == ls) {
            "quadratic mixed workers require the same invocation assumptions"
        }
    }
    return (if (engine == FiniteEngine.LOCAL_SEARCH || engine == FiniteEngine.ALNS) ls else cp).snapshot()
}
