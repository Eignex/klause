package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.CpSatisfactionTraversal
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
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
import com.eignex.klause.portfolio.PortfolioWorkerSlot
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
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCompletion
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.neighborhood.ExactNeighborhoodResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.objective.quadraticBoxBound
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.open.publishedDouble
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.result.QuadraticCertificate
import com.eignex.klause.solver.result.QuadraticClaim
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticObjectiveBound
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.search.FiniteFactorEnforcement
import com.eignex.klause.solver.search.FiniteFactorEnforcer
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialSearchComponent
import com.eignex.klause.theory.qfnra.PolynomialTheoryInvocation
import com.eignex.klause.theory.qfnra.QfNraReason
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runAll
import com.eignex.util.numbers.BigFraction

/**
 * Unified worker adapter for nonlinear real theories (quadratic objectives and exact polynomials),
 * sharing portfolio arm mapping, finite baking, heuristic downgrading, and resource lifecycle across
 * both worker lanes.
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
