package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.CpSatisfactionTraversal
import com.eignex.klause.backtrack.PreparingSatisfaction
import com.eignex.klause.backtrack.SearchOutcome
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.randomValue
import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.Completion
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.localSearchSupports
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.meta.alns.Alns
import com.eignex.klause.meta.alns.BacktrackRepair
import com.eignex.klause.meta.alns.NeighborhoodAllowance
import com.eignex.klause.meta.alns.NeighborhoodAlns
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodRepair
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.meta.alns.alnsNativeInstructions
import com.eignex.klause.portfolio.LocalSearchArm
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.labelPrefix
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.execution.finitePins
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CompletedEnginePublication
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceCertificate
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.quadraticBoxBound
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryRequest
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.SharedPolynomialModel
import com.eignex.klause.solver.plan.arm
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.search.FiniteFactorEnforcement
import com.eignex.klause.solver.search.FiniteFactorEnforcer
import com.eignex.klause.solver.search.SearchCandidateHints
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourcePoint
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialSearchComponent
import com.eignex.klause.theory.qfnra.PolynomialTheoryInvocation
import com.eignex.klause.theory.qfnra.QfNraReason
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/**
 * Worker lanes for nonlinear real theories (quadratic objectives and exact polynomials), sharing finite baking and
 * heuristic downgrading.
 */
internal object NonlinearRealWorkerAdapter {
    fun bakeFinite(plan: PreparedSourcePlan, finite: Problem, stop: ExecutionControl): BakedProblem =
        plan.finiteFactorProjections?.let { selected ->
            finite.bake(selected.forEngineView(finite), stop)
        } ?: finite.bake(stop)

    fun downgradeHeuristic(result: SolveResult): SolveResult = when (result) {
        is SolveResult.Unsat -> SolveResult.Unknown(TerminationReason.BudgetExhausted, result.stats)
        else -> result
    }

    fun downgradeHeuristic(result: MinimizeResult): MinimizeResult = when (result) {
        is MinimizeResult.Optimal -> MinimizeResult.BestFound(
            result.sample, result.objective, TerminationReason.BudgetExhausted, result.stats,
        )
        is MinimizeResult.Infeasible -> MinimizeResult.Unknown(TerminationReason.BudgetExhausted, result.stats)
        else -> result
    }

    /** Exact quadratic-objective nonlinear real worker lane. */
    @Suppress("TooManyFunctions")
    class Quadratic(
        private val request: PolynomialTheoryRequest,
        private val model: SharedPolynomialModel,
        objective: QuadraticObjectiveSpec,
        sense: ObjectiveSense,
        private val params: PolynomialTheoryParams,
        native: QuadraticNativeScope,
        engine: FiniteEngine,
        private val tuning: EngineTuning = EngineTuning.DEFAULT,
    ) : QuadraticWorker(
        "exact-quadratic", "quadratic", request.preparedPlan, objective, sense, limitSense = sense,
        gapTolerance = request.gapTolerance, params, native, engine,
    ) {
        private val completion = QuadraticBranchCompletion(
            request, model, objective, sense, params, native, tuning,
        )
        private val finite = bakeFinite(request.preparedPlan, model.finite, native.polynomial)
        private val sourceBoolCount = request.problem.sourceBoolCount
        private val sourceRealCount = request.problem.sourceRealCount
        private var incomplete = false
        private var repairPoint: QuadraticIncumbent? = null
        private var rootPrepared = false
        override var traversal: QuadraticTraversalCursor? = null
        private var preparationWork = 0L
        override val algebraic: AlgebraicArithmetic get() = completion.algebraic
        private val repairCompletion = NeighborhoodRepair { condition, cancellation ->
            repairNeighborhood(condition, cancellation)
        }

        private fun prepare() {
            if (rootPrepared) return
            val before = native.work
            try {
                quadraticBoxBound(model.source, objective, assumptions, sense,
                    completion.algebraic.arithmetic::step)?.let {
                    val value = completion.algebraic.rational(it.first)
                    if (!native.stopped) ledger.boundRoot(value, false, QuadraticEngineDerivation.Box(it.second))
                }
                rootPrepared = true
            } finally {
                preparationWork += minOf((native.work - before).coerceAtLeast(0), Long.MAX_VALUE - preparationWork)
            }
        }

        override fun ready(): Boolean {
            if (scope == null) return false
            prepare()
            return true
        }

        override fun countedWork(): Long =
            preparationWork + minOf(traversal?.work ?: 0L, Long.MAX_VALUE - preparationWork)

        override fun complete(): QuadraticOptimizationResult {
            while (terminal == null && !native.stopped) advanceComplete(ExecutionControl.Never, Long.MAX_VALUE, -1)
            return terminal ?: partial()
        }

        override fun advanceComplete(global: ExecutionControl, millis: Long, work: Long) {
            if (scope == null || native.stopped) {
                terminal = partial()
                return
            }
            prepare()
            readIncumbent()?.let { ledger.accept(it) }
            val stop = params.strategy.backtrack.cancellation.withAccounting(native.polynomial) or native
                .polynomial or global
            if (ledger.closeGap(stop)) return
            val cursor = traversal ?: QuadraticTraversalCursor(
                finite,
                params.strategy.backtrack.copy(
                    assumptions = assumptions,
                    cancellation = params.strategy.backtrack.cancellation
                        .withAccounting(native.polynomial) or native.polynomial,
                    minHammingDistance = 0,
                    recentWindow = 0,
                ),
                sink,
                { native.work },
                complete = { sample, cancellation -> completion.prepare(sample, condition(sample), cancellation) },
                tuning = tuning,
            ).also { traversal = it }
            val event = cursor.advance(global, millis, work) { result ->
                when (result) {
                    is QuadraticBranchResult.Optimal -> {
                        ledger.accept(result.incumbent)
                        ledger.record(result.limit, true, result.proof)
                    }
                    is QuadraticBranchResult.Limit -> {
                        ledger.accept(result.incumbent)
                        ledger.record(result.limit, false, result.proof)
                    }
                    is QuadraticBranchResult.Unbounded -> {
                        ledger.accept(result.incumbent)
                        if (!stop()) terminal = ledger.unbounded(result.proof)
                    }
                    is QuadraticBranchResult.Infeasible -> ledger.record(result.proof)
                    QuadraticBranchResult.Unknown -> incomplete = true
                }
                if (terminal == null) ledger.closeGap(stop)
                terminal == null
            }
            if (terminal != null) return
            if (event is SearchOutcome.Exhausted && !event.indeterminate && !incomplete && !stop()) {
                terminal = ledger.completed(stop)
            } else if (event != null || stop()) terminal = partial()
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

        override fun openLocalSearch(lsArm: LocalSearchArm?): InstructionSlicedSearch {
            prepare()
            val controls = params.strategy.localSearch
            val stop = neighborhoodStop()
            val sourceModel = request.preparedPlan.factorProjections?.forEngineView(model.source)?.let {
                LocalSearchModel.open(model.source, it)
            } ?: LocalSearchModel.open(model.source)
            val usesSource = localSearchSupports(sourceModel, completes = true)
            val searchModel = if (usesSource) sourceModel else LocalSearchModel.of(finite)
            val recipe = lsArm?.let(LocalSearchCatalog::recipe) ?: LocalSearchCatalog.leadRecipe(
                searchModel.problem,
                optimizing = true,
                preferNonlinear = true,
                linearObjective = false,
            )
            val candidateCompletion = CandidateCompletion { candidate, cancellation ->
                readIncumbent()?.let { ledger.accept(it, heuristic = true) }
                val before = native.work
                val checked = completion.check(candidate, condition(candidate), cancellation)
                val work = alnsNativeInstructions((native.work - before).coerceAtLeast(0L)).coerceAtLeast(1L)
                val point = when (checked) {
                    is QuadraticBranchResult.Optimal -> checked.incumbent
                    is QuadraticBranchResult.Limit -> checked.incumbent
                    is QuadraticBranchResult.Unbounded -> checked.incumbent
                    is QuadraticBranchResult.Infeasible -> return@CandidateCompletion Completion.Refuted(work = work)
                    QuadraticBranchResult.Unknown -> return@CandidateCompletion Completion.Undecided(work = work)
                }
                ledger.accept(point, heuristic = true)
                val witness = if (usesSource) {
                    point.sample
                } else {
                    candidate.copy().also { it.completedSourceWitness = point.sample }
                }
                Completion.Witness(witness, work)
            }
            val lsEngine = recipe.engine(searchModel, candidateCompletion, tuning.localSearch)
            val lsParams = controls.copy(
                assumptions = assumptions,
                cancellation = stop,
                onEvent = null,
                nodeBudget = controls.nodeBudget ?: params.strategy.backtrack.nodeBudget,
            ).withLifetimeCancellation(stop)
            return lsEngine.resumable(objective.localSearchObjective(sense), lsParams)
        }

        override fun openNeighborhood(): NeighborhoodAlns {
            prepare()
            val controls = params.strategy.localSearch
            val stop = neighborhoodStop()
            val centers = completion.pointFixings.under(emptyMap(), completion.algebraic.arithmetic::step)
            val maximum = params.strategy.alnsIterations.toLong()
            val allowance = NeighborhoodAllowance(maximum, controls.moveLimit, controls.nodeBudget?.allowance)
            val total = sourceBoolCount + model.source.numIntVars + sourceRealCount
            return NeighborhoodAlns(
                boolCount = 0,
                centers = emptyList(),
                repair = repairCompletion,
                seed = controls.randomSeed ?: 0L,
                allowance = allowance,
                nativeWork = { native.work },
                coordinateCount = total,
                releaseProposal = { released, radius, random ->
                    readIncumbent()?.let { ledger.accept(it, heuristic = true) }
                    val current = ledger.incumbent?.sample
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
                    val scopedCenters = completion.pointFixings.under(pins + assumptions.bools) {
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
                    NeighborhoodCondition(pins, lower, upper)
                },
                acceptWitness = {
                    val point = requireNotNull(repairPoint)
                    val improved = ledger.improves(point)
                    ledger.accept(point, heuristic = true)
                    improved
                },
                statsBackend = "quadratic-alns",
            )
        }

        override fun neighborhoodStop(): ExecutionControl =
            params.strategy.localSearch.cancellation.withAccounting(native.polynomial) or native.polynomial

        private fun repairNeighborhood(
            neighborhood: NeighborhoodCondition,
            cancellation: ExecutionControl,
        ): NeighborhoodResult {
            repairPoint = null
            var repair = assumptions
            for ((id, value) in neighborhood.bools) {
                if (assumptions.boolValueOrNull(id)?.let { it != value } == true) return NeighborhoodResult.Refuted
                repair = repair.withBool(id, value)
            }
            for (id in 0 until model.source.numIntVars) {
                val value = neighborhood.lower[id]
                if (value != null && value == neighborhood.upper[id]) {
                    val finiteVal = checkNotNull(value.toLongExactOrNull())
                    if (assumptions.intValueOrNull(id)?.let { it != finiteVal } ==
                        true) return NeighborhoodResult.Refuted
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
            val cursor = CpSatisfactionTraversal(
                finite, controls, sink, LpSolveContext.Production.copy(tuning = tuning.lpEngine),
                tuning = tuning.backtrack,
            )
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
                                QuadraticBranchResult.Unknown -> return NeighborhoodResult.Undecided
                            }
                            if (point != null) {
                                if (repairPoint?.let { ledger.better(point.value, it.value) } != false) {
                                    repairPoint = point
                                }
                            }
                        }
                        is SearchOutcome.Exhausted -> return repairPoint?.let {
                            NeighborhoodResult.Witness(it.sample)
                        }
                            ?: if (event.indeterminate) {
                                NeighborhoodResult.Undecided
                            } else NeighborhoodResult.Refuted
                        is SearchOutcome.BudgetCapped, null -> return NeighborhoodResult.Undecided
                    }
                }
                return NeighborhoodResult.Undecided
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
        private val tuning: EngineTuning = EngineTuning.DEFAULT,
    ) {
        private val cancellation = cancellation or ExecutionControl {
            invocation.workExhausted || invocation.lastUnknown?.reason == QfNraReason.ResourceLimit
        }
        private val finite: BakedProblem = bakeFinite(binding.preparedPlan, model.finite, this.cancellation)

        // The polynomial route decides exact semantics, so its LP deductions are certified exactly.
        private fun exactBacktrack() = BacktrackSolver(
            finite, LpSolveContext.Production.copy(tuning = tuning.lpEngine), tuning = tuning.backtrack,
        )
        private val enforcingFactors = model.finiteEnforcingFactors
        private val pointCheck = FinitePointCheck(finite, enforcingFactors)

        private fun certified(sample: Sample): Sample = sample.also {
            val value = binding.linearObjective?.evaluateExact(it)?.toDouble()
            it.witnessCertificate =
                EvidenceCertificate.published(CompletedEnginePublication.Witness(binding, it, value))
        }

        // Searches with the real columns of [fixed] held at their values.
        private fun backtrackParams(
            fixed: Map<Int, BigFraction> = emptyMap(),
        ): BacktrackParams = params.backtrack.withAssumptions(params.assumptions).copy(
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
                    model.service, invocation, model.integerColumns, fixed,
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

        // A complete search for a model that keeps the values of [point], or null where this model holds none of its
        // columns. Presolve may have bounded a real column otherwise than the point did, and then its bounds hold.
        fun extending(point: SourcePoint, slice: ExecutionControl): ResumableSolve? {
            val pins = point.finitePins(finite)
            val reals = point.reals.filter { (id, value) -> model.source.admitsReal(id, value) }
            if (pins.isEmpty && reals.isEmpty()) return null
            return PreparingSatisfaction(
                exactBacktrack(), backtrackParams(reals).copy(assumptions = pins, nativeSat = false),
                containingSlice = slice,
            )
        }

        private fun localParams(): LocalSearchParams = params.localSearch.withAssumptions(params.assumptions).copy(
            cancellation = params.localSearch.cancellation.withAccounting(cancellation) or cancellation,
        )

        private fun localSlice(stop: ExecutionControl, instructions: Long?): LocalSearchParams =
            localParams().let { it.copy(cancellation = it.cancellation or stop).withinInstructions(instructions) }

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

        private val hasDiscreteVars: Boolean = finite.numBoolVars > 0 || finite.numIntVars > 0
        private val realLsModel: SymbolicLocalSearchModel? by lazy {
            if (!hasDiscreteVars && model.source.numRealVars > 0) {
                buildPolynomialRealLocalSearchModel(model, params.assumptions)
            } else null
        }
        private val usesRealLocalSearch: Boolean get() = realLsModel != null

        private fun localSearch(optimizing: Boolean = false, lsArm: LocalSearchArm? = null): LocalSearchSolver =
            (lsArm?.let(LocalSearchCatalog::recipe) ?: LocalSearchCatalog.leadRecipe(finite, optimizing))
                .solver(finite, completion, tuning.localSearch)

        private fun realLocalSearch(
            stop: ExecutionControl = ExecutionControl.Never,
            instructions: Long? = null,
            lsArm: LocalSearchArm? = null,
        ): SymbolicSatisfaction {
            val built = checkNotNull(realLsModel)
            val realCompletion = polynomialRealCompletion(
                model,
                invocation,
                pointCheck,
                params.assumptions,
                enforcingFactors,
                cancellation or stop,
                certified = ::certified,
            )
            val engine = built.searchEngine(realCompletion, tuning.localSearch, optimizing = false, arm = lsArm)
            val runParams = built.searchParams(
                localParams().withinInstructions(instructions),
                params.assumptions,
                localParams().cancellation or stop,
                localParams().nodeBudget,
            )
            return SymbolicSatisfaction(engine, runParams)
        }

        fun solve(engine: FiniteEngine): SolveResult = when (engine) {
            FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> exactBacktrack().solve(backtrackParams())
            FiniteEngine.LOCAL_SEARCH -> downgradeHeuristic(
                if (usesRealLocalSearch) realLocalSearch().solve() else localSearch().solve(localParams()),
            )
            FiniteEngine.ALNS -> alns(cancellation)
            FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
        }

        fun minimize(objective: LinearObjective, engine: FiniteEngine): MinimizeResult {
            require(objective.realCoefficientValues.none { it != 0.0 }) {
                "polynomial optimization requires a finite objective"
            }
            return when (engine) {
                FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> exactBacktrack().minimize(objective, backtrackParams())
                FiniteEngine.LOCAL_SEARCH -> downgradeHeuristic(
                    localSearch(optimizing = true).minimize(objective, localParams()),
                )
                FiniteEngine.ALNS -> downgradeHeuristic(alnsMinimize(objective, cancellation))
                FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
            }
        }

        private fun alns(stop: ExecutionControl, instructions: Long? = null): SolveResult {
            if (!hasDiscreteVars) {
                return downgradeHeuristic(
                    if (usesRealLocalSearch) {
                        realLocalSearch(stop, instructions).open().runToEnd(stop, cancellation) {
                            TerminationReason.BudgetExhausted
                        }
                    } else {
                        localSearch().solve(localSlice(stop, instructions))
                    },
                )
            }
            val objective = LinearObjective(intCoefficients = LongArray(finite.numIntVars) { 1L })
            val result = alnsMinimize(objective, stop, instructions, iterations = WITNESS_ITERATIONS)
            return result.assignment?.let { SolveResult.Sat(it, result.stats) }
                ?: SolveResult.Unknown(TerminationReason.BudgetExhausted, result.stats)
        }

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
            val local = localSlice(stop, instructions)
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

        @Suppress("LongParameterList")
        fun worker(
            strategy: ExecutionStrategy,
            objective: LinearObjective?,
            slot: PortfolioWorkerSlot,
            armId: Int = strategy.arm,
            label: String = "${strategy.labelPrefix}+exact-nra",
            lsArm: LocalSearchArm? = null,
        ): PortfolioWorker = when (strategy) {
            ExecutionStrategy.COMPLETE -> PortfolioWorker.of(
                label,
                armId,
                exactBacktrack().session(),
                backtrackParams(),
                objective,
            )
                .bindEvidence(ModelIdentity.of(model.source, objective))
            ExecutionStrategy.LOCAL_SEARCH -> if (usesRealLocalSearch && objective == null) {
                PortfolioWorker.ofSolve(
                    label,
                    armId,
                    countsInstructions = true,
                    resumable = { realLocalSearch(lsArm = lsArm).open() },
                ) { global, budget ->
                    realLocalSearch(global, budget, lsArm = lsArm).open().runToEnd(global, cancellation) {
                        TerminationReason.BudgetExhausted
                    }
                }.bindEvidence(ModelIdentity.of(model.source, null), provesResults = false)
            } else {
                PortfolioWorker.of(
                    label, armId, localSearch(objective != null, lsArm).session(),
                    localParams(), objective,
                    withInstructionBudget = { p, units -> p.withinInstructions(units) })
                    .bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
            }
            ExecutionStrategy.ALNS -> retainedAlns(objective, slot, armId, label)
            ExecutionStrategy.MIXED -> error("admission supplies participating arms")
        }

        @Suppress("ReturnCount")
        private fun retainedAlns(
            objective: LinearObjective?,
            slot: PortfolioWorkerSlot,
            armId: Int = ExecutionStrategy.ALNS.arm,
            label: String = "${ExecutionStrategy.ALNS.labelPrefix}+exact-nra",
        ): PortfolioWorker {
            if (!hasDiscreteVars && objective == null) {
                if (usesRealLocalSearch) {
                    return PortfolioWorker.ofSolve(
                        label, armId, countsInstructions = true,
                        resumable = { realLocalSearch().open() },
                    ) { stop, instructions ->
                        alns(stop, instructions)
                    }.bindEvidence(ModelIdentity.of(model.source, null), provesResults = false)
                }
                val inner = localSearch()
                val session = slot.own(inner.session())
                val local = localParams()
                return PortfolioWorker.ofSolve(label, armId, countsInstructions = true,
                    resumable = { session.resumableSolve(local) },
                ) { stop, instructions ->
                    alns(stop, instructions)
                }.bindEvidence(ModelIdentity.of(model.source, null), provesResults = false)
            }
            val inner = localSearch()
            val session = slot.own(inner.session())
            val local = localParams()
            val driver = Alns(inner, session = session, backtrack = if (hasDiscreteVars) exactBacktrack() else null,
                backtrackParams = alnsBacktrackParams(local), repairOperators = BacktrackRepair.Defaults,
                maxIterations = if (objective == null) WITNESS_ITERATIONS else params.alnsIterations,
                rng = kotlin.random.Random(params.localSearch.randomSeed ?: 0))
            if (objective !=
                null) return PortfolioWorker.ofMinimize(label, armId, countsInstructions = true,
                resumable = { driver.resumable(objective, local) }) { _, _, stop, instructions ->
                sequenceOf(downgradeHeuristic(alnsMinimize(objective, stop, instructions)))
            }.bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
            val probeObjective = LinearObjective(intCoefficients = LongArray(finite.numIntVars) { 1L })
            return PortfolioWorker.ofSolve(label, armId, countsInstructions = true,
                resumable = { PolynomialAlnsSolve(driver.resumable(probeObjective, local)) },
            ) { stop, instructions ->
                alns(stop, instructions)
            }.bindEvidence(ModelIdentity.of(model.source, objective), provesResults = false)
        }
    }
}

private fun Problem.admitsReal(id: Int, value: BigFraction): Boolean {
    val lower = BigFraction.ofDouble(realLower[id])
    val upper = BigFraction.ofDouble(realUpper[id])
    return (lower == null || lower <= value) && (upper == null || value <= upper)
}

internal fun LocalSearchParams.withinInstructions(instructions: Long?): LocalSearchParams =
    if (instructions == null) this else copy(maxInstructions = minOf(instructions, maxInstructions ?: instructions))

internal fun quadraticAssumptions(params: PolynomialTheoryParams, engine: FiniteEngine): Assumptions {
    val cp = params.strategy.backtrack.assumptions.mergedWith(params.strategy.assumptions)
    val ls = params.strategy.localSearch.assumptions.mergedWith(params.strategy.assumptions)
    if (engine == FiniteEngine.MIXED) {
        require(cp == ls) {
            "quadratic mixed workers require the same invocation assumptions"
        }
    }
    return (if (engine.isWitnessOnly) ls else cp).snapshot()
}
