@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.mapResults
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.ir.IntegralConstants
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.linearRows
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.localSearchSupports
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.relaxation.LpContinuousLocalSupport
import com.eignex.klause.lp.relaxation.lpSeed
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.DEFAULT_RESEED_STALE_THRESHOLD
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioInvocationPolicy
import com.eignex.klause.portfolio.PortfolioTerminalCheck
import com.eignex.klause.portfolio.PortfolioTerminalPublication
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerDescriptor
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SearchSessionClauseBridge
import com.eignex.klause.portfolio.SharedClausePool
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.kind
import com.eignex.klause.portfolio.neighborhoodAlnsWorker
import com.eignex.klause.portfolio.problemProfileOf
import com.eignex.klause.portfolio.routePortfolioPolicy
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.absSourceWitnessContext
import com.eignex.klause.solver.execution.forWorker
import com.eignex.klause.solver.execution.minimizingSourceArmWorker
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.execution.sourceArmWorker
import com.eignex.klause.solver.execution.sourcePool
import com.eignex.klause.solver.execution.withSourceWitness
import com.eignex.klause.solver.execution.within
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.VerifiedIncumbent
import com.eignex.klause.solver.incumbent.refusal
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.linearAuthorityContext
import com.eignex.klause.solver.open.startRefusal
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.selectedFactorProjections
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourceMinimization
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.solver.validation.finite.verifyOpenWitness
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.util.concurrent.Mutex
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toDouble
import com.eignex.util.numbers.toLongExact
import kotlin.concurrent.atomics.AtomicReference
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.math.abs

// The complete theory route runs as one arm on the shared `Portfolio` harness, local-search arms over the source
// columns as the rest. The theory arm pauses at branches and resumes by `openWork` slice, keeping its search
// across segments; optimizing, it is the descent, each round refuting the better of its own incumbent and the
// pool's.
//
// Heuristic arms can offer witnesses but cannot refute the source or close an objective bound.
// Each arm runs on at most one lane at a time.
internal class OpenPortfolio(
    private val model: Problem,
    private val request: OpenTheoryRequest?,
    private val theoryParams: TheoryParams,
    private val localSearchArms: Int = OPEN_LS_ARMS,
    cores: Int = 1,
    private val engine: FiniteEngine = FiniteEngine.MIXED,
    private val sourceObjective: OpenSourceObjective? = null,
    private val publication: SourcePublicationObserver? = null,
    private val preparedPlan: PreparedSourcePlan = requireNotNull(request).preparedPlan,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
    private val sourceArms: List<SourceSolveArm> = emptyList(),
) {
    private val descentVerdict = AtomicReference<OpenTheoryOptimum.Unbounded?>(null)
    private val rationalLimit = AtomicReference<BigFraction?>(null)

    // The proved bound of a descent that closed the declared gap.
    private val gapBound = AtomicReference<BigFraction?>(null)

    private val neighborhoodOnly = engine == FiniteEngine.ALNS
    private val lanes = if (neighborhoodOnly) cores.coerceAtLeast(1) else cores
    private val presolve = request?.presolveCancellation?.phaseCeiling
    private val sourceModel = preparedPlan.originalSource as? Problem ?: model
    private val minimizer = if (request?.objective != null) OpenTheoryMinimizer(request, tuning.lp) else null
    private val objective = minimizer?.objective ?: sourceObjective?.execution
    private val identity = ModelIdentity.of(sourceModel, objective)

    fun execute(cancellation: ExecutionControl): OpenTheoryExecution {
        val stop = if (neighborhoodOnly) cancellation else
            theoryParams.cancellation.includingStop(theoryParams.timeout).includingStop(cancellation)
        theoryParams.startRefusal(preparedPlan, stop)?.let { return incompleteOpenExecution(objective, it) }
        val context = sourceObjective?.context
        val binding = if (objective == null && !neighborhoodOnly) EngineInvocation(preparedPlan, identity)
        else EngineInvocation(preparedPlan, identity, objective,
            scope = context?.scope, condition = context?.scope?.condition)
        val factories = factories(binding, stop)
        if (factories.isEmpty()) return incompleteOpenExecution(objective, TerminationReason.Unsupported)
        val verifier = openWitnessVerifier(sourceModel, objective, context, stop, preparedPlan,
            theoryParams.nodeBudget, tuning.lp, usePreparedProjections = !neighborhoodOnly)
        val evidence = PortfolioEvidence(identity, verifier).bindInvocation(binding, stop)
        val portfolio = PortfolioInvocation(
            preparedPlan.planView, factories, controls(stop), evidence, policy = ::policy,
        )
        if (objective == null) {
            val result = portfolio.use { it.solve(cancellation) }
            check(!neighborhoodOnly || result !is SolveResult.Unsat) {
                "a heuristic neighborhood cannot refute the source"
            }
            return OpenTheoryExecution.Satisfy(result.openResult())
        }
        return portfolio.use { minimize(it, objective, cancellation) }
    }

    private fun controls(stop: ExecutionControl): PortfolioInvocationControls {
        val seed = if (request != null) theoryParams.randomSeed else 0L
        return PortfolioInvocationControls(
            parallelism = lanes,
            seed = seed,
            workerSeed = if (neighborhoodOnly) theoryParams.randomSeed else seed,
            cancellation = stop,
            nodeBudget = theoryParams.nodeBudget,
            reseedStaleThreshold = if (objective != null && !neighborhoodOnly) 0 else DEFAULT_RESEED_STALE_THRESHOLD,
        )
    }

    private fun policy(workers: List<PortfolioWorker>): PortfolioInvocationPolicy {
        if (neighborhoodOnly) return PortfolioInvocationPolicy()
        val share = when {
            request == null -> 0.0
            objective == null -> OPEN_THEORY_SHARE
            else -> OPEN_DESCENT_SHARE
        }
        return routePortfolioPolicy(workers, problemProfileOf(model, optimizing = objective != null),
            completeShare = share, leadWithComplete = request != null && objective == null)
    }

    private fun factories(binding: EngineInvocation, stop: ExecutionControl): List<PortfolioArmFactory> {
        if (neighborhoodOnly) return List(lanes) { alnsFactory(it, binding, stop) }
        val firstSourceArm = if (request != null) 1 else 0
        val firstLocalArm = firstSourceArm + sourceArms.size
        val localSearch = localSearchFactories(firstLocalArm, stop, binding)
        val clausePool = if (request != null && objective == null && model.numBoolVars > 0) {
            SharedClausePool(lock = Mutex(concurrent = lanes > 1), booleanOnly = true)
        } else null
        return buildList {
            if (request != null) {
                add(binding.arm(0, ArmFamily.Backtrack) { slot ->
                    val worker = if (minimizer == null) theoryWorker(request, slot, clausePool)
                    else descentWorker(minimizer, slot, minimizer.objective)
                    worker.bindEvidence(identity)
                })
            }
            sourceArms.forEachIndexed { i, arm ->
                val id = firstSourceArm + i
                add(binding.arm(id, ArmFamily.Backtrack) { slot ->
                    val params = theoryParams.forWorker(slot)
                    val worker = if (objective == null) {
                        sourceArmWorker(arm, id, params, presolve) { invocation ->
                            OpenPointCompletion(sourceModel, params, preparedPlan, tuning.lp, invocation = invocation)
                        }
                    } else {
                        val values = requireNotNull(sourceObjective)
                        minimizingSourceArmWorker(arm, id, params, pool = { pooled ->
                            sourcePool(pooled, objective) { sample ->
                                values.value(sample)?.let { values.minimizedSource(it.source) }
                            }
                        }, presolve = presolve) { invocation ->
                            OpenPointCompletion(sourceModel, params, preparedPlan, tuning.lp, objective, invocation)
                        }
                    }
                    worker.bindEvidence(identity)
                })
            }
            addAll(localSearch)
            if (minimizer != null && engine != FiniteEngine.BACKTRACK &&
                (model.numBoolVars > 0 || model.numIntVars > 0)
            ) {
                add(alnsFactory(firstLocalArm + localSearch.size, binding, stop))
            }
        }
    }

    private fun minimize(
        portfolio: PortfolioInvocation,
        objective: LinearObjective,
        cancellation: ExecutionControl,
    ): OpenTheoryExecution {
        val values = requireNotNull(sourceObjective)
        val incumbents = values.incumbents()
        val accepted: (VerifiedIncumbent<Sample, OpenIncumbentValue>) -> Unit = { point ->
            val value = SourceValue.Rational(point.objective.source)
            publication?.accepted(point.assignment, value, point.version)
        }
        // Nothing attains a limit, so a run that proves one ends without an optimum.
        val terminal = PortfolioTerminalCheck { _, search ->
            val limit = when (search) {
                is DescentSearch -> search.descent.provedLimit
                is SourceMinimization -> search.provedLimit
                else -> null
            } ?: return@PortfolioTerminalCheck null
            val standing = incumbents.exchange.current()?.objective?.execution
            if (standing == null || standing <= limit) return@PortfolioTerminalCheck null
            PortfolioTerminalPublication(Verification.Accepted(Candidate(Unit, Unit))) {
                rationalLimit.store(limit)
            }
        }
        val result =
            portfolio.minimize(cancellation, null, incumbents, if (neighborhoodOnly) null else terminal, accepted)
        if (neighborhoodOnly) {
            check(result !is MinimizeResult.Infeasible) { "a heuristic neighborhood cannot refute the source" }
            return OpenTheoryExecution.Optimize(values.incomplete(result, incumbents))
        }
        return optimumOf(result, objective, incumbents).withEvidence(rationalLimit.load())
    }

    private fun optimumOf(
        result: MinimizeResult,
        objective: LinearObjective,
        incumbents: PortfolioIncumbents<OpenIncumbentValue>,
    ): OpenTheoryOptimum {
        if (result !is MinimizeResult.BestFound) rationalLimit.store(null)
        return when (result) {
            is MinimizeResult.Optimal -> {
                val incumbent = checkNotNull(incumbents.exchange.current())
                OpenTheoryOptimum.Optimal(
                    assignmentOf(incumbent.assignment),
                    incumbent.objective.execution,
                    result.stats,
                    gapBound = gapBound.load(),
                )
            }

            is MinimizeResult.BestFound -> {
                val incumbent = checkNotNull(incumbents.exchange.current())
                val limit = rationalLimit.load()
                if (limit != null && incumbent.objective.execution <= limit) rationalLimit.store(null)
                OpenTheoryOptimum.Bounded(
                    assignmentOf(incumbent.assignment),
                    incumbent.objective.execution,
                    result.reason,
                    result.stats,
                )
            }

            is MinimizeResult.Unbounded -> descentVerdict.load()?.copy(stats = result.stats)
                ?: OpenTheoryOptimum.Unbounded(
                    assignmentOf(result.sample),
                    objective.evaluateExact(result.sample),
                    result.stats,
                )

            is MinimizeResult.Infeasible -> OpenTheoryOptimum.Infeasible(result.stats)

            is MinimizeResult.Unknown -> OpenTheoryOptimum.Bounded(null, null, result.reason, result.stats)
        }
    }

    private fun assignmentOf(sample: Sample): OpenTheoryAssignment = OpenTheoryAssignment.Sampled(sample)

    // The theory exactly as the default open route decides it.
    private fun decide(request: OpenTheoryRequest, params: TheoryParams): OpenTheoryResult =
        (OpenTheoryPipeline.execute(request, params, FiniteEngine.FIXED, 1, null, tuning)
            as OpenTheoryExecution.Satisfy).result

    private fun EngineInvocation.arm(
        id: Int,
        family: ArmFamily,
        descriptor: PortfolioWorkerDescriptor? = null,
        create: (PortfolioWorkerSlot) -> PortfolioWorker,
    ) = PortfolioArmFactory(preparedPlan, id, family,
        binding = { SourceWorkerBinding(this, provesResults = it.permitsSourceProofs) },
        descriptor = descriptor, create = create)

    private fun theoryWorker(
        request: OpenTheoryRequest,
        slot: PortfolioWorkerSlot,
        clausePool: SharedClausePool? = null,
    ): PortfolioWorker {
        lateinit var worker: PortfolioWorker
        worker = PortfolioWorker.ofSolve(
            "theory/${request.route.name.lowercase()}",
            0,
            resumable = {
                theorySlices(request, theoryParams.forWorker(slot), clausePool, slot.index) {
                    worker.evidenceInvocation
                }
            },
        ) { slice, _ ->
            toSolveResult(
                decide(
                    request,
                    theoryParams.forWorker(slot).copy(
                        cancellation = theoryParams.cancellation.includingStop( slot.cancellation )
                            .includingStop( slice, )
                    ),
                ),
                worker.evidenceInvocation
            )
        }
        return worker
    }

    private fun theorySlices(
        request: OpenTheoryRequest,
        params: TheoryParams,
        clausePool: SharedClausePool?,
        origin: Int,
        invocation: () -> EngineInvocation?,
    ): ResumableSolve = object : ResumableSolve {
        private val exchange = clausePool?.let { pool ->
            SearchSessionClauseBridge(
                pool = pool,
                origin = origin,
                sourceBoolCount = model.numBoolVars,
                cancelled = { params.cancellation() || params.timeout() },
            )
        }
        private val search = ResumableOpenTheory(
            OpenTheoryEngine(request, tuning.lp), params,
            clauseExchange = exchange,
        )
        override val isDone: Boolean get() = search.isDone
        override val stats: SolveStats get() = search.stats
        override val work: Long get() = search.work

        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
            search.runSlice(global, sliceMillis, sliceNodes)?.let { toSolveResult(it, invocation()) }

        override fun close() {
            try {
                search.close()
            } finally {
                exchange?.onClose()
            }
        }
    }

    private fun toSolveResult(result: OpenTheoryResult, invocation: EngineInvocation?): SolveResult = when (result) {
        is OpenTheoryResult.Sat -> SolveResult.Sat(result.assignment.toSample(sourceModel, invocation), result.stats)
        is OpenTheoryResult.Unsat -> SolveResult.Unsat(stats = result.stats)
        is OpenTheoryResult.Unknown -> SolveResult.Unknown(result.reason, result.stats)
    }

    private fun descentWorker(
        minimizer: OpenTheoryMinimizer,
        slot: PortfolioWorkerSlot,
        objective: LinearObjective,
    ): PortfolioWorker {
        lateinit var worker: PortfolioWorker
        worker = PortfolioWorker.ofIncumbents("theory/${minimizer.theoryPipeline.name.lowercase()}", 0) { pooled ->
            // Read through the arm's own source, which records the bound that its exhaustion then proves.
            val descent = minimizer.descent(theoryParams.forWorker(slot)) {
                pooled.current()?.let { objective.evaluateExact(it.assignment) }
            }
            DescentSearch(descent) { worker.evidenceInvocation }
        }
        return worker
    }

    private inner class DescentSearch(
        val descent: OpenTheoryMinimizer.Descent,
        private val invocation: () -> EngineInvocation?,
    ) : ResumableSearch {
        override val isDone: Boolean get() = descent.isDone
        override val stats: SolveStats get() = descent.stats
        override val work: Long get() = descent.work

        override fun runSlice(
            global: ExecutionControl,
            sliceMillis: Long,
            sliceNodes: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? {
            val verdict = descent.runSlice(global, sliceMillis, sliceNodes) { assignment, value ->
                val sample = assignment.toSample(sourceModel, invocation())
                onIncumbent(MinimizeResult.BestFound(sample, value.toDouble(), TerminationReason.BudgetExhausted))
            } ?: return null
            if (verdict is OpenTheoryOptimum.Unbounded) descentVerdict.compareAndSet(null, verdict)
            descent.provedGapBound?.let(gapBound::store)
            return when (verdict) {
                is OpenTheoryOptimum.Optimal -> MinimizeResult.Optimal(
                    verdict.assignment.toSample(sourceModel, invocation()),
                    verdict.value.toDouble(),
                    verdict.stats,
                )

                is OpenTheoryOptimum.ExactOptimal -> error("the descent cannot return a nonrational optimum")

                is OpenTheoryOptimum.Infeasible -> MinimizeResult.Infeasible(stats = verdict.stats)

                is OpenTheoryOptimum.Unbounded -> MinimizeResult.Unbounded(
                    verdict.witness.toSample(sourceModel, invocation()),
                    verdict.value.toDouble(),
                    direction = emptyList(),
                    stats = verdict.stats,
                )

                // A round that refuted the pool's bound proved the pool's incumbent optimal: nothing is left to
                // search, whichever arm holds it.
                is OpenTheoryOptimum.Bounded -> MinimizeResult.Unknown(verdict.reason, verdict.stats)
            }
        }

        override fun close() = descent.close()
    }

    private fun alnsFactory(
        armId: Int,
        binding: EngineInvocation,
        stop: ExecutionControl,
    ): PortfolioArmFactory {
        val label = "alns/exact-neighborhood"
        return binding.arm(
            armId, ArmFamily.Lns,
            descriptor = if (neighborhoodOnly) null else PortfolioWorkerDescriptor(
                label = label,
                armId = armId,
                family = ArmFamily.Lns,
                withInstructions = true,
                startAfterIncumbent = true,
                permitsSourceProofs = false,
                evidenceModel = identity,
            ),
        ) { slot ->
            val local = if (neighborhoodOnly) theoryParams.within(slot) else theoryParams.forWorker(slot)
            lateinit var worker: PortfolioWorker
            val adapter = slot.own(
                OpenExactNeighborhood(
                    sourceModel, local, objective, preparedPlan, tuning.lp,
                    invocation = { worker.evidenceInvocation },
                ),
            )
            worker = neighborhoodAlnsWorker(
                label, armId, ArmFamily.Lns, objective, stop,
                timeout = theoryParams.timeout,
                exhausted = { adapter.exhausted },
                declined = { adapter.declined },
            ) {
                adapter.search(slot.seed, maximumImprovementMoves = theoryParams.alnsIterations.toLong())
            }.bindEvidence(identity, provesResults = false)
            worker
        }
    }

    private fun localSearchFactories(
        firstArm: Int,
        cancellation: ExecutionControl,
        binding: EngineInvocation,
    ): List<PortfolioArmFactory> {
        if (engine == FiniteEngine.BACKTRACK || localSearchArms <= 0) return emptyList()
        if (engine != FiniteEngine.LOCAL_SEARCH && model.numIntVars == 0 && model.numBoolVars == 0) {
            return emptyList()
        }
        val wideIntPins = wideIntegerPins(model)
        val modelSelection = preparedPlan.factorProjections?.forEngineView(model)
        val unscorableIds = if (preparedPlan.componentPlan != null && modelSelection != null) {
            model.factors.indices.filterTo(HashSet()) { id ->
                modelSelection.capabilities(id).scoring == ScoringCapability.UNSUPPORTED
            }
        } else emptySet()
        val dropsFactors = wideIntPins.isNotEmpty() || unscorableIds.isNotEmpty()
        val searchProblem = if (!dropsFactors) model else model.withoutExcludedFactors(wideIntPins.keys, unscorableIds)
        val searchModel = if (!dropsFactors) {
            modelSelection?.let { LocalSearchModel.open(model, it) } ?: LocalSearchModel.open(model)
        } else {
            val providers = preparedPlan.factorProjections?.providers
            if (providers != null) {
                LocalSearchModel.open(searchProblem, providers.prepare(searchProblem))
            } else {
                LocalSearchModel.open(searchProblem)
            }
        }
        val sourceCondition = sourceObjective?.context?.scope?.condition
        val hasCondition = sourceCondition != null && sourceCondition.coordinateRestrictionCount > 0L
        val needsCompletion = model.numRealVars > 0 || dropsFactors || hasCondition
        if (!localSearchSupports(searchModel, completes = needsCompletion)) return emptyList()
        val lazySeed = lazy {
            if (dropsFactors || (request != null && objective == null)) return@lazy null
            val seedStop = if (cancellation.workScheduled) cancellation else cancellation or
                ExecutionControl.after(OPEN_SEED_BUDGET)
            model.lpSeed(searchModel.domains, seedStop, tuning.lp)
        }
        val profile = problemProfileOf(model, optimizing = objective != null)
        val armCount = if (request != null && objective == null && lanes <= 1) 1 else localSearchArms
        val recipes = LocalSearchCatalog.diverse(profile.kind, armCount, profile)
        return recipes.mapIndexed { i, recipe ->
            val label = "ls/${recipe.label}"
            binding.arm(
                firstArm + i, ArmFamily.LocalSearch,
                descriptor = PortfolioWorkerDescriptor(
                    label = label,
                    armId = firstArm + i,
                    family = ArmFamily.LocalSearch,
                    withInstructions = true,
                ),
            ) { slot ->
                val start = lazySeed.value
                val local = theoryParams.forWorker(slot)
                val theory = if (needsCompletion) {
                    slot.own(
                        TheoryCompletion(
                            sourceModel, local, preparedPlan, tuning.lp,
                            sourceCondition = sourceCondition.takeIf { hasCondition },
                            wideIntPins = wideIntPins,
                        ),
                    )
                } else null
                var theoryCalls = 0L
                val theoryMoveLimited = theory != null && local.maxFlips in 1L until Long.MAX_VALUE &&
                    local.maxInstructions != null
                val completion = if (theory != null) {
                    val base = if (!hasCondition && !dropsFactors &&
                        objective != null && objective.realCoefficientValues.any { it != 0.0 }
                    ) {
                        slot.own(OptimizingCompletion(model, objective, theory))
                    } else {
                        theory
                    }
                    if (theoryMoveLimited) {
                        CandidateCompletion { candidate, stop ->
                            if (theoryCalls >= local.maxFlips) {
                                Completion.Undecided(work = 0L)
                            } else {
                                base.complete(candidate, stop).also { theoryCalls++ }
                            }
                        }
                    } else base
                } else {
                    null
                }
                val engine = recipe.engine(searchModel, completion, tuning.localSearch, LpContinuousLocalSupport)
                val declined: () -> Boolean = { theory?.declined == true }
                val baseStop = local.cancellation or local.timeout
                val completionStop = if (theoryMoveLimited) {
                    baseStop or ExecutionControl { declined() || theoryCalls >= local.maxFlips }
                } else if (theory != null) {
                    baseStop or ExecutionControl(declined)
                } else {
                    baseStop
                }
                val params = LocalSearchParams(
                    randomSeed = slot.baseSeed + slot.index - firstArm,
                    maxFlips = if (theoryMoveLimited) checkNotNull(local.maxInstructions) else local.maxFlips,
                    maxInstructions = local.maxInstructions,
                    cancellation = completionStop,
                    initialAssignment = start,
                    nodeBudget = slot.nodeBudget,
                )
                val unwrapWide = wideIntPins.isNotEmpty()
                val worker = if (objective == null) {
                    PortfolioWorker.ofSolve(
                        label,
                        firstArm + i,
                        countsInstructions = true,
                        resumable = {
                            val handle = engine.resumableSolve(params).let {
                                if (unwrapWide) it.mapResults(SolveResult::withSourceWitness) else it
                            }
                            if (theory != null) DeclineAwareSolve(handle, declined) else handle
                        },
                    ) { stop, budget ->
                        val result = engine.solve(
                            params.copy(
                                cancellation = params.cancellation.includingStop(stop),
                                maxInstructions = budget?.let { minOf(it, params.maxInstructions ?: it) },
                            ),
                            warm = null,
                        ).let { if (unwrapWide) it.withSourceWitness() else it }
                        if (result is SolveResult.Unknown && declined()) {
                            result.copy(reason = TerminationReason.RepresentationDeclined)
                        } else result
                    }
                } else {
                    PortfolioWorker.ofMinimize(
                        label,
                        firstArm + i,
                        countsInstructions = true,
                        resumable = {
                            val handle = engine.resumable(objective, params).let {
                                if (unwrapWide) UnwrapWitnessSearch(it, objective) else it
                            }
                            if (theory != null) DeclineAwareSearch(handle, declined) else handle
                        },
                    ) { _, warm, stop, budget ->
                        val from = warm?.takeUnless { unwrapWide }?.let { inWindows(it, searchModel) } ?: start
                        engine.improvements(
                            objective,
                            params.copy(
                                cancellation = params.cancellation.includingStop(stop),
                                initialAssignment = from,
                                maxInstructions = budget?.let { minOf(it, params.maxInstructions ?: it) },
                            ),
                            warm = null,
                        ).map { result ->
                            val unwrapped = if (unwrapWide) result.unwrapWitness(objective) else result
                            if (unwrapped is MinimizeResult.Unknown && declined()) {
                                unwrapped.copy(reason = TerminationReason.RepresentationDeclined)
                            } else unwrapped
                        }
                    }
                }
                worker.bindEvidence(identity, provesResults = false)
            }
        }
    }

    // Ends a local-search run as declined once the completion it depends on has declined. `refuse` turns the slice's
    // result, or null for a paused one, into the declined verdict and keeps a result that settled something.
    private class DeclineLatch<R : Any>(private val declined: () -> Boolean, private val refuse: (R?) -> R) {
        var verdict: R? = null
            private set

        fun advance(step: () -> R?): R? {
            verdict?.let { return it }
            verdict = if (declined()) refuse(null) else step().let { if (declined()) refuse(it) else it }
            return verdict
        }
    }

    private class DeclineAwareSolve(
        private val delegate: InstructionSlicedSolve,
        declined: () -> Boolean,
    ) : InstructionSlicedSolve by delegate {
        private val latch = DeclineLatch<SolveResult>(declined) {
            if (it is SolveResult.Unknown) it.copy(reason = TerminationReason.RepresentationDeclined)
            else it ?: SolveResult.Unknown(TerminationReason.RepresentationDeclined, delegate.stats)
        }
        override val isDone: Boolean get() = latch.verdict != null || delegate.isDone

        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
            latch.advance { delegate.runSlice(global, sliceMillis, sliceNodes) }

        override fun runSlice(allowance: SliceAllowance): SolveResult? = latch.advance { delegate.runSlice(allowance) }
    }

    private class UnwrapWitnessSearch(
        private val delegate: InstructionSlicedSearch,
        private val objective: LinearObjective,
    ) : InstructionSlicedSearch by delegate {
        override fun runSlice(
            global: ExecutionControl,
            sliceMillis: Long,
            sliceNodes: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = delegate.runSlice(global, sliceMillis, sliceNodes) {
            onIncumbent(it.unwrapWitness(objective) as MinimizeResult.WithSample)
        }?.unwrapWitness(objective)

        override fun runSlice(
            allowance: SliceAllowance,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = delegate.runSlice(allowance) {
            onIncumbent(it.unwrapWitness(objective) as MinimizeResult.WithSample)
        }?.unwrapWitness(objective)
    }

    private class DeclineAwareSearch(
        private val delegate: InstructionSlicedSearch,
        declined: () -> Boolean,
    ) : InstructionSlicedSearch by delegate {
        private val latch = DeclineLatch<MinimizeResult>(declined) {
            if (it is MinimizeResult.Unknown) it.copy(reason = TerminationReason.RepresentationDeclined)
            else it ?: MinimizeResult.Unknown(TerminationReason.RepresentationDeclined, delegate.stats)
        }
        override val isDone: Boolean get() = latch.verdict != null || delegate.isDone

        override fun runSlice(
            global: ExecutionControl, sliceMillis: Long, sliceNodes: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = latch.advance { delegate.runSlice(global, sliceMillis, sliceNodes, onIncumbent) }

        override fun runSlice(
            allowance: SliceAllowance, onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = latch.advance { delegate.runSlice(allowance, onIncumbent) }
    }
}

internal fun openWitnessVerifier(
    model: Problem,
    objective: LinearObjective?,
    context: SourceProofContext? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    preparedSource: PreparedSourcePlan? = null,
    pointNodeBudget: NodeBudget? = null,
    lpTuning: LpTuning = LpTuning.DEFAULT,
    usePreparedProjections: Boolean = false,
): CandidateVerifier<Sample, Double?> {
    val projection by lazy {
        if (!usePreparedProjections) PropagationProblem(model)
        else PropagationProblem(model,
            preparedSource?.factorProjections?.forEngineView(model) ?: model.selectedFactorProjections())
    }
    return CandidateVerifier { candidate ->
        val sample = candidate.assignment
        val claimed = candidate.objective
        val certificate = sample.witnessCertificate
        if (certificate != null) {
            if (!certificate.model.sameModel(ModelIdentity.of(model)) || certificate.kind != EvidenceKind.Witness) {
                return@CandidateVerifier Verification.Rejected(
                    "witness certificate belongs to a different model or claim",
                )
            }
        }
        if (claimed?.isNaN() == true) return@CandidateVerifier Verification.Rejected("objective is NaN")
        if (context != null) return@CandidateVerifier context.linearWitnessVerifier(cancellation).verify(candidate)
        val checked = if (model.factors.any { it is ExactSearchRow } ||
            sample.exactInts?.any { !it.fitsLong() } == true
        ) {
            val source = model.absSourceWitnessContext(objective ?: LinearObjective(), cancellation)
                ?: model.linearAuthorityContext(objective ?: LinearObjective(), ObjectiveSense.MINIMIZE, cancellation)
            source?.linearWitnessVerifier(cancellation)?.verify(candidate)
                ?: Verification.Indeterminate("exact original-source witness check unavailable")
        } else {
            verifyOpenWitness(model, sample, cancellation, projection)
        }
        val authoritative = if (checked is Verification.Indeterminate && preparedSource != null && !cancellation()) {
            OpenExactNeighborhood(model, TheoryParams(cancellation = cancellation, nodeBudget = pointNodeBudget),
                objective, preparedSource, lpTuning).use {
                it.checkPoint(sample, cancellation)
            }
        } else checked
        authoritative.refusal()?.let { return@CandidateVerifier it }
        if (objective == null || claimed == null) return@CandidateVerifier Verification.Accepted(candidate)
        val exact = objective.evaluateExact(sample)
        val value = exact.toDouble()
        val claimTol =
            openObjectiveTolerance(model.semantics.effective.feasibilityTolerance.simplexFeasibilityTolerance())
        val agrees = if (objective.realCoefficientValues.any { it != 0.0 }) {
            abs(value - claimed) <= claimTol * maxOf(1.0, abs(value))
        } else {
            exact.num.abs() > bigIntOf(MAX_EXACT_INTEGER) || value == claimed
        }
        if (agrees) {
            Verification.Accepted(candidate)
        } else {
            Verification.Rejected("objective $claimed, but the assignment scores $exact")
        }
    }
}

// `sample` moved into `searchModel`'s windows, so it seeds a search whose invariants were sized for them.
internal fun inWindows(sample: Sample, searchModel: LocalSearchModel): Sample {
    val domains = searchModel.domains
    if (sample.numIntVars != domains.size) return sample
    val exact = sample.exactInts
    if (exact != null) {
        val projected = LongArray(domains.size) { id ->
            val value = exact[id]
            val domain = domains[id]
            when {
                value < bigIntOf(domain.min) -> domain.min
                value > bigIntOf(domain.max) -> domain.max
                else -> domain.clamp(value.toLongExact())
            }
        }
        return Sample(sample.bools, projected, sample.reals, sample.exactReals)
    }
    if ((0 until sample.numIntVars).all { domains[it].contains(sample.intValue(it)) }) return sample
    return sample.copy(ints = LongArray(domains.size) { domains[it].clamp(sample.intValue(it)) })
}

private fun wideIntegerPins(model: Problem): Map<Int, BigFraction> = buildMap {
    model.forEachFixedTerm { ref, value ->
        if (Term.isInt(ref) && value.isInteger && !value.num.fitsLong()) put(Term.intVar(ref), value)
    }
}

// Visits every column that an unconditional equality over it alone fixes, with its value.
internal inline fun Problem.forEachFixedTerm(visit: (Int, BigFraction) -> Unit) {
    for (factor in factors) {
        for (row in factor.linearRows) {
            if (row.size != 1 || row.activator >= 0 || row.relation != LinearOp.EQ) continue
            val constants = row.constants as? IntegralConstants ?: continue
            val coefficient = constants.exactCoeff(0)
            if (coefficient != bigIntOf(0)) visit(row.ref(0), BigFraction.of(constants.exactBound, coefficient))
        }
    }
}

private fun Problem.withoutExcludedFactors(wideInts: Set<Int>, excludedIds: Set<Int>): Problem {
    val kept = factors.indices.filter { id ->
        id !in excludedIds && factors[id].intVars.none { it in wideInts }
    }.map { factors[it] }.toTypedArray()
    return Problem(
        numBoolVars = numBoolVars,
        intBounds = intBounds,
        factors = kept,
        numRealVars = numRealVars,
        realLower = realLower,
        realUpper = realUpper,
        semantics = semantics,
    )
}

private fun MinimizeResult.unwrapWitness(objective: LinearObjective): MinimizeResult = when (this) {
    is MinimizeResult.BestFound -> {
        val witness = sample.completedSourceWitness ?: return this
        copy(sample = witness, objective = objective.evaluateExact(witness).toDouble())
    }
    is MinimizeResult.Optimal -> {
        val witness = sample.completedSourceWitness ?: return this
        copy(sample = witness, objective = objective.evaluateExact(witness).toDouble())
    }
    else -> this
}
