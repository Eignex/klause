@file:OptIn(ExperimentalAtomicApi::class)

package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.engine.InstructionSlicedSolve
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.localSearchSupports
import com.eignex.klause.lp.relaxation.lpSeed
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.portfolio.AcceptedPortfolioIncumbent
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.portfolio.PortfolioEvidence
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioInvocationControls
import com.eignex.klause.portfolio.PortfolioInvocationPolicy
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.SourceWorkerBinding
import com.eignex.klause.portfolio.kind
import com.eignex.klause.portfolio.problemProfileOf
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.absSourceWitnessContext
import com.eignex.klause.solver.incumbent.CandidateVerifier
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.EvidenceKind
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.incumbent.witnessCertificate
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenBranching
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.linearAuthorityContext
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.selectedFactorProjections
import com.eignex.klause.solver.validation.verifyOpenWitness
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.includingStop
import com.eignex.klause.util.workScheduled
import com.eignex.util.numbers.BigInt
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
// Local search proposes witnesses only, each checked against the source model before it counts. A model no
// theory decides (`request` null) runs local search alone, so it can be shown satisfiable but never
// unsatisfiable or optimal. Each arm runs on at most one of the `lanes` threads at a time.
internal class OpenPortfolio(
    private val model: Problem,
    private val request: OpenTheoryRequest?,
    private val theoryParams: TheoryParams,
    private val localSearchArms: Int = OPEN_LS_ARMS,
    private val seed: Long = 0L,
    private val lanes: Int = 1,
    private val searchesContinuousOnly: Boolean = false,
    private val sourceObjective: OpenSourceObjective? = null,
    private val publication: SourcePublicationObserver? = null,
    preparedSource: PreparedSourcePlan? = null,
    private val completeOnly: Boolean = false,
) {
    private val descentVerdict = AtomicReference<OpenTheoryOptimum.Unbounded?>(null)
    private val lifetime = theoryParams.cancellation.includingStop( theoryParams.timeout)
    private val preparedPlan = preparedSource ?: request?.preparedPlan
        ?: model.prepareExecutionPlan(cancellation = lifetime)
    private val sourceModel = preparedPlan.originalSource as? Problem ?: model
    private val witnessProjection by lazy {
        PropagationProblem(
            sourceModel,
            preparedPlan.factorProjections?.forEngineView(sourceModel) ?: sourceModel.selectedFactorProjections(),
        )
    }

    private fun workerParams(slot: PortfolioWorkerSlot): TheoryParams = theoryParams.copy(
        randomSeed = slot.seed,
        openWorkLimit = slot.nativeAllowance(theoryParams.openWorkLimit),
        maxLeaves = slot.nativeAllowance(theoryParams.maxLeaves),
        maxDecisions = slot.nativeAllowance(theoryParams.maxDecisions),
        maxFlips = slot.heuristicAllowance(theoryParams.maxFlips),
        maxInstructions = theoryParams.maxInstructions?.let(slot::heuristicAllowance),
        sourceLpWorkLimit = slot.nativeAllowance(theoryParams.sourceLpWorkLimit),
        sourceLpAllocationLimit = slot.nativeAllowance(theoryParams.sourceLpAllocationLimit),
        cancellation = theoryParams.cancellation.includingStop( slot.cancellation),
        nodeBudget = slot.nodeBudget,
    )

    fun solve(cancellation: ExecutionControl): OpenTheoryResult {
        val stop = lifetime.includingStop( cancellation)
        if (stop() || preparedPlan.decline == PreparedPlanDecline.RESOURCE) {
            return OpenTheoryResult.Unknown(
                if (stop()) theoryParams.preparationStopReason(stop) else TerminationReason.BudgetExhausted,
                SolveStats.EMPTY,
            )
        }
        val firstLocalArm = if (request != null) 1 else 0
        val localSearch = localSearchFactories(firstLocalArm, lifetime.includingStop( cancellation), objective = null)
        val factories = buildList {
            request?.let { source ->
                add(
                    PortfolioArmFactory(preparedPlan, 0, ArmFamily.Backtrack) { slot ->
                        theoryWorker(source, slot).bindEvidence(ModelIdentity.of(sourceModel))
                    },
                )
            }
            addAll(localSearch)
        }
        if (factories.isEmpty()) return OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY)
        val identity = ModelIdentity.of(sourceModel)
        val binding = EngineInvocation(preparedPlan, identity)
        val boundFactories = factories.map { factory ->
            PortfolioArmFactory(
                preparedPlan,
                factory.armId,
                factory.family,
                binding = { SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs) },
            ) { slot -> factory.materialize(preparedPlan, slot) }
        }
        val portfolio = PortfolioInvocation(
            preparedPlan,
            boundFactories,
            PortfolioInvocationControls(
                parallelism = lanes,
                seed = seed,
                cancellation = lifetime.includingStop( cancellation),
                nodeBudget = theoryParams.nodeBudget,
            ),
            PortfolioEvidence(identity, openWitnessVerifier(sourceModel, null, null, stop,
                preparedPlan, theoryParams.nodeBudget) { witnessProjection })
                .bindInvocation(binding, lifetime.includingStop( cancellation),
                ),
        ) { workers ->
            val probeWeights = if (lanes == 1 && request?.route == ProblemPipeline.EXACT_LRA) {
                leadingProbeWeights(workers)
            } else intArrayOf()
            PortfolioInvocationPolicy(
                problemProfileOf(model, optimizing = false),
                reservedShares(workers, if (request != null) OPEN_THEORY_SHARE else 0.0),
                probeWeights = probeWeights,
            )
        }
        val result = portfolio.use { it.solve(cancellation) }
        return when (result) {
            is SolveResult.Sat -> OpenTheoryResult.Sat(assignmentOf(result.assignment), result.stats)
            is SolveResult.Unsat -> OpenTheoryResult.Unsat(result.stats)
            is SolveResult.Unknown -> OpenTheoryResult.Unknown(result.reason, result.stats)
        }
    }

    // `objective` is the model's objective in minimized form; `minimizer` is the theory's descent over it, or null
    // when no theory decides the model and local search runs alone.
    fun minimize(
        objective: LinearObjective,
        minimizer: OpenTheoryMinimizer?,
        cancellation: ExecutionControl,
    ): OpenTheoryOptimum {
        val stop = lifetime.includingStop( cancellation)
        if (stop() || preparedPlan.decline == PreparedPlanDecline.RESOURCE) {
            return OpenTheoryOptimum.Bounded(
                null,
                null,
                if (stop()) theoryParams.preparationStopReason(stop) else TerminationReason.BudgetExhausted,
                SolveStats.EMPTY,
            )
        }
        descentVerdict.store(null)
        require(minimizer == null || objective.realCoefficientValues.none { it != 0.0 }) {
            "the theory's descent minimizes no continuous column"
        }
        val sourceValues = sourceObjective ?: OpenSourceObjective(
            objective,
            request?.objective ?: objective,
            request?.maximize ?: false,
            request?.linearAuthorityContext(stop),
            stop,
        )
        val context = sourceValues.context
        val integral = minimizer.takeIf { context == null }
        val rational = request != null && integral == null
        val firstLocalArm = if (integral != null || rational) 1 else 0
        val localSearch = localSearchFactories(firstLocalArm, stop, objective)
        val incumbents = sourceValues.incumbents()
        val identity = ModelIdentity.of(sourceModel, objective)
        val binding = EngineInvocation(
            preparedPlan,
            identity,
            objective,
            scope = context?.scope,
            condition = context?.scope?.condition,
        )
        val linear = context?.let {
            OpenLinearPortfolioResults(
                binding,
                it,
                sourceValues,
                incumbents,
                stop,
                theoryParams.timeout,
                request?.gapTolerance,
            )
        }
        val factories = buildList {
            integral?.let { source ->
                add(
                    PortfolioArmFactory(preparedPlan, 0, ArmFamily.Backtrack) { slot ->
                        descentWorker(source, slot) {
                            val value = incumbents.exchange.current()?.objective?.execution
                            value?.takeIf { it.isInteger }?.num
                        }.bindEvidence(ModelIdentity.of(sourceModel, objective))
                    },
                )
            }
            if (rational) {
                add(
                    PortfolioArmFactory(preparedPlan, 0, ArmFamily.Backtrack) { slot ->
                        val retained = AtomicReference<LinearPortfolioSearch?>(null)
                        val worker = PortfolioWorker.ofMinimize("theory/exact-rational-descent", 0, resumable = {
                            val descent = RationalTheoryDescent(
                                sourceModel,
                                objective,
                                workerParams(slot),
                                context,
                                publicationInvocation = binding,
                                gapTolerance = request.gapTolerance,
                            ) {
                                incumbents.exchange.current()?.let { it.assignment to it.objective.execution }
                            }
                            if (linear == null) {
                                descent
                            } else {
                                OpenLinearPortfolioSearch(LinearPortfolioSearch(descent, binding).also(retained::store))
                            }
                        }) { _, _, _, _ -> error("the rational descent runs only by slice") }
                            .bindEvidence(identity)
                        linear?.retain(worker, retained)
                        worker
                    },
                )
            }
            addAll(localSearch)
        }
        if (factories.isEmpty()) {
            return OpenTheoryOptimum.Bounded(
                null,
                null,
                TerminationReason.Unsupported,
                SolveStats.EMPTY,
            )
        }
        val boundFactories = factories.map { factory ->
            PortfolioArmFactory(
                preparedPlan,
                factory.armId,
                factory.family,
                binding = { SourceWorkerBinding(binding, provesResults = it.permitsSourceProofs) },
            ) { slot -> factory.materialize(preparedPlan, slot) }
        }
        val verifier = openWitnessVerifier(sourceModel, objective, context, stop,
            preparedPlan, theoryParams.nodeBudget) { witnessProjection }
        val evidence = PortfolioEvidence(identity, verifier).bindInvocation(binding, stop)
        val profile = problemProfileOf(model, optimizing = true)
        val share = if (integral != null || rational) OPEN_DESCENT_SHARE else 0.0
        val controls = PortfolioInvocationControls(
            parallelism = lanes,
            seed = seed,
            cancellation = stop,
            nodeBudget = theoryParams.nodeBudget,
            reseedStaleThreshold = 0,
        )
        val portfolio = PortfolioInvocation(preparedPlan, boundFactories, controls, evidence) { arms ->
            val shares = reservedShares(arms, share)
            PortfolioInvocationPolicy(profile, shares)
        }
        val accepted: (AcceptedPortfolioIncumbent<OpenIncumbentValue>) -> Unit = { point ->
            val value = SourceValue.Rational(point.objective.source)
            publication?.accepted(point.assignment, value, point.version)
        }
        val result = portfolio.use { it.minimize(cancellation, null, incumbents, linear, accepted) }
        return linear?.fold(result) ?: optimumOf(result, incumbents)
    }

    private fun optimumOf(
        result: MinimizeResult,
        incumbents: PortfolioIncumbents<OpenIncumbentValue>,
    ): OpenTheoryOptimum = when (result) {
        is MinimizeResult.Optimal -> {
            val incumbent = checkNotNull(incumbents.exchange.current())
            OpenTheoryOptimum.Optimal(
                assignmentOf(incumbent.assignment),
                incumbent.objective.execution,
                result.stats,
            )
        }

        is MinimizeResult.BestFound -> {
            val incumbent = checkNotNull(incumbents.exchange.current())
            OpenTheoryOptimum.Bounded(
                assignmentOf(incumbent.assignment),
                incumbent.objective.execution,
                result.reason,
                result.stats,
            )
        }

        // Only the descent finds a ray.
        is MinimizeResult.Unbounded -> checkNotNull(descentVerdict.load()) {
            "an unbounded verdict no descent reached"
        }.copy(stats = result.stats)

        is MinimizeResult.Infeasible -> OpenTheoryOptimum.Infeasible(result.stats)

        is MinimizeResult.Unknown -> OpenTheoryOptimum.Bounded(null, null, result.reason, result.stats)
    }

    private fun assignmentOf(sample: Sample): OpenTheoryAssignment = OpenTheoryAssignment.Sampled(sample)

    // The theory exactly as the default open route decides it.
    private fun decide(request: OpenTheoryRequest, params: TheoryParams): OpenTheoryResult =
        (OpenTheoryPipeline.execute(request, params) as OpenTheoryExecution.Satisfy).result

    private fun theoryWorker(request: OpenTheoryRequest, slot: PortfolioWorkerSlot): PortfolioWorker {
        lateinit var worker: PortfolioWorker
        worker = PortfolioWorker.ofSolve(
            "theory/${request.route.name.lowercase()}",
            0,
            resumable = { theorySlices(request, workerParams(slot)) { worker.evidenceInvocation } },
        ) { slice, _ ->
            toSolveResult(
                decide(
                    request,
                    workerParams(slot).copy(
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
        invocation: () -> EngineInvocation?,
    ): ResumableSolve = object : ResumableSolve {
        private val search = ResumableOpenTheory(
            OpenTheoryPipeline.engineFor(request), params,
            automaticRealLinearScheduling = lanes == 1 && request.route == ProblemPipeline.EXACT_LRA &&
                params.openLinearIncremental && params.openBranching == OpenBranching.Automatic &&
                params.sharedRestart == null,
        )
        override val isDone: Boolean get() = search.isDone
        override val stats: SolveStats get() = search.stats
        override val work: Long get() = search.work

        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
            search.runSlice(global, sliceMillis, sliceNodes)?.let { toSolveResult(it, invocation()) }

        override fun close() = search.close()
    }

    private fun toSolveResult(result: OpenTheoryResult, invocation: EngineInvocation?): SolveResult = when (result) {
        is OpenTheoryResult.Sat -> SolveResult.Sat(result.assignment.toSample(sourceModel, invocation), result.stats)
        is OpenTheoryResult.Unsat -> SolveResult.Unsat(stats = result.stats)
        is OpenTheoryResult.Unknown -> SolveResult.Unknown(result.reason, result.stats)
    }

    private fun descentWorker(
        minimizer: OpenTheoryMinimizer,
        slot: PortfolioWorkerSlot,
        readBound: () -> BigInt?,
    ): PortfolioWorker {
        lateinit var worker: PortfolioWorker
        worker = PortfolioWorker.ofMinimize(
            "theory/${minimizer.theoryPipeline.name.lowercase()}",
            0,
            resumable = { descentSlices(minimizer, workerParams(slot), readBound) { worker.evidenceInvocation } },
        ) { _, _, _, _ -> error("the descent runs only by slice") }
        return worker
    }

    // An integral descent reads the attained value directly, including beyond floating-point and 64-bit ranges.
    private fun descentSlices(
        minimizer: OpenTheoryMinimizer,
        params: TheoryParams,
        readBound: () -> BigInt?,
        invocation: () -> EngineInvocation?,
    ): ResumableSearch = object : ResumableSearch {
        private val descent = minimizer.descent(params, readBound)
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
                val objective = value.toDouble()
                onIncumbent(MinimizeResult.BestFound(sample, objective, TerminationReason.BudgetExhausted))
            } ?: return null
            if (verdict is OpenTheoryOptimum.Unbounded) descentVerdict.compareAndSet(null, verdict)
            return when (verdict) {
                is OpenTheoryOptimum.Optimal -> MinimizeResult.Optimal(
                    verdict.assignment.toSample(sourceModel, invocation()),
                    verdict.value.toDouble(),
                    verdict.stats,
                )

                is OpenTheoryOptimum.ExactOptimal -> error("rational descent cannot return a nonrational optimum")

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

    private fun reservedShares(workers: List<PortfolioWorker>, share: Double): DoubleArray {
        val complete = workers.indices.filter { workers[it].family == ArmFamily.Backtrack }
        return DoubleArray(workers.size) { if (it in complete) share / complete.size else 0.0 }
    }

    private fun localSearchFactories(
        firstArm: Int,
        cancellation: ExecutionControl,
        objective: LinearObjective?,
    ): List<PortfolioArmFactory> {
        if (completeOnly || localSearchArms <= 0) return emptyList()
        if (!searchesContinuousOnly && model.numIntVars == 0 && model.numBoolVars == 0 && request == null) {
            return emptyList()
        }
        val searchModel = preparedPlan.factorProjections?.forEngineView(model)?.let {
            LocalSearchModel.open(model, it)
        } ?: LocalSearchModel.open(model)
        if (!localSearchSupports(searchModel, completes = model.numRealVars > 0)) return emptyList()
        val seedStop = if (cancellation.workScheduled()) cancellation else cancellation or
            ExecutionControl.after(OPEN_SEED_BUDGET)
        val start = model.lpSeed(searchModel.domains, seedStop)
        val profile = problemProfileOf(model, optimizing = objective != null)
        val recipes = LocalSearchCatalog.diverse(profile.kind, localSearchArms, profile.problemClass)
        return recipes.mapIndexed { i, recipe ->
            PortfolioArmFactory(preparedPlan, firstArm + i, ArmFamily.LocalSearch) { slot ->
                val local = workerParams(slot)
                val theory = if (model.numRealVars > 0) {
                    slot.own(TheoryCompletion(sourceModel, local, preparedPlan))
                } else null
                val completion = if (theory != null) {
                    if (objective != null && objective.realCoefficientValues.any { it != 0.0 }) {
                        slot.own(OptimizingCompletion(model, objective, theory))
                    } else {
                        theory
                    }
                } else {
                    null
                }
                val engine = LocalSearchEngine(
                    searchModel,
                    strategy = recipe.strategy,
                    optimizeStrategy = recipe.optimizeStrategy,
                    seedImplicitOnRestart = recipe.seedImplicitOnRestart,
                    completion = completion,
                )
                val declined: () -> Boolean = { theory?.declined == true }
                val baseStop = local.cancellation or local.timeout
                val params = LocalSearchParams(
                    randomSeed = slot.baseSeed + slot.index - firstArm,
                    maxFlips = local.maxFlips,
                    maxInstructions = local.maxInstructions,
                    cancellation = if (theory != null) baseStop or ExecutionControl(declined) else baseStop,
                    initialAssignment = start,
                    nodeBudget = slot.nodeBudget,
                )
                val label = "ls/${recipe.label}"
                val worker = if (objective == null) {
                    PortfolioWorker.ofSolve(
                        label,
                        firstArm + i,
                        countsInstructions = true,
                        resumable = {
                            val handle = engine.resumableSolve(params)
                            if (theory != null) DeclineAwareSolve(handle, declined) else handle
                        },
                    ) { stop, budget ->
                        val result = engine.solve(
                            params.copy(
                                cancellation = params.cancellation.includingStop(stop),
                                maxInstructions = budget?.let { minOf(it, params.maxInstructions ?: it) },
                            ),
                            warm = null,
                        )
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
                            val handle = engine.resumable(objective, params)
                            if (theory != null) DeclineAwareSearch(handle, declined) else handle
                        },
                    ) { _, warm, stop, budget ->
                        val from = warm?.let { inWindows(it, searchModel) } ?: start
                        engine.improvements(
                            objective,
                            params.copy(
                                cancellation = params.cancellation.includingStop(stop),
                                initialAssignment = from,
                                maxInstructions = budget?.let { minOf(it, params.maxInstructions ?: it) },
                            ),
                            warm = null,
                        ).map { result ->
                            if (result is MinimizeResult.Unknown && declined()) {
                                result.copy(reason = TerminationReason.RepresentationDeclined)
                            } else result
                        }
                    }
                }
                worker.bindEvidence(ModelIdentity.of(sourceModel, objective), provesResults = false)
            }
        }
    }

    private class DeclineAwareSolve(
        private val delegate: ResumableSolve,
        private val declined: () -> Boolean,
    ) : InstructionSlicedSolve {
        private var finished: SolveResult? = null
        override val isDone: Boolean get() = finished != null || delegate.isDone
        override val stats: SolveStats get() = delegate.stats
        override val work: Long get() = delegate.work
        override val initialWork: Long get() = delegate.initialWork
        override val auxiliaryWork: Long get() = (delegate as? InstructionSlicedSolve)?.auxiliaryWork ?: 0L

        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? =
            wrap { delegate.runSlice(global, sliceMillis, sliceNodes) }

        override fun runInstructionSlice(
            global: ExecutionControl, sliceMillis: Long, sliceInstructions: Long,
        ): SolveResult? = wrap {
            val sliced = delegate as? InstructionSlicedSolve
            if (sliced != null) sliced.runInstructionSlice(global, sliceMillis, sliceInstructions)
            else delegate.runSlice(global, sliceMillis, -1L)
        }

        override fun runScheduledSlice(
            global: ExecutionControl, sliceMillis: Long, sliceInstructions: Long, sliceWork: Long,
            instructionsPerWork: Double,
        ): SolveResult? = wrap {
            val sliced = delegate as? InstructionSlicedSolve
            if (sliced != null) {
                sliced.runScheduledSlice(global, sliceMillis, sliceInstructions, sliceWork, instructionsPerWork)
            } else delegate.runSlice(global, sliceMillis, sliceWork)
        }

        private fun wrap(step: () -> SolveResult?): SolveResult? {
            finished?.let { return it }
            if (declined()) {
                return SolveResult.Unknown(TerminationReason.RepresentationDeclined, delegate.stats)
                    .also { finished = it }
            }
            val result = step()
            return when {
                result == null && declined() ->
                    SolveResult.Unknown(TerminationReason.RepresentationDeclined, delegate.stats).also { finished = it }
                result is SolveResult.Unknown && declined() ->
                    result.copy(reason = TerminationReason.RepresentationDeclined).also { finished = it }
                else -> result?.also { finished = it }
            }
        }

        override fun close() = delegate.close()
    }

    private class DeclineAwareSearch(
        private val delegate: ResumableSearch,
        private val declined: () -> Boolean,
    ) : InstructionSlicedSearch {
        private var finished: MinimizeResult? = null
        override val isDone: Boolean get() = finished != null || delegate.isDone
        override val stats: SolveStats get() = delegate.stats
        override val work: Long get() = delegate.work
        override val initialWork: Long get() = delegate.initialWork
        override val chargedInstructions: Long get() = (delegate as? InstructionSlicedSearch)?.chargedInstructions ?: 0L
        override val auxiliaryWork: Long get() = (delegate as? InstructionSlicedSearch)?.auxiliaryWork ?: 0L

        override fun runSlice(
            global: ExecutionControl, sliceMillis: Long, sliceNodes: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = wrap { delegate.runSlice(global, sliceMillis, sliceNodes, onIncumbent) }

        override fun runInstructionSlice(
            global: ExecutionControl, sliceMillis: Long, sliceInstructions: Long,
            onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = wrap {
            val sliced = delegate as? InstructionSlicedSearch
            if (sliced != null) sliced.runInstructionSlice(global, sliceMillis, sliceInstructions, onIncumbent)
            else delegate.runSlice(global, sliceMillis, -1L, onIncumbent)
        }

        override fun runScheduledSlice(
            global: ExecutionControl, sliceMillis: Long, sliceInstructions: Long, sliceWork: Long,
            instructionsPerWork: Double, onIncumbent: (MinimizeResult.WithSample) -> Unit,
        ): MinimizeResult? = wrap {
            val sliced = delegate as? InstructionSlicedSearch
            if (sliced != null) {
                sliced.runScheduledSlice(
                    global, sliceMillis, sliceInstructions, sliceWork, instructionsPerWork, onIncumbent,
                )
            } else delegate.runSlice(global, sliceMillis, sliceWork, onIncumbent)
        }

        private fun wrap(step: () -> MinimizeResult?): MinimizeResult? {
            finished?.let { return it }
            if (declined()) {
                return MinimizeResult.Unknown(TerminationReason.RepresentationDeclined, delegate.stats)
                    .also { finished = it }
            }
            val result = step()
            return when {
                result == null && declined() ->
                    MinimizeResult.Unknown(TerminationReason.RepresentationDeclined, delegate.stats)
                        .also { finished = it }
                result is MinimizeResult.Unknown && declined() ->
                    result.copy(reason = TerminationReason.RepresentationDeclined).also { finished = it }
                else -> result?.also { finished = it }
            }
        }

        override fun close() = delegate.close()
    }
}

internal fun openWitnessVerifier(
    model: Problem,
    objective: LinearObjective?,
    context: SourceProofContext? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    preparedSource: PreparedSourcePlan? = null,
    pointNodeBudget: NodeBudget? = null,
): CandidateVerifier<Sample, Double?> {
    val projection by lazy { PropagationProblem(model) }
    return openWitnessVerifier(model, objective, context, cancellation, preparedSource, pointNodeBudget) { projection }
}

private fun openWitnessVerifier(
    model: Problem,
    objective: LinearObjective?,
    context: SourceProofContext?,
    cancellation: ExecutionControl,
    preparedSource: PreparedSourcePlan? = null,
    pointNodeBudget: NodeBudget? = null,
    projection: () -> PropagationProblem,
): CandidateVerifier<Sample, Double?> = CandidateVerifier { candidate ->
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
        verifyOpenWitness(model, sample, cancellation, projection())
    }
    val authoritative = if (checked is Verification.Indeterminate && preparedSource != null && !cancellation()) {
        OpenExactNeighborhood(model, TheoryParams(cancellation = cancellation, nodeBudget = pointNodeBudget),
            objective, preparedSource).use {
            it.checkPoint(sample, cancellation)
        }
    } else checked
    when (authoritative) {
        is Verification.Rejected -> return@CandidateVerifier authoritative
        is Verification.Indeterminate -> return@CandidateVerifier authoritative
        is Verification.Accepted -> Unit
    }
    if (objective == null || claimed == null) return@CandidateVerifier Verification.Accepted(candidate)
    val exact = objective.evaluateExact(sample)
    val value = exact.toDouble()
    val claimTol = openObjectiveTolerance(model.semantics.effective.feasibilityTolerance.simplexFeasibilityTolerance())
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

private fun leadingProbeWeights(workers: List<PortfolioWorker>): IntArray {
    val initial = workers.indices.filter {
        !workers[it].startAfterIncumbent && !workers[it].improvementOnly && !workers[it].auxiliaryProof
    }
    val leader = initial.firstOrNull {
        workers[it].family == ArmFamily.Backtrack && workers[it].permitsSourceProofs
    } ?: return intArrayOf()
    return IntArray(workers.size) { if (it == leader) (initial.size - 1).coerceAtLeast(1) else 1 }
}
