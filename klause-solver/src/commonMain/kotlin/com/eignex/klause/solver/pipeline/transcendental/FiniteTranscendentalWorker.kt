package com.eignex.klause.solver.pipeline.transcendental

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.Session
import com.eignex.klause.engine.SolverParams
import com.eignex.klause.engine.mapResults
import com.eignex.klause.portfolio.PortfolioWorker
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.portfolio.StrategyArmSpec
import com.eignex.klause.portfolio.labelPrefix
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.pipeline.polynomial.DeepeningSolve
import com.eignex.klause.solver.pipeline.polynomial.FiniteCompletionSearch
import com.eignex.klause.solver.pipeline.polynomial.NonlinearRealWorkerAdapter.downgradeHeuristic
import com.eignex.klause.solver.pipeline.polynomial.settled
import com.eignex.klause.solver.pipeline.polynomial.solveDeepening
import com.eignex.klause.solver.pipeline.polynomial.withinInstructions
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.SharedTranscendentalModel
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.validation.finite.FinitePointCheck
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.transcendental.TranscendentalCheckResult
import com.eignex.klause.theory.transcendental.TranscendentalComparisonPrecision
import com.eignex.klause.theory.transcendental.TranscendentalCondition
import com.eignex.klause.theory.transcendental.TranscendentalSearchComponent
import com.eignex.klause.theory.transcendental.TranscendentalSplitDepth
import com.eignex.klause.theory.transcendental.TranscendentalTheoryService
import com.eignex.klause.theory.transcendental.TranscendentalWitness
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.toLongExact

internal class FiniteTranscendentalWorker(
    private val model: SharedTranscendentalModel,
    private val service: TranscendentalTheoryService,
    private val params: TranscendentalTheoryParams,
    private val root: TranscendentalCondition,
    private val cancellation: ExecutionControl,
    private val capture: (TranscendentalWitness) -> Sample,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
) {
    private val strategy = params.strategy
    private val finite = model.finite.bake(model.finiteProjections, cancellation)

    private val pointCheck = FinitePointCheck(finite)
    private val finiteIntegers = model.finiteIntegerIds.withIndex().associate { (local, source) ->
        local to model.problem.integerCoordinates[source]
    }
    private val backtrack by lazy { backtrackParams(root, strategy.backtrack, capture) }
    private val repair by lazy {
        val controls = strategy.backtrack.withAssumptions(strategy.localSearch.assumptions)
            .withAssumptions(strategy.assumptions)
        val openPins = buildMap {
            if (model.finiteMapping != null) {
                controls.assumptions.forEachInt { id, value ->
                    if (model.finiteIntegerId(id) == null) {
                        put(model.problem.integerCoordinates[id], BigFraction.ofLong(value))
                    }
                }
            }
        }
        val condition = if (openPins.isEmpty()) root else TranscendentalCondition(
            PolynomialCondition(root.rational.bools, root.rational.lower + openPins, root.rational.upper + openPins),
            root.lowerStrict, root.upperStrict,
        )
        backtrackParams(condition, controls, capture)
    }

    private fun backtrackParams(
        condition: TranscendentalCondition,
        controls: BacktrackParams,
        capture: (TranscendentalWitness) -> Sample,
    ): BacktrackParams {
        val scoped = controls.withAssumptions(strategy.assumptions)
        return scoped.copy(
            assumptions = scoped.assumptions.finiteProjection(),
            nodeBudget = params.nodeBudget ?: strategy.backtrack.nodeBudget,
            cancellation = controls.cancellation.withAccounting(cancellation) or cancellation,
            componentFactory = {
                listOf(component(condition, capture, TranscendentalSplitDepth(params.maximumDepth)))
            },
        )
    }

    private fun component(
        condition: TranscendentalCondition,
        capture: (TranscendentalWitness) -> Sample,
        depth: TranscendentalSplitDepth,
        precision: TranscendentalComparisonPrecision? = null,
    ): TranscendentalSearchComponent = TranscendentalSearchComponent(model.problem, service, condition, depth,
        finiteIntegers = finiteIntegers, capture = { finiteSample(capture(it)) }, precision = precision)

    private inner class PassLimits(
        private val condition: TranscendentalCondition,
        private val capture: (TranscendentalWitness) -> Sample,
    ) {
        private val depth = TranscendentalSplitDepth(params.maximumDepth)
        private val precision = TranscendentalComparisonPrecision()

        fun deepen(): Boolean {
            val deepenedDepth = depth.deepen()
            val deepenedPrecision = precision.deepen()
            return deepenedDepth || deepenedPrecision
        }

        fun pass(controls: BacktrackParams, decisions: Long): BacktrackParams = controls.copy(maxDecisions = decisions,
            componentFactory = { listOf(component(condition, capture, depth, precision)) })
    }

    private fun deepening(
        condition: TranscendentalCondition,
        controls: BacktrackParams,
        capture: (TranscendentalWitness) -> Sample,
        open: (BacktrackParams) -> ResumableSolve,
    ): ResumableSolve {
        val limits = PassLimits(condition, capture)
        return DeepeningSolve(controls.decisionLimit, stopped = { controls.cancellation() },
            deepen = limits::deepen) { open(limits.pass(controls, it)) }
    }

    private fun solvePasses(controls: BacktrackParams, solve: (BacktrackParams) -> SolveResult): SolveResult {
        val limits = PassLimits(root, capture)
        return solveDeepening(controls.decisionLimit, stopped = { controls.cancellation() },
            deepen = limits::deepen) { solve(limits.pass(controls, it)) }.publishSource()
    }

    fun completeHandle(
        condition: TranscendentalCondition,
        controls: BacktrackParams,
        capture: (TranscendentalWitness) -> Sample,
    ): ResumableSolve = deepening(condition, backtrackParams(condition, controls, capture), capture) {
        search.backtrack().resumableSolve(it)
    }.publishSource()

    private val local by lazy {
        val scoped = strategy.localSearch.withAssumptions(strategy.assumptions)
        scoped.copy(
            assumptions = scoped.assumptions.finiteProjection(),
            nodeBudget = params.nodeBudget ?: strategy.localSearch.nodeBudget,
            cancellation = strategy.localSearch.cancellation.withAccounting(cancellation) or cancellation,
        )
    }

    private fun Assumptions.finiteProjection(): Assumptions {
        if (model.finiteMapping == null) return this
        val pins = buildMap {
            forEachInt { id, value -> model.finiteIntegerId(id)?.let { put(it, value) } }
        }
        return Assumptions(bools, pins)
    }

    private fun finiteSample(source: Sample): Sample {
        if (model.finiteMapping == null) return source
        // Branch guidance, scoring and repair all index the compact sample.
        return Sample(source.bools, LongArray(model.finiteIntegerIds.size) {
            source.exactIntValue(model.finiteIntegerIds[it]).toLongExact()
        }).also { it.completedSourceWitness = source }
    }

    private fun SolveResult.publishSource(): SolveResult {
        if (this !is SolveResult.Sat || model.finiteMapping == null) return this
        return copy(assignment = checkNotNull(assignment.completedSourceWitness))
    }

    private fun ResumableSolve.publishSource(): ResumableSolve =
        if (model.finiteMapping == null) this else mapResults { it.publishSource() }

    private fun <P : SolverParams> Session<P>.publishingSource(): Session<P> {
        if (model.finiteMapping == null) return this
        val session = this
        return object : Session<P> by session {
            override fun solve(params: P): SolveResult = session.solve(params).publishSource()

            override fun resumableSolve(params: P): ResumableSolve? = session.resumableSolve(params)?.publishSource()
        }
    }

    private fun Session<BacktrackParams>.deepeningSource(): Session<BacktrackParams> {
        val session = this
        return object : Session<BacktrackParams> by session {
            override fun solve(params: BacktrackParams): SolveResult = solvePasses(params, session::solve)

            override fun resumableSolve(params: BacktrackParams): ResumableSolve =
                deepening(root, params, capture) { requireNotNull(session.resumableSolve(it)) }.publishSource()
        }
    }

    private val completion = CandidateCompletion { candidate, stop ->
        val checking = cancellation or stop
        pointCheck.settled(candidate, checking, local.assumptions)?.let { return@CandidateCompletion it }
        val integers = finiteIntegers.entries.associate { (id, coordinate) ->
            coordinate to BigFraction.ofLong(candidate.intValue(id))
        }
        val scoped = TranscendentalCondition(PolynomialCondition(
            (0 until model.source.numBoolVars).associateWith(candidate::boolValue),
            root.rational.lower + integers, root.rational.upper + integers,
        ), root.lowerStrict, root.upperStrict)
        when (val result = service.check(scoped, checking)) {
            is TranscendentalCheckResult.Witness -> Completion.Witness(finiteSample(capture(result.value)), work = 1)
            TranscendentalCheckResult.Refuted -> Completion.Refuted(work = 1)
            TranscendentalCheckResult.Unknown -> Completion.Undecided(work = 1)
        }
    }

    private val search = FiniteCompletionSearch(
        finite, completion, tuning, { local }, realArithmetic = ::TranscendentalArithmetic,
    ) { repair }

    fun solve(engine: FiniteEngine): SolveResult = when (engine) {
        FiniteEngine.BACKTRACK, FiniteEngine.FIXED -> solvePasses(backtrack, search.backtrack()::solve)
        FiniteEngine.LOCAL_SEARCH -> downgradeHeuristic(search.localSearch().solve(local)).publishSource()
        FiniteEngine.ALNS -> alns(cancellation)
        FiniteEngine.MIXED -> error("mixed execution requires the shared invocation")
    }

    fun worker(spec: StrategyArmSpec, slot: PortfolioWorkerSlot, identity: ModelIdentity): PortfolioWorker =
        when (val strategy = spec.strategy) {
            ExecutionStrategy.COMPLETE -> PortfolioWorker.of(
                "${strategy.labelPrefix}+finite-functions", spec.armId,
                search.backtrack().session().deepeningSource(), backtrack,
            ).bindEvidence(identity)
            ExecutionStrategy.LOCAL_SEARCH -> {
                val label = spec.lsArm?.let { "ls/${it.label}+finite-functions" }
                    ?: "${strategy.labelPrefix}+finite-functions"
                PortfolioWorker.of(
                    label, spec.armId, search.localSearch(arm = spec.lsArm).session().publishingSource(), local,
                    withInstructionBudget = { p, units -> p.withinInstructions(units) })
                    .bindEvidence(identity, provesResults = false)
            }
            ExecutionStrategy.ALNS -> {
                val open = search.openWitness(slot)
                PortfolioWorker.ofSolve(
                    "${strategy.labelPrefix}+finite-functions", spec.armId, countsInstructions = true,
                    resumable = { open().publishSource() },
                ) { stop, instructions -> alns(stop, instructions) }.bindEvidence(identity, provesResults = false)
            }
            ExecutionStrategy.MIXED -> error("admission supplies participating arms")
        }

    private fun alns(stop: ExecutionControl, instructions: Long? = null): SolveResult =
        search.witness(stop, instructions).publishSource()
}
