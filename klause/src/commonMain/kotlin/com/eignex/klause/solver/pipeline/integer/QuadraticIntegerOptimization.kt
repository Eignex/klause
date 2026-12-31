package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.bnb.BnbBranch
import com.eignex.klause.bnb.BnbBranchChild
import com.eignex.klause.bnb.BnbBranchSource
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbEngine
import com.eignex.klause.bnb.BnbIncumbentCheck
import com.eignex.klause.bnb.BnbNode
import com.eignex.klause.bnb.BnbNodeEvaluation
import com.eignex.klause.bnb.BnbNodePoint
import com.eignex.klause.bnb.BnbPropagationOutcome
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.BnbTheoryAdapter
import com.eignex.klause.engine.InstructionSlicedSearch
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.PolynomialExpression
import com.eignex.klause.ir.PolynomialRealFormula
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.children
import com.eignex.klause.meta.alns.NeighborhoodAllowance
import com.eignex.klause.meta.alns.NeighborhoodAlns
import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.meta.alns.NeighborhoodResult
import com.eignex.klause.meta.alns.alnsNativeInstructions
import com.eignex.klause.portfolio.LocalSearchArm
import com.eignex.klause.portfolio.PortfolioWorkerSlot
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.evidence.QuadraticEngineDerivation
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.evaluateExact
import com.eignex.klause.solver.objective.openPolynomial
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.NonlinearIntegerTheoryRequest
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.QuadraticIncumbentPublication
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.QuadraticPublicationObserver
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.linear.OpenTheoryPipeline
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.QuadraticPortfolioInvocation
import com.eignex.klause.solver.pipeline.polynomial.QuadraticRelaxationResult
import com.eignex.klause.solver.pipeline.polynomial.QuadraticRepair
import com.eignex.klause.solver.pipeline.polynomial.QuadraticSourceArms
import com.eignex.klause.solver.pipeline.polynomial.QuadraticSourceRelaxation
import com.eignex.klause.solver.pipeline.polynomial.QuadraticWorker
import com.eignex.klause.solver.pipeline.polynomial.buildNonlinearIntegerLocalSearchModel
import com.eignex.klause.solver.pipeline.polynomial.integerPins
import com.eignex.klause.solver.pipeline.polynomial.localSearchObjective
import com.eignex.klause.solver.pipeline.polynomial.quadraticAssumptions
import com.eignex.klause.solver.pipeline.polynomial.searchEngine
import com.eignex.klause.solver.pipeline.polynomial.searchParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedExecution
import com.eignex.klause.solver.plan.PreparedSourcePlan
import com.eignex.klause.solver.plan.engine
import com.eignex.klause.solver.plan.sourceSemantics
import com.eignex.klause.solver.resources.SliceBudget
import com.eignex.klause.solver.resources.searchWork
import com.eignex.klause.solver.result.QuadraticIncumbent
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.qfnia.checkNonlinearSource
import com.eignex.klause.theory.qfnia.integerBounds
import com.eignex.klause.theory.qfnia.integerSeeds
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RetainedArithmeticCursor
import com.eignex.klause.util.ceilingDouble
import com.eignex.klause.util.floorDouble
import com.eignex.klause.util.resumeOwned
import com.eignex.klause.util.runAll
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus

// Optimize a quadratic objective over exact open integer and real source coordinates.
// The tree splits at arbitrary-precision integer thresholds; heuristic neighborhoods supply incumbents only.
// `onAccepted` observes verified exact incumbents in publication order.
internal fun OpenTheoryPipeline.minimize(
    request: NonlinearIntegerTheoryRequest,
    objective: QuadraticObjectiveSpec,
    params: NonlinearIntegerTheoryParams = NonlinearIntegerTheoryParams(),
    engine: FiniteEngine = FiniteEngine.MIXED,
    sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    cores: Int = 1,
    onAccepted: ((QuadraticIncumbentPublication) -> Unit)? = null,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    sourceArms: List<SourceSolveArm> = emptyList(),
): QuadraticOptimizationExecution {
    require(cores > 0)
    val factorProjection = (request.preparedPlan.execution as? PreparedExecution.NonlinearInteger)?.projection
    if (factorProjection?.finiteOwnership != null) {
        return QuadraticOptimizationExecution(
            QuadraticOptimizationResult.Unknown(null, TerminationReason.Unsupported, sense, SolveStats.EMPTY),
            PolynomialTheoryStats(), numericalWork = 0L, nativeWork = 0L,
        ).withSourceSemantics(request.preparedPlan.sourceSemantics)
    }
    val publication = QuadraticPublicationObserver(onAccepted)
    return publication.execute {
        val native = QuadraticNativeScope(params.polynomial, concurrent = cores > 1 && engine != FiniteEngine.FIXED)
        var result: QuadraticOptimizationResult = QuadraticOptimizationResult.Unknown(
            null, native.reason(), sense, SolveStats.EMPTY,
        )
        if (!native.stopped) {
            val controls = params.polynomial
            val assumptions = quadraticAssumptions(controls, engine)
            if (engine == FiniteEngine.FIXED || (engine != FiniteEngine.MIXED && cores == 1)) {
                result = QuadraticIntegerOptimization(request.problem, objective, params, engine, sense, native,
                    request.preparedPlan, tuning = tuning).also { worker ->
                    worker.onAccepted = { point -> publication.accepted(point) }
                }.execute()
            } else {
                val budget = params.nodeBudget ?: controls.strategy.nodeBudget
                val prepared = request.preparedPlan
                val affine = prepared.objective
                val operation = if (affine != null && affine.toQuadraticObjectiveSpec() == objective &&
                    prepared.maximize == (sense == ObjectiveSense.MAXIMIZE)
                ) prepared else prepared.withObjective(objective, sense)
                val scoped = controls.copy(strategy = controls.strategy.copy(
                    backtrack = controls.strategy.backtrack.copy(nodeBudget = budget),
                    localSearch = controls.strategy.localSearch.copy(nodeBudget = budget)))
                fun local(slot: PortfolioWorkerSlot, scope: QuadraticNativeScope): NonlinearIntegerTheoryParams =
                    params.copy(nodeBudget = slot.nodeBudget,
                        maximumCandidates = slot.nativeAllowance(params.maximumCandidates),
                        maximumMoves = slot.heuristicAllowance(params.maximumMoves),
                        polynomial = controls.copy(maximumWork = null, cancellation = scope.polynomial,
                            strategy = controls.strategy.copy(
                                backtrack = slot.backtrack(controls.strategy.backtrack),
                                localSearch = slot.localSearch(controls.strategy.localSearch))))
                val sources = QuadraticSourceArms(
                    sourceArms, minOf(params.maximumCandidates, controls.strategy.backtrack.decisionLimit),
                ) { slot, scope ->
                    val binding = EngineInvocation(prepared.withoutObjective(), ModelIdentity.of(request.problem))
                    val completing = NonlinearIntegerInvocation(
                        request, local(slot, scope), FiniteEngine.BACKTRACK, binding, tuning,
                    )
                    slot.own(AutoCloseable { scope.observe(completing.nativeStats) })
                    completing.pointCompletion()
                }
                result = QuadraticPortfolioInvocation(operation, objective, sense, scoped, native, engine, cores,
                    assumptions)
                    .execute(
                        onAccepted = { publication.accepted(it.objective, it.version) },
                        sources = sources,
                    ) { spec, slot, scope, read ->
                        val strategy = spec.strategy
                        val worker = slot.own(QuadraticIntegerOptimization(request.problem, objective,
                            local(slot, scope), strategy.engine, sense, scope, request.preparedPlan,
                            slot.nativeAllowance(QUADRATIC_NEIGHBORHOOD_DECISIONS), tuning))
                        worker.readIncumbent = read
                        worker.worker(
                            strategy,
                            operation,
                            armId = spec.armId,
                            labelOverride = if (spec.lsArm != null) spec.label else null,
                            lsArm = spec.lsArm,
                        )
                    }
            }
        }
        QuadraticOptimizationExecution(
            result, native.polynomialStats, native.numericalWork, native.work,
            if (result is QuadraticOptimizationResult.Unknown || result is QuadraticOptimizationResult.BestFound) {
                native.declinedResource
            } else native.resource,
        ).also { it.retainPublication(publication.latest) }
    }.withSourceSemantics(request.preparedPlan.sourceSemantics)
}

internal class QuadraticIntegerOptimization(
    private val source: NonlinearIntegerProblem,
    objective: QuadraticObjectiveSpec,
    private val params: NonlinearIntegerTheoryParams,
    engine: FiniteEngine,
    sense: ObjectiveSense,
    native: QuadraticNativeScope,
    plan: PreparedSourcePlan,
    private val neighborhoodDecisions: Long = QUADRATIC_NEIGHBORHOOD_DECISIONS,
    private val tuning: EngineTuning = EngineTuning.DEFAULT,
) : QuadraticWorker(
    "exact-integer-quadratic", "quadratic-integer", plan, objective, sense, limitSense = ObjectiveSense.MINIMIZE,
    gapTolerance = plan.sourceSemantics?.effective?.optimalityTolerance, params.polynomial, native, engine,
) {
    private val controls = params.polynomial
    private val budget = params.nodeBudget ?: controls.strategy.nodeBudget
    private val preparation = PolynomialArithmetic(native.polynomial, controls.polynomialLimits)
    private lateinit var relaxation: QuadraticSourceRelaxation
    override val algebraic: AlgebraicArithmetic get() = relaxation.algebraic
    private lateinit var root: PolynomialCondition
    private var relevantBooleans: Set<Int> = emptySet()
    private var initialized = false
    private var tree: IntegerTree? = null
    override val traversal: AutoCloseable? get() = tree
    private var operation: ExecutionControl = ExecutionControl.Never

    private fun initialize() {
        if (initialized) return
        preparation.step()
        val expression = objective.openPolynomial(source, preparation::step)
        val booleanWork = ArrayDeque<PolynomialRealFormula>()
        val booleanSeen = HashSet<PolynomialRealFormula>()
        val booleanIds = linkedSetOf<Int>()
        booleanWork.addLast(expression.formula)
        while (booleanWork.isNotEmpty()) {
            preparation.step()
            val formula = booleanWork.removeLast()
            if (!booleanSeen.add(formula)) continue
            if (formula is PolynomialRealFormula.BooleanVariable) booleanIds += formula.id.index
            booleanWork.addAll(formula.children())
        }
        relevantBooleans = booleanIds.toSet()
        val canonical = if (sense == ObjectiveSense.MINIMIZE) expression.expression else PolynomialExpression.Product(
            listOf(PolynomialExpression.Constant.of(bigIntOf(-1)), expression.expression),
        )
        relaxation = QuadraticSourceRelaxation(
            expression.formula, canonical, source.boolCount, expression.numericCount, controls, native,
            tuning,
        )
        root = source.integerBounds(pinnedCondition(), relaxation.arithmetic)
        requireNotNull(scope)
        initialized = true
    }

    override fun ready(): Boolean {
        initialize()
        return true
    }

    override fun countedWork(): Long = native.work + minOf(sink.search.searchWork, Long.MAX_VALUE - native.work)

    override fun advanceComplete(global: ExecutionControl, millis: Long, work: Long) {
        operation = global
        initialize()
        readIncumbent()?.let { ledger.accept(it, heuristic = false) }
        val stop = native.polynomial or controls.strategy.backtrack.cancellation or ExecutionControl {
            operation() || budget?.allowance?.exhausted() == true
        }
        if (stop() || params.maximumCandidates == 0L) {
            terminal = partial()
            return
        }
        val search = tree ?: IntegerTree(root, stop, global = true).also { tree = it }
        val end = search.advance(millis, work)
        if (terminal != null || ledger.closeGap(stop)) return
        if (end != null || stop()) terminal = completed(end, stop)
    }

    private fun pinnedCondition(): PolynomialCondition {
        require(assumptions.deductions.isEmpty) { "quadratic open integer assumptions require explicit pins" }
        require(assumptions.bools.keys.all { it in 0 until source.boolCount }) { "quadratic Boolean pin out of range" }
        val integers = assumptions.ints.map { (id, value) ->
            require(id in source.integerCoordinates.indices) { "quadratic integer pin out of range" }
            source.integerCoordinates[id] to BigFraction.ofLong(value)
        }.toMap()
        return PolynomialCondition(assumptions.bools.toMap(), integers, integers)
    }

    override fun complete(): QuadraticOptimizationResult {
        val stop = native.polynomial or controls.strategy.backtrack.cancellation or ExecutionControl {
            budget?.allowance?.exhausted() == true
        }
        if (stop() || params.maximumCandidates == 0L) return partial()
        return IntegerTree(root, stop, global = true).use { search ->
            val end = search.drain()
            terminal ?: completed(end, stop)
        }
    }

    private fun completed(end: BnbTerminal?, stop: ExecutionControl): QuadraticOptimizationResult {
        if (end is BnbTerminal.Unbounded) {
            val ray = end.witness as IntegerRay
            ledger.accept(ray.point, heuristic = false)
            return if (stop()) partial() else ledger.unbounded(ray.proof)
        }
        return if (end != null && end !is BnbTerminal.Stopped && !stop()) ledger.completed(stop) else partial()
    }

    private fun searchNeighborhood(condition: PolynomialCondition, stop: ExecutionControl) {
        if (stop() || params.maximumCandidates == 0L) return
        IntegerTree(condition, stop, global = false).use { acceptRay(it.drain()) }
    }

    private fun acceptRay(end: BnbTerminal?) {
        val ray = (end as? BnbTerminal.Unbounded)?.witness as? IntegerRay
        ray?.let { ledger.accept(it.point, heuristic = true) }
    }

    private inner class TreeRepair(
        condition: PolynomialCondition,
        private val stop: ExecutionControl,
    ) : QuadraticRepair {
        private val tree = IntegerTree(condition, stop, global = false)

        override fun advance(turn: ExecutionControl, work: Long): NeighborhoodResult {
            if (params.maximumCandidates == 0L) return NeighborhoodResult.Undecided
            val end = tree.advance(Long.MAX_VALUE, work, turn)
            if (end == null && !stop()) return NeighborhoodResult.Paused
            acceptRay(end)
            if (repairPoint == null) repairPoint = ledger.incumbent?.takeIf { it !== repairStart }
            return repairPoint?.let { NeighborhoodResult.Witness(it.sample) } ?: NeighborhoodResult.Undecided
        }

        override fun close() = tree.close()
    }

    // A checked point from which the source improves without limit.
    private class IntegerRay(val point: QuadraticIncumbent, val proof: SourceDerivation)

    // The windows and pins of one node. `proof` backs the bound it inherits, and is null when it inherits none.
    private class IntegerNode(val condition: PolynomialCondition, val proof: SourceDerivation?)

    // A best-bound tree over the integer windows under `start`. Its nodes are relaxations over the reals, and it ends
    // branches only in the ledger: an optimum may be algebraic or a limit no point attains, which is no engine
    // incumbent. A neighborhood tree is not `global`: it looks for better points and claims nothing.
    private inner class IntegerTree(
        private val start: PolynomialCondition,
        private val lifetime: ExecutionControl,
        private val global: Boolean,
    ) : BnbTheoryAdapter, AutoCloseable {
        private val maxDecisions = minOf(
            params.maximumCandidates, controls.strategy.backtrack.decisionLimit,
            if (global) Long.MAX_VALUE else neighborhoodDecisions,
        )
        private var decisions = 0L

        // The neighborhood search that owns a repair settles what a turn overspends.
        private val slice = SliceBudget({ countedWork() }, { 0L }, ownsWorkDebt = global)
        private var pause: (() -> Boolean)? = null

        // The node being evaluated, with the arithmetic a slice may have interrupted.
        private var active: BnbNode? = null
        private var relaxing: RetainedArithmeticCursor<QuadraticRelaxationResult>? = null
        private var relaxed: QuadraticRelaxationResult? = null
        private var completing: RetainedArithmeticCursor<BnbIncumbentCheck>? = null

        // No relaxation bounds a node before its Booleans are decided, so one plunge has to get past all of them.
        // Without that, best-bound order visits the open guards breadth first and the frontier doubles at each.
        private val engine = BnbEngine(
            this,
            BnbConfig(rootCutRounds = false, boundPruningTolerance = 0.0, tuning = tuning.bnb).let { base ->
                base.copy(plungeLimit = base.plungeLimit + relevantBooleans.count { it !in start.bools })
            },
            retainPausedNode = true,
        )

        override val integralObjective: Boolean get() = false
        private val BnbNode.state: IntegerNode get() = adapterState as? IntegerNode ?: IntegerNode(start, null)

        fun drain(): BnbTerminal? = engine.runSlice(lifetime)

        // Null when the slice ended or `turn` fired first, or the incumbent closed the declared gap.
        fun advance(millis: Long, work: Long, turn: ExecutionControl = ExecutionControl.Never): BnbTerminal? {
            if (millis == 0L || work == 0L || !slice.begin(millis, work)) return null
            val ended = { slice.expired() || turn() }
            return engine.runSlice(lifetime, lpPause = ended, workExpired = ended)
                .also { slice.noteOverspend() }
        }

        override fun externalIncumbentExactCutoff(): BigFraction? = ledger.incumbent?.value?.let {
            if (sense == ObjectiveSense.MINIMIZE) it.upperBound else BigFraction.ZERO - it.lowerBound
        }

        override fun externalIncumbentCutoff(): Double =
            externalIncumbentExactCutoff()?.ceilingDouble() ?: Double.POSITIVE_INFINITY

        override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
            if (node === active) return BnbPropagationOutcome.Consistent()
            if (node.depth > 0) {
                if (global && ledger.closeGap(lifetime)) return BnbPropagationOutcome.Paused
                if (decisions >= maxDecisions) {
                    return BnbPropagationOutcome.Indeterminate(TerminationReason.BudgetExhausted)
                }
            }
            active = node
            sink.search.observeNode(node.depth)
            return BnbPropagationOutcome.Consistent()
        }

        override fun beforeEvaluation(node: BnbNode, stop: ExecutionControl): BnbBranch? {
            val state = node.state
            val condition = state.condition
            val guard = relevantBooleans.firstOrNull { it !in condition.bools } ?: return null
            return branch(state.proof, listOf(false, true).map { value ->
                PolynomialCondition(condition.bools + (guard to value), condition.lower, condition.upper)
            })
        }

        override fun evaluateNode(
            node: BnbNode,
            stop: ExecutionControl,
            shouldPause: (() -> Boolean)?,
        ): BnbNodeEvaluation {
            pause = shouldPause
            relaxed?.let { return RelaxedNode(it) }
            val query = relaxing ?: relaxation.prepare(node.state.condition, lifetime) { assignment ->
                if (source.integerCoordinates.all { algebraic.exactInteger(assignment.realValue(it)) != null }) {
                    ledger.accept(capture(assignment), heuristic = !global)
                }
            }.also { relaxing = it }
            val result = finish(query) ?: return BnbNodeEvaluation.Paused()
            relaxing = null
            relaxed = result
            if (result is QuadraticRelaxationResult.Infeasible) {
                val proof = QuadraticEngineDerivation.Condition(result.condition)
                if (global) ledger.record(proof)
                return BnbNodeEvaluation.Refuted(proof)
            }
            if (global && node.depth == 0 && result is QuadraticRelaxationResult.Minimum && !lifetime()) {
                ledger.boundRoot(sourceValue(result.value), !result.attained, result.proof)
            }
            return RelaxedNode(result)
        }

        // Null when a slice paused the query or the search ended under it.
        private fun <T : Any> finish(query: RetainedArithmeticCursor<T>): T? {
            while (!lifetime() && pause?.invoke() != true) query.next()?.let { return it }
            return null
        }

        private inner class RelaxedNode(private val result: QuadraticRelaxationResult) : BnbNodePoint {
            private val minimum = result as? QuadraticRelaxationResult.Minimum
            override val exactBound: BigFraction? = minimum?.value?.lowerBound
            override val certifiedBound: Double = exactBound?.floorDouble() ?: Double.NEGATIVE_INFINITY
            override val objective: Double get() = certifiedBound
            override val exactEvidence: Any? get() = minimum?.proof

            override fun check(node: BnbNode, stop: ExecutionControl): BnbIncumbentCheck =
                finish(completing ?: completion(node.state, result).also { completing = it })
                    ?: BnbIncumbentCheck.Paused
        }

        private fun completion(
            state: IntegerNode,
            result: QuadraticRelaxationResult,
        ): RetainedArithmeticCursor<BnbIncumbentCheck> = RetainedArithmeticCursor { own ->
            sequence<BnbIncumbentCheck?> { yield(classify(state, result, own)) }.iterator()
        }

        private suspend fun SequenceScope<BnbIncumbentCheck?>.classify(
            state: IntegerNode,
            result: QuadraticRelaxationResult,
            own: (AutoCloseable?) -> Unit,
        ): BnbIncumbentCheck {
            val condition = state.condition
            val fixed = source.integerCoordinates.all {
                condition.lower[it] != null && condition.lower[it] == condition.upper[it]
            }
            val assignment = when (result) {
                is QuadraticRelaxationResult.Minimum -> result.assignment
                is QuadraticRelaxationResult.Unbounded -> result.assignment
                else -> null
            }
            val exact = assignment?.let { point ->
                source.integerCoordinates.map { algebraic.exactInteger(point.realValue(it)) }
            }
            val integral = exact?.all { it != null } == true
            if (integral) ledger.accept(capture(assignment), heuristic = !global)
            if (result is QuadraticRelaxationResult.Minimum) {
                if (result.attained && integral) return closed(result.assignment, result.value, true, result.proof)
                // The engine compares isolating bounds, so an irrational value that ties the incumbent ends here.
                val best = incumbentValue()
                if (best != null && algebraic.compare(result.value, best) >= 0) {
                    if (global) recordPruned(best, result.proof, condition)
                    return BnbIncumbentCheck.Infeasible
                }
                if (fixed) {
                    check(integral) { "fixed source integer completion is fractional" }
                    return closed(result.assignment, result.value, result.attained, result.proof)
                }
            }
            if (result is QuadraticRelaxationResult.Unbounded && fixed && integral) {
                return unbounded(result.assignment, result.proof)
            }
            val proposed = source.integerCoordinates.associateWith { id ->
                val value = assignment?.realValue(id)?.let(algebraic::ceilInteger)
                    ?: condition.lower[id]?.ceilInteger() ?: condition.upper[id]?.floorInteger() ?: bigIntOf(0)
                BigFraction.ofInteger(value)
            }
            val rounded = condition.tightened(proposed, proposed, relaxation.arithmetic::step)
            when (val candidate = resumeOwned(relaxation.prepare(rounded, lifetime), own)) {
                is QuadraticRelaxationResult.Minimum -> {
                    ledger.accept(capture(candidate.assignment), heuristic = !global)
                    if (result is QuadraticRelaxationResult.Unbounded) {
                        relaxation.integerRecession(
                            condition, candidate.assignment, source.integerCoordinates, lifetime,
                        )?.let {
                            return unbounded(candidate.assignment, QuadraticEngineDerivation.Both(
                                QuadraticEngineDerivation.Condition(condition), QuadraticEngineDerivation.Recession(it),
                            ))
                        }
                    }
                    if (result is QuadraticRelaxationResult.Minimum && integral &&
                        algebraic.compare(candidate.value, result.value) == 0
                    ) return closed(
                        candidate.assignment, result.value, candidate.attained,
                        QuadraticEngineDerivation.Both(result.proof, candidate.proof),
                    )
                }
                is QuadraticRelaxationResult.Unbounded -> {
                    ledger.accept(capture(candidate.assignment), heuristic = !global)
                    return unbounded(candidate.assignment, candidate.proof)
                }
                else -> Unit
            }
            if (result is QuadraticRelaxationResult.Unknown || fixed || lifetime()) {
                if (global && result is QuadraticRelaxationResult.Unknown) result.resource?.let(native::decline)
                return BnbIncumbentCheck.UnresolvedLeaf(Double.NEGATIVE_INFINITY)
            }
            val (id, threshold) = splitPoint(condition, requireNotNull(assignment), requireNotNull(exact), proposed)
            val proof = (result as? QuadraticRelaxationResult.Minimum)?.proof ?: state.proof
            val step: () -> Unit = relaxation.arithmetic::step
            return BnbIncumbentCheck.NeedsBranching(branch(proof, listOf(
                condition.tightened(emptyMap(), mapOf(id to BigFraction.ofInteger(threshold)), step),
                condition.tightened(mapOf(id to BigFraction.ofInteger(threshold + BIG_ONE)), emptyMap(), step),
            )))
        }

        // The coordinate to split and the largest value of its lower half.
        private fun splitPoint(
            condition: PolynomialCondition,
            assignment: QfNraAssignment,
            exact: List<BigInt?>,
            proposed: Map<Int, BigFraction>,
        ): Pair<Int, BigInt> {
            val open = source.integerCoordinates.withIndex().filter { (_, id) ->
                condition.lower[id] == null || condition.lower[id] != condition.upper[id]
            }
            open.firstOrNull { (index, _) -> exact[index] == null }?.let { (_, id) ->
                return id to algebraic.ceilInteger(assignment.realValue(id)) - BIG_ONE
            }
            val id = open.first().value
            val point = proposed.getValue(id)
            val atLower = condition.lower[id]?.let { it >= point } == true
            return id to (if (atLower) point.num else point.num - BIG_ONE)
        }

        private fun branch(proof: SourceDerivation?, conditions: List<PolynomialCondition>) = BnbBranch(
            conditions.map { BnbBranchChild(adapterState = IntegerNode(it, proof)) }, BnbBranchSource.ADAPTER,
        )

        // The ledger holds what the branch is worth, so the tree has nothing left in it.
        private fun closed(
            assignment: QfNraAssignment,
            value: AlgebraicReal,
            attained: Boolean,
            proof: SourceDerivation,
        ): BnbIncumbentCheck {
            val point = capture(assignment)
            ledger.accept(point, heuristic = !global)
            if (global) ledger.record(value, attained, proof)
            else if (repairPoint?.let { ledger.better(point.value, it.value) } != false) repairPoint = point
            return BnbIncumbentCheck.Infeasible
        }

        private fun unbounded(assignment: QfNraAssignment, proof: SourceDerivation): BnbIncumbentCheck =
            BnbIncumbentCheck.Unbounded(IntegerRay(capture(assignment), proof))

        // The incumbent in the direction the tree minimizes.
        private fun incumbentValue(): AlgebraicReal? = ledger.incumbent?.value?.let { sourceValue(it) }

        private fun recordPruned(best: AlgebraicReal, proof: SourceDerivation, condition: PolynomialCondition) {
            ledger.record(best, true, proof)
            ledger.record(QuadraticEngineDerivation.Condition(condition))
        }

        override fun onNodeClosed(node: BnbNode, prunedByBound: Boolean, exactEvidence: Any?) {
            if (prunedByBound && global) {
                val proof = requireNotNull(exactEvidence as? SourceDerivation ?: node.state.proof)
                recordPruned(requireNotNull(incumbentValue()), proof, node.state.condition)
            }
            leave(node)
        }

        override fun onNodeSplit(node: BnbNode, branch: BnbBranch, children: List<BnbNode>) = leave(node)

        // A decision is charged once its node is done, so the last permitted one still counts.
        private fun leave(node: BnbNode) {
            if (node !== active) return
            if (node.depth > 0) {
                decisions++
                budget?.spend()
            }
            release()
        }

        private fun release() {
            active = null
            relaxed = null
            val open = listOfNotNull(relaxing, completing)
            relaxing = null
            completing = null
            open.runAll { it.close() }
        }

        override fun close() = runAll({ release() }, { engine.close() })
    }

    private fun capture(assignment: QfNraAssignment): QuadraticIncumbent {
        check(checkNonlinearSource(source.formula, assignment, relaxation.arithmetic)) {
            "quadratic integer source check failed"
        }
        val integers = source.integerCoordinates.map {
            requireNotNull(algebraic.exactInteger(assignment.realValue(it)))
        }
        val sample = algebraicSample(assignment.bools, integers, source.realCoordinates.map(assignment::realValue))
        return QuadraticIncumbent(sample, objective.evaluateExact(sample, algebraic))
    }

    private fun sourceValue(value: AlgebraicReal): AlgebraicReal =
        if (sense == ObjectiveSense.MINIMIZE) value else algebraic.negate(value)

    private fun integerCenters(stop: ExecutionControl): List<BigFraction> =
        source.integerSeeds(stop, relaxation.arithmetic::step).mapIndexed { id, value ->
            relaxation.arithmetic.step()
            val coordinate = source.integerCoordinates[id]
            val lower = root.lower[coordinate]
            val upper = root.upper[coordinate]
            when {
                lower != null && value < lower -> lower
                upper != null && value > upper -> upper
                else -> value
            }
        }

    override fun openLocalSearch(lsArm: LocalSearchArm?): InstructionSlicedSearch {
        initialize()
        val worker = controls.strategy.localSearch
        val stop = neighborhoodStop()
        val seeds = integerCenters(stop)
        val built = buildNonlinearIntegerLocalSearchModel(source, root, seeds, objective, sense, guideStop = stop)
        val guideObjective = built.linearObjective ?: objective.localSearchObjective(sense)
        val totalReals = built.model.problem.numRealVars
        var completionMoves = 0L
        val completionStop = stop or ExecutionControl { completionMoves >= params.maximumMoves }
        val completion = CandidateCompletion { candidate, cancellation ->
            if (completionMoves >= params.maximumMoves) {
                return@CandidateCompletion Completion.Undecided(work = 0L)
            }
            readIncumbent()?.let { ledger.accept(it, heuristic = true) }
            val previous = ledger.incumbent
            repairPoint = null
            val before = native.work
            val bools = (0 until source.boolCount).associateWith(candidate::boolValue)
            if (bools.any { (id, value) -> root.bools[id]?.let { it != value } == true }) {
                completionMoves++
                return@CandidateCompletion Completion.Refuted(work = 1L)
            }
            if (previous != null && built.sourceRealCount > 0) {
                tryExactPoint(candidate, built)?.let { exactPoint ->
                    val work = alnsNativeInstructions((native.work - before).coerceAtLeast(0L)).coerceAtLeast(1L)
                    if (ledger.improves(exactPoint)) {
                        ledger.accept(exactPoint, heuristic = true)
                        completionMoves++
                        return@CandidateCompletion Completion.Witness(candidate.copy(), work)
                    }
                }
            }
            val pins = built.integerPins(candidate) { source.integerCoordinates[it] }
            val numeric = root.tightened(pins, pins, relaxation.arithmetic::step)
            if (numeric.lower.any { (id, lo) -> numeric.upper[id]?.let { it < lo } == true }) {
                completionMoves++
                return@CandidateCompletion Completion.Refuted(work = 1L)
            }
            val condition = PolynomialCondition(root.bools + bools, numeric.lower, numeric.upper)
            searchNeighborhood(condition, cancellation)
            val work = alnsNativeInstructions((native.work - before).coerceAtLeast(0L)).coerceAtLeast(1L)
            val point = repairPoint ?: ledger.incumbent?.takeIf { it !== previous }
            if (point != null) {
                ledger.accept(point, heuristic = true)
                completionMoves++
                val reals = candidate.reals
                for (r in 0 until minOf(built.sourceRealCount, totalReals)) {
                    reals[r] = point.sample.approximateRealValue(r)
                }
                built.updateAuxReals(candidate, reals)
                Completion.Witness(candidate.copy(reals = reals), work)
            } else {
                completionMoves++
                Completion.Refuted(work = work)
            }
        }
        val lsParams = built.searchParams(
            worker.copy(
                randomSeed = worker.randomSeed ?: 1L,
                maxFlips = if (params.maximumMoves == 0L) 0L else worker.maxFlips,
                onEvent = null,
            ),
            assumptions, completionStop, budget,
        )
        return built.searchEngine(completion, tuning.localSearch, optimizing = true, arm = lsArm)
            .resumable(guideObjective, lsParams)
    }

    private fun tryExactPoint(
        candidate: com.eignex.klause.solution.Sample,
        built: com.eignex.klause.solver.pipeline.polynomial.SymbolicLocalSearchModel,
    ): QuadraticIncumbent? {
        val numeric = MutableList(source.numericCount) { algebraic.rational(BigFraction.ZERO) }
        for (id in 0 until built.sourceIntCount) {
            val coord = source.integerCoordinates[id]
            val value = built.wideIntPins[id] ?: BigFraction.ofLong(candidate.intValue(id))
            val lo = root.lower[coord]
            val hi = root.upper[coord]
            if ((lo != null && value < lo) || (hi != null && value > hi)) return null
            numeric[coord] = algebraic.rational(value)
        }
        for (id in 0 until built.sourceRealCount) {
            val coord = source.realCoordinates[id]
            val value = BigFraction.ofDouble(candidate.approximateRealValue(id)) ?: return null
            val lo = root.lower[coord]
            val hi = root.upper[coord]
            if ((lo != null && value < lo) || (hi != null && value > hi)) return null
            numeric[coord] = algebraic.rational(value)
        }
        val bools = BooleanArray(source.boolCount) { candidate.boolValue(it) }
        val assignment = QfNraAssignment(bools, numeric)
        return if (checkNonlinearSource(source.formula, assignment, relaxation.arithmetic)) {
            capture(assignment)
        } else null
    }

    override fun openNeighborhood(): NeighborhoodAlns {
        initialize()
        val worker = controls.strategy.localSearch
        val maximum = minOf(params.maximumMoves, controls.strategy.alnsIterations.toLong())
        val stop = neighborhoodStop()
        val seeds = integerCenters(stop)
        val intCount = source.integerCoordinates.size
        val total = source.boolCount + intCount + source.realCoordinates.size
        return repairingNeighborhood(
            seed = worker.randomSeed ?: 1L,
            allowance = NeighborhoodAllowance(maximum, worker.moveLimit, budget?.allowance),
            coordinateCount = total,
            releaseFirst = true,
            releaseProposal = { released, radius, random ->
                readIncumbent()?.let { ledger.accept(it, heuristic = true) }
                val lower = mutableMapOf<Int, BigFraction>()
                val upper = mutableMapOf<Int, BigFraction>()
                val bools = mutableMapOf<Int, Boolean>()
                for (id in 0 until source.boolCount) {
                    if (id !in released) {
                        bools[id] = root.bools[id] ?: ledger.incumbent?.sample?.boolValue(id) ?: random.nextBoolean()
                    }
                }
                for (id in 0 until intCount) {
                    val center = ledger.incumbent?.sample?.exactIntValue(id)?.let { BigFraction.ofInteger(it) }
                        ?: seeds[id]
                    val spread = if (source.boolCount + id in released) radius else BigFraction.ZERO
                    lower[id] = center - spread
                    upper[id] = center + spread
                }
                ledger.incumbent?.sample?.algebraicReals?.takeIf {
                    released.none { it < source.boolCount + intCount }
                }?.forEachIndexed { id, value ->
                    val spread = if (source.boolCount + intCount + id in released) radius else BigFraction.ZERO
                    lower[intCount + id] = value.lowerBound - spread
                    upper[intCount + id] = value.upperBound + spread
                }
                NeighborhoodCondition(bools, lower, upper)
            },
        )
    }

    override fun openRepair(neighborhood: NeighborhoodCondition, stop: ExecutionControl): QuadraticRepair? {
        if (neighborhood.bools.any { (id, value) -> root.bools[id]?.let { it != value } == true }) return null
        fun coordinate(id: Int): Int = if (id < source.integerCoordinates.size) source.integerCoordinates[id]
        else source.realCoordinates[id - source.integerCoordinates.size]
        val lower = neighborhood.lower.mapKeys { coordinate(it.key) }
        val upper = neighborhood.upper.mapKeys { coordinate(it.key) }
        val numeric = root.tightened(lower, upper, relaxation.arithmetic::step)
        return TreeRepair(PolynomialCondition(root.bools + neighborhood.bools, numeric.lower, numeric.upper), stop)
    }

    override fun neighborhoodStop(): ExecutionControl =
        native.polynomial or controls.strategy.localSearch.cancellation
}
