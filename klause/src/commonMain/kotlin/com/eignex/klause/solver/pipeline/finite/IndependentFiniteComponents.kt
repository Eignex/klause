package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.engine.runWithin
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SearchGroup
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.portfolio.ResumableBlock
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.incompleteReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteRunEvidence
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveImprovement
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.WeightedClauseObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.independentShare
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.GroupCoordinates
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.ProjectedWeightedClauses
import com.eignex.klause.solver.plan.WeightedGroupCoordinates
import com.eignex.klause.solver.plan.WeightedIndependentLayout
import com.eignex.klause.solver.plan.compactGroups
import com.eignex.klause.solver.plan.extractGroupLayout
import com.eignex.klause.solver.plan.mergeWeightedGroups
import com.eignex.klause.solver.plan.objective
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.projectGroup
import com.eignex.klause.solver.plan.projectGroups
import com.eignex.klause.solver.plan.weighs
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ProjectedDefinitionHints
import com.eignex.klause.solver.source.partitionBlockHints
import com.eignex.klause.solver.source.partitionForBlocks
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.ScanMeter
import com.eignex.klause.util.floorDouble
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.ExactIntSum
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.time.TimeSource

internal fun FinitePipeline.executeIndependent(
    layout: IndependentLayout?,
    request: FiniteExecutionRequest,
    callbacks: FiniteSolveCallbacks,
    weightedLayout: WeightedIndependentLayout? = null,
): FiniteExecution {
    val weighted = request.preparedPlan.weightedClauses
    val activeLayout = if (weighted != null) null else layout
    val activeWeightedLayout = if (weighted != null && weightedLayout?.weighted === weighted) weightedLayout else null
    val hasMultiBlock = (activeLayout != null && activeLayout.groups.size >= 2) ||
        (activeWeightedLayout != null && activeWeightedLayout.groups.size >= 2)
    if (!hasMultiBlock || !request.separable()) return execute(request, callbacks)
    val started = TimeSource.Monotonic.markNow()
    val stop = request.cancellation
    val root = request.problem.rootDeductions as? PropagationResult.Implied ?: return execute(request, callbacks)

    val problem = request.problem
    val objective = request.objective
    val weightedObjective = weighted?.let(::WeightedClauseObjective)
    val componentStats = activeLayout?.stats ?: requireNotNull(activeWeightedLayout).stats
    val joined = BlockPoint(problem)
    val outcomes = ArrayList<String>()
    var stats = SolveStats.EMPTY
    var complete = true
    var reason: TerminationReason? = null
    var direction: List<BigFraction>? = null
    var bound: BigFraction? = objective?.let { BigFraction.ofLong(it.constant) }
        ?: weighted?.let { BigFraction.ofLong(it.fixedCost) }
    var baseBound: BigFraction? = bound
    var activeOptStates: List<ActiveBlockState> = emptyList()
    var retainedSample: Sample? = null
    var retainedValue: BigFraction? = null
    var publishedCount = 0L
    var toleranceDeclined = false
    var allBlocksDecided = true

    fun evaluateParentExact(sample: Sample): BigFraction? =
        objective?.evaluateExact(sample) ?: weightedObjective?.evaluateExact(sample)

    fun optBool(id: Int): Boolean =
        root.boolValueOrNull(id) ?: (request.optimize && objective != null &&
            objective.boolWeightValues.getOrElse(id) { 0L } < 0L)

    fun optInt(id: Int): Long {
        val domain = problem.rootIntDomain(id)
        val coeff = objective?.intCoefficientValues?.getOrElse(id) { 0L } ?: 0L
        return if (request.optimize && coeff < 0L) domain.max else domain.min
    }

    fun interruptedReason(): TerminationReason = when {
        request.deadlineExceeded() -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        request.nodeBudget?.exhausted() == true -> TerminationReason.BudgetExhausted
        else -> TerminationReason.BudgetExhausted
    }

    fun finish(
        verdict: FiniteSolveVerdict,
        sample: Sample? = null,
        gap: BigFraction? = null,
    ): FiniteExecution {
        val elapsed = started.elapsedNow().inWholeMilliseconds
        val run = stats.run.copy(backend = stats.run.backend.ifEmpty { "components" }, wallMs = elapsed)
        val coreGuided = if (stats.coreGuided.lowerBound != null) {
            stats.coreGuided.copy(
                lowerBound = composeCoreGuidedLowerBound(
                    baseBound, problem, root, objective, weighted != null, activeOptStates,
                ),
            )
        } else {
            stats.coreGuided
        }
        val report = stats.copy(
            run = run,
            presolve = PresolveStats(components = componentStats.copy(outcomes = outcomes.toList())),
            coreGuided = coreGuided,
        )
        val composedBound = when {
            verdict == FiniteSolveVerdict.UNSAT -> null
            allBlocksDecided && bound != null -> bound
            weighted != null -> composeWeightedDualBound(baseBound, activeOptStates)
            else -> null
        }
        return FiniteExecution(
            FiniteSolveOutcome.Completed(
                verdict, report, publishedCount, sample, elapsed,
                direction.takeIf { verdict == FiniteSolveVerdict.UNBOUNDED }, gap,
            ).withTerminationReason(reason.takeIf {
                verdict == FiniteSolveVerdict.UNKNOWN || verdict == FiniteSolveVerdict.BEST_FOUND
            }),
            FiniteRunEvidence(
                completeSearchAdmitted = complete,
                componentBound = composedBound,
            ),
        )
    }

    fun finishRefuted(): FiniteExecution {
        outcomes.add(FiniteSolveVerdict.UNSAT.name)
        return finish(FiniteSolveVerdict.UNSAT)
    }

    fun finishInterrupted(): FiniteExecution {
        allBlocksDecided = false
        reason = interruptedReason()
        return finish(FiniteSolveVerdict.UNKNOWN)
    }

    val activeBlocks: List<IndependentSourceProjection>
    val blockHasObjective: BooleanArray
    val blockWeighted: Array<ProjectedWeightedClauses?>
    if (activeWeightedLayout != null) {
        when (val prepared = prepareWeightedActiveBlocks(
            activeWeightedLayout, problem, root, stop, joined, outcomes, requireNotNull(bound),
        )) {
            PreparedActiveBlocks.Refuted -> {
                allBlocksDecided = false
                return finishRefuted()
            }
            PreparedActiveBlocks.Interrupted -> return finishInterrupted()
            PreparedActiveBlocks.Fallback -> return execute(request, callbacks)
            is PreparedActiveBlocks.Ready -> {
                bound = prepared.settledBound
                baseBound = bound
                activeBlocks = prepared.blocks
                blockHasObjective = prepared.hasObjective
                blockWeighted = prepared.weighted
            }
        }
    } else {
        val standardLayout = requireNotNull(activeLayout)
        val groupLayout = standardLayout.selection.extractGroupLayout(standardLayout.groups, stop)
            ?: return execute(request, callbacks)
        val detailedOutcomes = groupLayout.groups.size <= MAX_INDIVIDUAL_OUTCOMES

        // Partition groups into root-fixed, optimistic-clause-satisfied, and active search groups before projecting.
        val fixedGroups = ArrayList<GroupCoordinates>()
        val optimisticGroups = ArrayList<GroupCoordinates>()
        val activeGroups = ArrayList<GroupCoordinates>()
        for (group in groupLayout.groups) {
            if (stop()) return finishInterrupted()
            val fixed = group.reals.isEmpty() &&
                group.bools.all { root.boolValueOrNull(it) != null } &&
                group.ints.all { problem.rootIntDomain(it).let { d -> d.min == d.max } }
            if (fixed) {
                fixedGroups.add(group)
            } else if (group.reals.isEmpty() && group.ints.isEmpty() && group.factors.all { fi ->
                    val factor = problem.factors[fi]
                    factor is Clause && factor.literals.any { lit -> Lit.evaluate(lit, optBool(Lit.variable(lit))) }
                }
            ) {
                optimisticGroups.add(group)
            } else {
                activeGroups.add(group)
            }
        }

        fun recordBatchOutcome(verdict: String, count: Int) {
            if (detailedOutcomes) repeat(count) { outcomes.add(verdict) } else outcomes.add(verdict)
        }

        // Joins groups whose chosen values hold and sends the others to search. A rejection of root-fixed values
        // refutes the model, which like an interruption gives the final result.
        fun settleBatch(groups: List<GroupCoordinates>, rootFixed: Boolean): FiniteExecution? {
            if (groups.isEmpty()) return null
            val checked = verifyDiscreteBatch(
                standardLayout.selection, problem, root, groups, stop, ::optBool, ::optInt,
            )
            if (checked is BatchCheck.Accepted) {
                joined.add(checked.projection, checked.sample)
                if (objective != null) {
                    bound = bound?.plus(checked.projection.objective(objective).evaluateExact(checked.sample))
                }
                recordBatchOutcome(if (request.optimize) FiniteSolveVerdict.OPTIMAL.name else
                    FiniteSolveVerdict.SAT.name, groups.size)
                return null
            }
            if (rootFixed && checked == BatchCheck.Rejected) {
                allBlocksDecided = false
                return finishRefuted()
            }
            if (stop()) return finishInterrupted()
            activeGroups.addAll(groups)
            return null
        }

        settleBatch(fixedGroups, rootFixed = true)?.let { return it }
        settleBatch(optimisticGroups, rootFixed = false)?.let { return it }

        // Resolve unused discrete coordinates directly at their individually optimal root bounds.
        for (id in groupLayout.unusedBools) {
            val value = optBool(id)
            joined.setBool(id, value)
            if (value && objective != null) {
                val weight = objective.boolWeightValues.getOrElse(id) { 0L }
                if (weight != 0L) bound = bound?.plus(BigFraction.ofLong(weight))
            }
        }
        for (id in groupLayout.unusedInts) {
            val value = optInt(id)
            joined.setInt(id, value)
            if (objective != null) {
                val coeff = objective.intCoefficientValues.getOrElse(id) { 0L }
                if (coeff != 0L) bound = bound?.plus(BigFraction.ofLong(coeff) * BigFraction.ofLong(value))
            }
        }
        baseBound = bound
        if (groupLayout.unusedReals.isNotEmpty()) {
            if (activeGroups.isEmpty()) return execute(request, callbacks)
            val first = activeGroups[0]
            activeGroups[0] = GroupCoordinates(first.factors, first.bools, first.ints,
                first.reals + groupLayout.unusedReals)
        }

        fun groupHasObjective(group: GroupCoordinates): Boolean =
            request.optimize && objective?.weighs(group.bools, group.ints, group.reals) == true

        fun groupUnfixedVars(group: GroupCoordinates): Int {
            var count = group.reals.size
            for (id in group.bools) if (root.boolValueOrNull(id) == null) count++
            for (id in group.ints) if (problem.rootIntDomain(id).let { it.min != it.max }) count++
            return count
        }

        val compactedGroups = compactGroups(activeGroups, COMPONENT_COMPACTION_MIN_GROUPS,
            hasObjective = if (request.optimize) ::groupHasObjective else null,
            isTiny = { it.factors.size <= COMPONENT_TINY_MAX_FACTORS && it.reals.isEmpty() }, merge = ::mergeGroups)

        // Solve feasibility-only blocks first (as satisfaction) and smallest blocks before larger ones.
        compactedGroups.sortWith(
            compareBy<GroupCoordinates>(
                { if (groupHasObjective(it)) 1 else 0 }, ::groupUnfixedVars, { it.factors.size },
            ),
        )

        activeBlocks = standardLayout.selection.projectGroups(compactedGroups, stop)
            ?: return execute(request, callbacks)
        blockHasObjective = BooleanArray(compactedGroups.size) { groupHasObjective(compactedGroups[it]) }
        blockWeighted = arrayOfNulls(compactedGroups.size)
    }
    val blockHints = when {
        request.sourceInvocation == null -> null
        request.sourceBlockHints != null -> request.sourceBlockHints.partitionForBlocks(
            problem.numBoolVars, problem.numIntVars, activeBlocks, stop,
        )
        request.sourceMapping != null -> request.sourceInvocation.partitionBlockHints(
            request.sourceMapping, activeBlocks, stop,
        )
        else -> null
    }
    val blockSearchHints = request.searchHints?.partitionForBlocks(
        problem.numBoolVars, problem.numIntVars, activeBlocks.size,
        { activeBlocks[it].bools }, { activeBlocks[it].ints }, stop,
    )
    val blockArms = request.sourceArms?.split(activeBlocks)
    if (stop()) return finishInterrupted()
    val states = Array(activeBlocks.size) { index ->
        ActiveBlockState(
            activeBlocks[index],
            blockHasObjective[index],
            blockHints?.get(index),
            blockSearchHints?.get(index),
            blockArms?.get(index),
            blockWeighted[index],
        )
    }
    var coveredCount = 0

    fun tryCommitJoined(workerLabel: String, allowAfterStop: Boolean): Boolean {
        if (coveredCount != states.size) return false
        val stoppedNow = stop()
        if (stoppedNow && (!allowAfterStop || request.toleranceCheck != null)) return false
        val candidate = joined.sample()
        val candidateValue = evaluateParentExact(candidate)
        if (request.optimize && retainedValue != null && candidateValue != null &&
            candidateValue >= requireNotNull(retainedValue)
        ) return true
        if (request.toleranceCheck != null) {
            if (request.toleranceCheck.invoke(candidate) == false || stop()) {
                if (!stoppedNow && !stop()) toleranceDeclined = true
                return false
            }
        }
        retainedSample = candidate
        retainedValue = candidateValue
        publishedCount++
        val elapsed = started.elapsedNow().inWholeMilliseconds
        if (request.optimize && request.engine != FiniteEngine.FIXED) {
            callbacks.onImprovement(FiniteSolveImprovement(candidate, workerLabel, elapsed,
                requireNotNull(candidateValue).toDouble()))
        } else {
            callbacks.onSample(candidate)
        }
        return true
    }

    fun recordPoint(
        state: ActiveBlockState,
        point: Sample,
        exactValue: BigFraction?,
        workerLabel: String,
        allowAfterStop: Boolean,
    ) {
        if (state.hasPoint && state.hasObjective && exactValue != null &&
            state.bestValue != null && exactValue >= requireNotNull(state.bestValue)
        ) return
        if (!state.hasPoint) {
            state.hasPoint = true
            coveredCount++
        }
        state.bestSample = point
        state.bestValue = exactValue
        joined.add(state.block, point)
        tryCommitJoined(workerLabel, allowAfterStop)
    }

    fun liftRay(block: IndependentSourceProjection, local: List<BigFraction>) {
        val ray = MutableList(problem.numRealVars) { BigFraction.ZERO }
        block.reals.forEachIndexed { index, id -> ray[id] = local[index] }
        direction = ray
    }

    if (states.isEmpty()) {
        tryCommitJoined("components", allowAfterStop = false)
        val sample = retainedSample ?: run {
            reason = if (toleranceDeclined) TerminationReason.RepresentationDeclined else interruptedReason()
            return finish(FiniteSolveVerdict.UNKNOWN)
        }
        return finish(if (request.optimize) FiniteSolveVerdict.OPTIMAL else FiniteSolveVerdict.SAT, sample)
    }

    val companions = request.numericalCompanionParams?.independentShare(states.size)
    val satStates = states.filter { !it.hasObjective }
    val optStates = states.filter { it.hasObjective }
    activeOptStates = optStates

    fun mergeBlockStats(state: ActiveBlockState, blockStats: SolveStats) {
        stats = stats.mergedWith(blockStats)
        val lower = blockStats.coreGuided.lowerBound ?: return
        val previous = state.coreGuidedLower
        if (previous == null || lower > previous) state.coreGuidedLower = lower
    }

    fun recordFeasible(state: ActiveBlockState, point: Sample) {
        state.outcome = if (request.optimize) FiniteSolveVerdict.OPTIMAL.name else FiniteSolveVerdict.SAT.name
        state.lowerBound = BigFraction.ZERO
        recordPoint(state, point, BigFraction.ZERO, "components", allowAfterStop = true)
    }

    fun recordUnsettled(state: ActiveBlockState, cause: TerminationReason?) {
        state.outcome = FiniteSolveVerdict.UNKNOWN.name
        allBlocksDecided = false
        reason = reason ?: cause ?: TerminationReason.BudgetExhausted
    }

    // Runs a feasibility block to the end of its search; false when that refutes it.
    fun solveWhole(state: ActiveBlockState, child: FiniteExecutionRequest): Boolean {
        var witness: Sample? = null
        val execution = execute(child, FiniteSolveCallbacks({ witness = it }, { witness = it.sample }))
        val result = execution.completed()
        stats = stats.mergedWith(result.stats)
        state.completeAdmitted = execution.evidence.completeSearchAdmitted == true
        state.finished = true
        if (result.verdict == FiniteSolveVerdict.UNSAT) return false
        val point = result.bestSample ?: witness
        if (point != null) recordFeasible(state, point) else recordUnsettled(state, result.terminationReason)
        return true
    }

    // Feasibility-only blocks run as satisfaction: any single point proves a zero objective contribution.
    if (satStates.size >= 2 && !request.optimize) {
        var satRefuted = false
        var phaseNodes = COMPONENT_INITIAL_SLICE_NODES
        var phaseMillis = COMPONENT_INITIAL_SLICE_MS
        try {
            while (!satRefuted && !stop() && request.nodeBudget?.exhausted() != true) {
                val pending = satStates.filter { !it.finished }
                if (pending.isEmpty()) break
                val lone = pending.size == 1
                var remaining = pending.size
                for (state in pending) {
                    if (stop() || request.nodeBudget?.exhausted() == true) break
                    val activeRemaining = remaining.coerceAtLeast(1)
                    val child = state.child
                        ?: request.child(state, root, companions, optimize = false)?.also { state.child = it }
                    if (child == null) {
                        allBlocksDecided = false
                        state.finished = true
                        remaining--
                        break
                    }
                    val resumable = state.resumableSolve ?: try {
                        openResumableSolve(child)?.also {
                            state.resumableSolve = it
                            state.completeAdmitted = it.completeSearchAdmitted
                        }
                    } catch (stopped: SearchInitializationCancelled) {
                        stats = stats.mergedWith(stopped.stats)
                        reason = reason ?: interruptedReason()
                        break
                    }
                    if (resumable == null) {
                        remaining--
                        state.child = null
                        if (!solveWhole(state, child)) {
                            satRefuted = true
                            break
                        }
                        continue
                    }
                    val sliceNodes = if (lone) -1L else request.sliceNodes(phaseNodes, activeRemaining)
                    val sliceMillis =
                        if (lone) Long.MAX_VALUE else request.sliceMillis(phaseMillis, stop, activeRemaining + 1)
                    val solved = resumable.handle.runSlice(stop, sliceMillis, sliceNodes) ?: continue
                    resumable.close()
                    stats = stats.mergedWith(resumable.stats)
                    state.resumableSolve = null
                    state.finished = true
                    remaining--
                    state.child = null
                    when (solved) {
                        is SolveResult.Unsat -> {
                            state.outcome = FiniteSolveVerdict.UNSAT.name
                            satRefuted = true
                            break
                        }
                        is SolveResult.Sat -> recordFeasible(state, solved.assignment)
                        is SolveResult.Unknown -> recordUnsettled(state, solved.reason)
                    }
                }
                phaseNodes = growSlice(phaseNodes, COMPONENT_MAX_SLICE_NODES)
                phaseMillis = growSlice(phaseMillis, COMPONENT_MAX_SLICE_MS)
            }
        } finally {
            for (state in satStates) {
                val open = state.resumableSolve ?: continue
                state.resumableSolve = null
                open.close()
                stats = stats.mergedWith(open.stats)
            }
        }
        if (satRefuted) return finishRefuted()
        for (state in satStates) {
            if (!state.finished) allBlocksDecided = false
            outcomes.add(state.outcome ?: FiniteSolveVerdict.UNKNOWN.name)
            complete = complete && state.completeAdmitted
        }
    } else for (state in satStates) {
        if (stop() || request.nodeBudget?.exhausted() == true) {
            allBlocksDecided = false
            break
        }
        val child = request.child(state, root, companions, optimize = false) ?: run {
            allBlocksDecided = false
            break
        }
        val feasible = solveWhole(state, child)
        complete = complete && state.completeAdmitted
        if (!feasible) return finishRefuted()
        outcomes.add(requireNotNull(state.outcome))
    }

    fun applyCompleted(
        state: ActiveBlockState,
        child: FiniteExecutionRequest,
        result: FiniteSolveOutcome.Completed,
        evidence: FiniteRunEvidence,
        point: Sample?,
    ) {
        mergeBlockStats(state, result.stats)
        state.completeAdmitted = state.completeAdmitted && evidence.completeSearchAdmitted == true
        if (point != null) {
            val exact = child.evaluateExact(point)
            recordPoint(state, point, exact, "components", allowAfterStop = true)
            result.unboundedDirection?.let { liftRay(state.block, it) }
        }
        val lower = when {
            result.gapBound != null -> result.gapBound
            result.verdict == FiniteSolveVerdict.OPTIMAL && point != null -> child.evaluateExact(point)
            else -> evidence.nativeObjectiveBound?.value
        }
        if (lower != null && (state.lowerBound == null || lower > requireNotNull(state.lowerBound))) {
            state.lowerBound = lower
        }
        if (result.verdict == FiniteSolveVerdict.OPTIMAL || result.verdict == FiniteSolveVerdict.UNBOUNDED) {
            state.finished = true
            state.outcome = result.verdict.name
        } else if (result.verdict == FiniteSolveVerdict.UNKNOWN ||
            result.verdict == FiniteSolveVerdict.BEST_FOUND
        ) {
            reason = reason ?: result.terminationReason ?: TerminationReason.BudgetExhausted
            state.outcome = if (state.hasPoint) FiniteSolveVerdict.BEST_FOUND.name else
                FiniteSolveVerdict.UNKNOWN.name
        }
    }

    fun applyMinimizeTerminal(
        state: ActiveBlockState,
        child: FiniteExecutionRequest,
        resumable: ResumableBlock<ResumableSearch>,
        terminal: MinimizeResult,
    ): Boolean {
        state.finished = true
        val point = (terminal as? MinimizeResult.WithSample)?.sample
        val exact = point?.let(child::evaluateExact)
        if (point != null) recordPoint(state, point, exact, resumable.workerLabel, allowAfterStop = true)
        when (terminal) {
            is MinimizeResult.Infeasible -> {
                state.outcome = FiniteSolveVerdict.UNSAT.name
                return true
            }
            is MinimizeResult.Optimal -> {
                state.lowerBound = terminal.gapBound?.let(BigFraction::ofDouble) ?: exact
                state.outcome = FiniteSolveVerdict.OPTIMAL.name
            }
            is MinimizeResult.Unbounded -> {
                liftRay(state.block, terminal.direction)
                state.outcome = FiniteSolveVerdict.UNBOUNDED.name
            }
            is MinimizeResult.BestFound, is MinimizeResult.Unknown -> {
                state.lowerBound = resumable.nativeObjectiveBound?.value ?: state.lowerBound
                state.outcome = if (state.hasPoint) FiniteSolveVerdict.BEST_FOUND.name else
                    FiniteSolveVerdict.UNKNOWN.name
                reason = reason ?: terminal.incompleteReason
            }
        }
        return false
    }

    if (optStates.size == 1) {
        val state = optStates[0]
        if (!stop() && request.nodeBudget?.exhausted() != true) {
            val child = request.child(state, root, companions, optimize = true)
            if (child != null) {
                var lastSample: Sample? = null
                val execution = execute(
                    child,
                    FiniteSolveCallbacks(
                        onSample = { sample ->
                            lastSample = sample
                            recordPoint(state, sample, child.evaluateExact(sample), "components",
                                allowAfterStop = false)
                        },
                        onImprovement = { improvement ->
                            lastSample = improvement.sample
                            recordPoint(state, improvement.sample,
                                child.evaluateExact(improvement.sample), improvement.workerLabel,
                                allowAfterStop = false)
                        },
                    ),
                )
                val result = execution.completed()
                if (result.verdict == FiniteSolveVerdict.UNSAT) {
                    mergeBlockStats(state, result.stats)
                    return finishRefuted()
                }
                applyCompleted(state, child, result, execution.evidence, result.bestSample ?: lastSample)
                state.finished = true
                outcomes.add(state.outcome ?: FiniteSolveVerdict.UNKNOWN.name)
                complete = complete && state.completeAdmitted
                bound = state.lowerBound?.let { bound?.plus(it) }
            } else {
                allBlocksDecided = false
            }
        } else {
            allBlocksDecided = false
        }
    } else if (optStates.size >= 2) {
        var refuted = false

        fun parentGapClosed(): Boolean {
            val value = retainedValue ?: return false
            var sum = bound ?: return false
            for (state in optStates) {
                val lower = state.lowerBound ?: return false
                sum += lower
            }
            return value == sum || request.optimalityGap?.closes(value, sum) == true
        }

        fun ensureResumable(state: ActiveBlockState): ResumableBlock<ResumableSearch>? {
            state.resumable?.let { return it }
            val fullChild = state.child
                ?: request.child(state, root, companions, optimize = true)?.also { state.child = it }
            if (fullChild == null) {
                state.finished = true
                allBlocksDecided = false
                return null
            }
            return try {
                openResumableOptimize(fullChild)?.also {
                    state.resumable = it
                    state.completeAdmitted = it.completeSearchAdmitted
                } ?: run {
                    state.finished = true
                    allBlocksDecided = false
                    null
                }
            } catch (stopped: SearchInitializationCancelled) {
                mergeBlockStats(state, stopped.stats)
                reason = reason ?: interruptedReason()
                state.finished = true
                allBlocksDecided = false
                null
            }
        }

        fun runBlockTurn(
            state: ActiveBlockState,
            decisionCap: Long,
            sliceMillis: Long,
            yieldOnPoint: Boolean,
        ): Boolean {
            val resumable = ensureResumable(state) ?: return false
            val fullChild = state.child ?: return false
            val startSpent = request.nodeBudget?.spent ?: 0L
            var yieldAfterPoint = false
            val onIncumbent: (MinimizeResult.WithSample) -> Unit = { inc ->
                recordPoint(state, inc.sample, fullChild.evaluateExact(inc.sample),
                    resumable.workerLabel, allowAfterStop = false)
                if (yieldOnPoint) yieldAfterPoint = true
            }
            val terminal = try {
                val handle = resumable.handle
                val sliceNodes = when {
                    decisionCap < 0L -> -1L
                    resumable.boundsDecisionsDirectly -> decisionCap
                    request.nodeBudget != null -> maxOf(decisionCap, COMPONENT_MIN_WORK_SLICE_NODES)
                    else -> decisionCap
                }
                if (decisionCap < 0L && sliceMillis == Long.MAX_VALUE && !yieldOnPoint) {
                    handle.runSlice(stop, Long.MAX_VALUE, -1L, onIncumbent)
                } else {
                    val pause = Cancellation {
                        yieldAfterPoint || (decisionCap >= 0L && !resumable.boundsDecisionsDirectly &&
                            request.nodeBudget != null && request.nodeBudget.spent - startSpent >= decisionCap)
                    }
                    handle.runWithin(SliceAllowance(stop, sliceMillis, sliceNodes, pause = pause), onIncumbent)
                }
            } catch (_: SearchInitializationCancelled) {
                reason = reason ?: interruptedReason()
                null
            }
            if (terminal == null) return false
            val blockRefuted = applyMinimizeTerminal(state, fullChild, resumable, terminal)
            resumable.close()
            mergeBlockStats(state, resumable.stats)
            if (state.lowerBound == null) state.lowerBound = resumable.nativeObjectiveBound?.value
            state.resumable = null
            state.child = null
            return blockRefuted
        }

        fun runRounds(improving: Boolean) {
            var phaseNodes = COMPONENT_INITIAL_SLICE_NODES
            var phaseMillis = COMPONENT_INITIAL_SLICE_MS
            while (!refuted && !(improving && direction != null) && !stop() &&
                request.nodeBudget?.exhausted() != true
            ) {
                if (improving && parentGapClosed()) break
                val pending = optStates.filter { !it.finished && (improving || !it.hasPoint) }
                if (pending.isEmpty()) break
                val lone = pending.size == 1
                val yieldOnPoint = !improving && !(lone && optStates.count { !it.finished } == 1)
                var remaining = pending.size
                var progressed = false
                for (state in pending) {
                    if (stop() || request.nodeBudget?.exhausted() == true) break
                    if (improving && (direction != null || parentGapClosed())) break
                    val activeRemaining = remaining.coerceAtLeast(1)
                    val decisionCap = if (lone) -1L else request.sliceNodes(phaseNodes, activeRemaining)
                    val sliceMillis = if (lone) Long.MAX_VALUE
                    else request.sliceMillis(phaseMillis, stop, if (improving) activeRemaining else activeRemaining + 1)
                    progressed = true
                    if (runBlockTurn(state, decisionCap, sliceMillis, yieldOnPoint)) {
                        refuted = true
                        break
                    }
                    if (state.finished || (!improving && state.hasPoint)) remaining--
                }
                if (!progressed) break
                phaseNodes = growSlice(phaseNodes, COMPONENT_MAX_SLICE_NODES)
                phaseMillis = growSlice(phaseMillis, COMPONENT_MAX_SLICE_MS)
            }
        }

        try {
            // Give blocks without a point the first slices and pause upon landing a point, then resume unfinished
            // blocks with their own cutoffs to improve incumbents and prove optimality.
            runRounds(improving = false)
            if (!refuted && coveredCount == states.size) runRounds(improving = true)
        } finally {
            for (state in optStates) {
                val handle = state.resumable ?: continue
                state.resumable = null
                handle.close()
                mergeBlockStats(state, handle.stats)
                if (state.lowerBound == null) state.lowerBound = handle.nativeObjectiveBound?.value
            }
        }
        if (refuted) return finishRefuted()
        for (state in optStates) {
            if (!state.finished) allBlocksDecided = false
            val label = state.outcome ?: if (state.hasPoint) FiniteSolveVerdict.BEST_FOUND.name else
                FiniteSolveVerdict.UNKNOWN.name
            outcomes.add(label)
            complete = complete && state.completeAdmitted
            bound = state.lowerBound?.let { bound?.plus(it) }
        }
    }

    if (retainedSample == null && coveredCount == states.size) {
        tryCommitJoined("components", allowAfterStop = true)
    }

    val sample = retainedSample
    if (sample == null) {
        reason = if (toleranceDeclined) TerminationReason.RepresentationDeclined
        else reason ?: interruptedReason()
        return finish(FiniteSolveVerdict.UNKNOWN)
    }
    if (!request.optimize) return finish(FiniteSolveVerdict.SAT, sample)
    if (direction != null) return finish(FiniteSolveVerdict.UNBOUNDED, sample)
    val value = retainedValue ?: requireNotNull(evaluateParentExact(sample))
    val proved = bound.takeIf { allBlocksDecided }
    if (proved != null && (value == proved || request.optimalityGap?.closes(value, proved) == true)) {
        val gapBound = if (proved < value) BigFraction.ofDouble(proved.floorDouble()) else null
        return finish(FiniteSolveVerdict.OPTIMAL, sample, gapBound)
    }
    reason = reason ?: interruptedReason()
    return finish(FiniteSolveVerdict.BEST_FOUND, sample)
}

// A separable request never asks for a dry run.
private fun FiniteExecution.completed(): FiniteSolveOutcome.Completed = outcome as FiniteSolveOutcome.Completed

private fun composeCoreGuidedLowerBound(
    baseBound: BigFraction?,
    problem: BakedProblem,
    root: PropagationResult.Implied,
    objective: LinearObjective?,
    weighted: Boolean,
    optStates: List<ActiveBlockState>,
): BigInt? {
    if ((!weighted && objective == null) || baseBound == null || baseBound.den != BIG_ONE) return null
    var total = baseBound.num
    for (state in optStates) {
        val fallback = if (weighted) {
            BIG_ZERO
        } else {
            trivialComponentLowerBound(state.block, problem, root, requireNotNull(objective))
        }
        val blockLower = state.coreGuidedLower ?: state.lowerBound?.floorInteger() ?: fallback ?: return null
        total += blockLower
    }
    return total
}

private fun composeWeightedDualBound(
    baseBound: BigFraction?,
    optStates: List<ActiveBlockState>,
): BigFraction? {
    var total = baseBound ?: return null
    for (state in optStates) {
        val lower = state.lowerBound
        if (lower != null && lower > BigFraction.ZERO) total += lower
    }
    return total
}

private sealed class PreparedActiveBlocks {
    class Ready(
        val blocks: List<IndependentSourceProjection>,
        val hasObjective: BooleanArray,
        val weighted: Array<ProjectedWeightedClauses?>,
        val settledBound: BigFraction,
    ) : PreparedActiveBlocks()

    data object Refuted : PreparedActiveBlocks()
    data object Interrupted : PreparedActiveBlocks()
    data object Fallback : PreparedActiveBlocks()
}

private fun prepareWeightedActiveBlocks(
    layout: WeightedIndependentLayout,
    problem: BakedProblem,
    root: PropagationResult.Implied,
    stop: ExecutionControl,
    joined: BlockPoint,
    outcomes: ArrayList<String>,
    initialBound: BigFraction,
): PreparedActiveBlocks {
    val groupLayout = layout.extractGroupLayout(stop) ?: return PreparedActiveBlocks.Fallback
    val weighted = layout.weighted
    var bound = initialBound
    val detailedOutcomes = groupLayout.groups.size <= MAX_INDIVIDUAL_OUTCOMES
    fun recordBatchOutcome(verdict: String, count: Int) {
        if (detailedOutcomes) repeat(count) { outcomes.add(verdict) } else outcomes.add(verdict)
    }
    val fixedGroups = ArrayList<WeightedGroupCoordinates>()
    val optimisticGroups = ArrayList<WeightedGroupCoordinates>()
    val singleVarSoftGroups = ArrayList<WeightedGroupCoordinates>()
    val activeGroups = ArrayList<WeightedGroupCoordinates>()
    val polarity = ByteArray(problem.numBoolVars)
    val optimisticValues = BooleanArray(problem.numBoolVars) { root.boolValueOrNull(it) ?: false }
    for (group in groupLayout.groups) {
        if (stop()) return PreparedActiveBlocks.Interrupted
        when {
            group.bools.all { root.boolValueOrNull(it) != null } -> fixedGroups.add(group)
            group.factors.isEmpty() && group.bools.size == 1 -> singleVarSoftGroups.add(group)
            else -> {
                val optimistic = isOptimisticallyZeroCost(
                    problem, weighted, root, group, polarity, optimisticValues, stop,
                ) ?: return PreparedActiveBlocks.Interrupted
                if (optimistic) optimisticGroups.add(group) else activeGroups.add(group)
            }
        }
    }
    if (fixedGroups.isNotEmpty()) {
        val merged = mergeWeightedGroups(fixedGroups)
        if (merged.factors.isNotEmpty()) {
            val batch = listOf(GroupCoordinates(merged.factors, merged.bools, emptyIntArray(), emptyIntArray()))
            val checked = verifyDiscreteBatch(
                layout.selection, problem, root, batch, stop, { root.boolValueOrNull(it) ?: false }, { 0L },
            )
            when (checked) {
                is BatchCheck.Accepted -> {
                    joined.add(checked.projection, checked.sample)
                    val fixedSoftCost = evaluateSoftClausesExact(weighted, merged.softClauses, stop) {
                        root.boolValueOrNull(it) ?: false
                    } ?: return PreparedActiveBlocks.Interrupted
                    bound += fixedSoftCost
                    recordBatchOutcome(FiniteSolveVerdict.OPTIMAL.name, fixedGroups.size)
                }
                BatchCheck.Rejected -> return PreparedActiveBlocks.Refuted
                BatchCheck.Indeterminate -> {
                    if (stop()) return PreparedActiveBlocks.Interrupted
                    activeGroups.addAll(fixedGroups)
                }
            }
        } else {
            if (stop.stoppedAfter(merged.bools.size.toLong())) return PreparedActiveBlocks.Interrupted
            for (v in merged.bools) joined.setBool(v, requireNotNull(root.boolValueOrNull(v)))
            val fixedSoftCost = evaluateSoftClausesExact(weighted, merged.softClauses, stop) {
                requireNotNull(root.boolValueOrNull(it))
            } ?: return PreparedActiveBlocks.Interrupted
            bound += fixedSoftCost
            recordBatchOutcome(FiniteSolveVerdict.OPTIMAL.name, fixedGroups.size)
        }
    }
    if (optimisticGroups.isNotEmpty()) {
        val merged = mergeWeightedGroups(optimisticGroups)
        if (merged.factors.isNotEmpty()) {
            val batch = listOf(GroupCoordinates(merged.factors, merged.bools, emptyIntArray(), emptyIntArray()))
            val checked = verifyDiscreteBatch(
                layout.selection, problem, root, batch, stop, { optimisticValues[it] }, { 0L },
            )
            if (checked is BatchCheck.Accepted) {
                joined.add(checked.projection, checked.sample)
                recordBatchOutcome(FiniteSolveVerdict.OPTIMAL.name, optimisticGroups.size)
            } else {
                if (stop()) return PreparedActiveBlocks.Interrupted
                activeGroups.addAll(optimisticGroups)
            }
        } else {
            if (stop.stoppedAfter(merged.bools.size.toLong())) return PreparedActiveBlocks.Interrupted
            for (v in merged.bools) joined.setBool(v, optimisticValues[v])
            recordBatchOutcome(FiniteSolveVerdict.OPTIMAL.name, optimisticGroups.size)
        }
    }
    for (group in singleVarSoftGroups) {
        if (stop()) return PreparedActiveBlocks.Interrupted
        val variable = group.bools[0]
        val costFalse = evaluateSoftClausesExact(weighted, group.softClauses, stop) { false }
            ?: return PreparedActiveBlocks.Interrupted
        val costTrue = evaluateSoftClausesExact(weighted, group.softClauses, stop) { true }
            ?: return PreparedActiveBlocks.Interrupted
        val bestValue = costTrue < costFalse
        joined.setBool(variable, bestValue)
        bound += if (bestValue) costTrue else costFalse
        recordBatchOutcome(FiniteSolveVerdict.OPTIMAL.name, 1)
    }
    if (stop.stoppedAfter(groupLayout.unusedBools.size.toLong())) return PreparedActiveBlocks.Interrupted
    for (id in groupLayout.unusedBools) joined.setBool(id, root.boolValueOrNull(id) ?: false)
    val compacted = compactGroups(
        activeGroups,
        COMPONENT_COMPACTION_MIN_GROUPS,
        hasObjective = { it.softClauses.isNotEmpty() },
        isTiny = { false },
        merge = ::mergeWeightedGroups,
    )
    compacted.sortWith(
        compareBy<WeightedGroupCoordinates>(
            { if (it.softClauses.isNotEmpty()) 1 else 0 },
            { group -> group.bools.count { root.boolValueOrNull(it) == null } },
            { it.factors.size + it.softClauses.size },
        ),
    )
    val projected = layout.projectGroups(compacted, stop) ?: return PreparedActiveBlocks.Fallback
    return PreparedActiveBlocks.Ready(
        blocks = projected.map { it.projection },
        hasObjective = BooleanArray(projected.size) { projected[it].weighted != null },
        weighted = Array(projected.size) { projected[it].weighted },
        settledBound = bound,
    )
}

private const val SEEN_POSITIVE: Int = 1
private const val SEEN_NEGATIVE: Int = 2

private fun isOptimisticallyZeroCost(
    problem: BakedProblem,
    weighted: WeightedClauseSource,
    root: PropagationResult.Implied,
    group: WeightedGroupCoordinates,
    polarity: ByteArray,
    values: BooleanArray,
    stop: ExecutionControl,
): Boolean? = ScanMeter(stop).use { scan ->
    for (fi in group.factors) {
        val factor = problem.factors[fi]
        if (factor !is Clause) return false.takeIf { scan.check() }
        if (factor.tautological) continue
        val lits = factor.literals
        if (!scan.visit(1L + lits.size)) return null
        for (lit in lits) {
            val bit = if (Lit.isPositive(lit)) SEEN_POSITIVE else SEEN_NEGATIVE
            polarity[Lit.variable(lit)] = (polarity[Lit.variable(lit)].toInt() or bit).toByte()
        }
    }
    for (s in group.softClauses) {
        val lits = weighted.softLiterals[s]
        if (!scan.visit(1L + lits.size)) return null
        for (lit in lits) {
            val bit = if (Lit.isPositive(lit)) SEEN_POSITIVE else SEEN_NEGATIVE
            polarity[Lit.variable(lit)] = (polarity[Lit.variable(lit)].toInt() or bit).toByte()
        }
    }
    if (!scan.visit(group.bools.size.toLong())) return null
    for (v in group.bools) {
        if (root.boolValueOrNull(v) == null) values[v] = polarity[v].toInt() == SEEN_POSITIVE
    }
    for (fi in group.factors) {
        val clause = problem.factors[fi] as Clause
        val lits = clause.literals
        if (!scan.visit(1L + lits.size)) return null
        if (!clause.tautological && lits.none { Lit.evaluate(it, values[Lit.variable(it)]) }) {
            return false.takeIf { scan.check() }
        }
    }
    for (s in group.softClauses) {
        val lits = weighted.softLiterals[s]
        if (!scan.visit(1L + lits.size)) return null
        if (lits.none { Lit.evaluate(it, values[Lit.variable(it)]) }) {
            return false.takeIf { scan.check() }
        }
    }
    true.takeIf { scan.check() }
}

private inline fun evaluateSoftClausesExact(
    weighted: WeightedClauseSource,
    softClauses: IntArray,
    stop: ExecutionControl,
    valueOf: (Int) -> Boolean,
): BigFraction? = ScanMeter(stop).use { scan ->
    val sum = ExactIntSum()
    for (s in softClauses) {
        val lits = weighted.softLiterals[s]
        if (!scan.visit(1L + lits.size)) return null
        var satisfied = false
        for (lit in lits) {
            if (Lit.evaluate(lit, valueOf(Lit.variable(lit)))) {
                satisfied = true
                break
            }
        }
        if (!satisfied) sum.addDelta(weighted.softWeights[s], 0, 1)
    }
    sum.toFraction().takeIf { scan.check() }
}

private fun trivialComponentLowerBound(
    block: IndependentSourceProjection,
    problem: BakedProblem,
    root: PropagationResult.Implied,
    objective: LinearObjective,
): BigInt? {
    for (id in block.reals) {
        if (objective.realCoefficientValues.getOrElse(id) { 0.0 } != 0.0) return null
    }
    var lower = BIG_ZERO
    for (id in block.bools) {
        val weight = objective.boolWeightValues.getOrElse(id) { 0L }
        if (weight == 0L) continue
        val pinned = root.boolValueOrNull(id)
        if (pinned == true || (pinned == null && weight < 0L)) lower += bigIntOf(weight)
    }
    for (id in block.ints) {
        val coefficient = objective.intCoefficientValues.getOrElse(id) { 0L }
        if (coefficient == 0L) continue
        val extreme = if (coefficient > 0L) {
            if (!problem.intBounds.hasLower(id)) return null
            problem.rootIntDomain(id).min
        } else {
            if (!problem.intBounds.hasUpper(id)) return null
            problem.rootIntDomain(id).max
        }
        lower += bigIntOf(coefficient) * bigIntOf(extreme)
    }
    return lower
}

internal fun mergeGroups(groups: List<GroupCoordinates>): GroupCoordinates {
    val factors = IntArrayList()
    val bools = IntArrayList()
    val ints = IntArrayList()
    val reals = IntArrayList()
    for (group in groups) {
        for (f in group.factors) factors.add(f)
        for (b in group.bools) bools.add(b)
        for (x in group.ints) ints.add(x)
        for (r in group.reals) reals.add(r)
    }
    return GroupCoordinates(factors.toIntArray(), bools.toIntArray(), ints.toIntArray(), reals.toIntArray())
}

private sealed class BatchCheck {
    class Accepted(val projection: IndependentSourceProjection, val sample: Sample) : BatchCheck()
    data object Rejected : BatchCheck()
    data object Indeterminate : BatchCheck()
}

private fun verifyDiscreteBatch(
    selection: PreparedFactorProjections,
    parent: BakedProblem,
    root: PropagationResult.Implied,
    groups: List<GroupCoordinates>,
    stop: ExecutionControl,
    boolValue: (Int) -> Boolean,
    intValue: (Int) -> Long,
): BatchCheck {
    val projection = selection.projectGroup(mergeGroups(groups), stop) ?: return BatchCheck.Indeterminate
    val baked = projection.bakeFrom(parent, root, stop)
    if (stop()) return BatchCheck.Indeterminate
    val sample = Sample(
        BooleanArray(projection.bools.size) { boolValue(projection.bools[it]) },
        LongArray(projection.ints.size) { intValue(projection.ints[it]) },
    )
    return when (FinitePointCheck(baked).check(Candidate(sample, Unit), stop, onWork = { stop.charge(it) })) {
        is Verification.Accepted -> BatchCheck.Accepted(projection, sample)
        is Verification.Rejected -> BatchCheck.Rejected
        is Verification.Indeterminate -> BatchCheck.Indeterminate
    }
}

private fun IndependentSourceProjection.bakeFrom(
    parent: BakedProblem,
    root: PropagationResult.Implied,
    cancellation: ExecutionControl,
): BakedProblem {
    val model = selection.problem
    val fixed = IntArrayList()
    for (local in bools.indices) {
        if (root.boolValueOrNull(bools[local]) != null) fixed.add(local)
    }
    val pins = PropagationResult.Implied(
        fixed.toIntArray(),
        BooleanArray(fixed.size) { requireNotNull(root.boolValueOrNull(bools[fixed[it]])) },
        IntArray(0),
        LongArray(0),
    )
    return BakedProblem(
        model.numBoolVars, model.numIntVars, Array(ints.size) { parent.rootIntDomain(ints[it]) },
        model.factors, pins, model.impliedFactorMask, model.hasSymmetryBreaking,
        model.numRealVars, model.realLower, model.realUpper,
        modelBounds = model.intBounds, cancellation = cancellation, alreadyFolded = true,
        settings = model.settings, projectionProviders = selection.providers,
        projectionSelection = selection::forEngineView, semantics = model.semantics,
        rootDomainRefutation = false, trustedRootDeductions = pins,
    )
}

private fun deadlineSliceMillis(stop: ExecutionControl, parts: Int): Long {
    val end = stop.deadline() ?: return Long.MAX_VALUE
    val remaining = (-end.elapsedNow()).inWholeMilliseconds
    if (remaining <= 0L) return 1L
    return maxOf(COMPONENT_MIN_DEADLINE_SLICE_MS, remaining / parts.coerceAtLeast(1))
}

private fun FiniteExecutionRequest.sliceNodes(phaseNodes: Long, remaining: Int): Long = nodeBudget?.let {
    minOf(phaseNodes, (it.decisionsLeft() + remaining - 1L) / remaining).coerceAtLeast(1L)
} ?: phaseNodes

private fun FiniteExecutionRequest.sliceMillis(phaseMillis: Long, stop: ExecutionControl, parts: Int): Long {
    val deadline = deadlineSliceMillis(stop, parts)
    return if (nodeBudget != null) deadline else minOf(phaseMillis, deadline)
}

private fun growSlice(current: Long, cap: Long): Long =
    if (current >= cap / 2L) cap else current * 2L

private class ActiveBlockState(
    val block: IndependentSourceProjection,
    val hasObjective: Boolean,
    val blockHints: ProjectedDefinitionHints? = null,
    val searchHints: SearchHints? = null,
    val sourceArms: FiniteSourceArms? = null,
    val weighted: ProjectedWeightedClauses? = null,
) {
    var hasPoint: Boolean = false
    var finished: Boolean = false
    var bestSample: Sample? = null
    var bestValue: BigFraction? = null
    var lowerBound: BigFraction? = null
    var coreGuidedLower: BigInt? = null
    var outcome: String? = null
    var completeAdmitted: Boolean = true
    var child: FiniteExecutionRequest? = null
    var resumable: ResumableBlock<ResumableSearch>? = null
    var resumableSolve: ResumableBlock<ResumableSolve>? = null
}

private fun FiniteExecutionRequest.evaluateExact(sample: Sample): BigFraction? =
    objective?.evaluateExact(sample)
        ?: preparedPlan.weightedClauses?.let { WeightedClauseObjective(it).evaluateExact(sample) }

private fun FiniteExecutionRequest.separable(): Boolean {
    // Leaf recovery and scoped controls use the parent's original coordinates.
    val source = toleranceCheck as? FiniteSourceAcceptance
    if (source?.leafInteriorModel != null || source?.leafToleranceModel != null) return false
    if (!optimize && (allSolutions || (solutionCap ?: 1L) > 1L)) return false
    val weighted = preparedPlan.weightedClauses
    val invalidObjective = if (weighted != null) {
        !optimize || objective != null || scorer != null
    } else {
        optimize && objective == null
    }
    if (sourceControls != null || invalidObjective ||
        numericalRepairCheck != null || observers.onSession != null || observers.onRootPoint != null ||
        observers.onJointRepair != null || problem.rootDeductions !is PropagationResult.Implied
    ) return false
    val options = executionOptions.bound
    return options[ExecutionOption.dryRunSolver] != true && options[ExecutionOption.maxDecisions] == null &&
        options[ExecutionOption.maxInstructions] == null && options[ExecutionOption.maxFlips] == null &&
        options[ExecutionOption.portfolioWork] == null && options[ExecutionOption.alnsIterations] == null
}

private fun FiniteExecutionRequest.child(
    state: ActiveBlockState,
    root: PropagationResult.Implied,
    companions: TheoryParams?,
    optimize: Boolean,
): FiniteExecutionRequest? {
    val childBudget = nodeBudget?.trackedChild()
    val baked = state.block.bakeFrom(problem, root, cancellation)
    if (cancellation()) return null
    val cost = if (optimize) objective?.let(state.block::objective) else null
    val basePlan = baked.prepareExecutionPlan(cost, preferFinite = true, cancellation = cancellation)
    if (basePlan.decline == PreparedPlanDecline.RESOURCE || cancellation()) return null
    val plan = if (optimize && state.weighted != null) {
        basePlan.withWeightedClauses(
            WeightedClauseSource(
                baked,
                baked.numBoolVars,
                state.weighted.softLiterals,
                state.weighted.softWeights,
                fixedCost = 0L,
                coalesced = preparedPlan.weightedClauses?.coalesced == true,
            ),
        )
    } else {
        basePlan
    }
    return FiniteExecutionRequest(
        baked, plan, engine, optimize, cost, state.searchHints, cores,
        executionOptions, randomSeed, defaultArms, lpConfig, cancellation,
        childBudget, solveBudgetMillis, false, null, deadlineExceeded,
        onEvent, onPortfolioEvent, onPortfolioFault, lpSolveContext,
        toleranceCheck = capturedRealAcceptance(baked, cancellation),
        sourceInvocation = sourceInvocation.takeIf { state.blockHints != null },
        sourceBlockHints = state.blockHints,
        numericalCompanionParams = companions?.copy(nodeBudget = childBudget),
        observers = observers,
        sourceArms = state.sourceArms,
    )
}

internal class BlockVariableMap(
    val boolOwner: IntArray,
    val boolLocal: IntArray,
    val intOwner: IntArray,
    val intLocal: IntArray,
)

internal fun buildBlockVariableMap(
    parentBoolCount: Int,
    parentIntCount: Int,
    blockCount: Int,
    blockBools: (Int) -> IntArray,
    blockInts: (Int) -> IntArray,
    stop: ExecutionControl,
): BlockVariableMap? {
    val boolOwner = IntArray(parentBoolCount) { -1 }
    val boolLocal = IntArray(parentBoolCount) { -1 }
    val intOwner = IntArray(parentIntCount) { -1 }
    val intLocal = IntArray(parentIntCount) { -1 }
    for (owner in 0 until blockCount) {
        val bs = blockBools(owner)
        val xs = blockInts(owner)
        if (stop.stoppedAfter(bs.size.toLong() + xs.size)) return null
        for (local in bs.indices) {
            val parentId = bs[local]
            boolOwner[parentId] = owner
            boolLocal[parentId] = local
        }
        for (local in xs.indices) {
            val parentId = xs[local]
            intOwner[parentId] = owner
            intLocal[parentId] = local
        }
    }
    return BlockVariableMap(boolOwner, boolLocal, intOwner, intLocal)
}

internal fun SearchHints.partitionForBlocks(
    parentBoolCount: Int,
    parentIntCount: Int,
    blockCount: Int,
    blockBools: (Int) -> IntArray,
    blockInts: (Int) -> IntArray,
    stop: ExecutionControl = ExecutionControl.Never,
): Array<SearchHints>? = when {
    blockCount == 0 -> emptyArray()
    tiers.isEmpty() -> Array(blockCount) { this }
    else -> buildBlockVariableMap(parentBoolCount, parentIntCount, blockCount, blockBools, blockInts, stop)
        ?.let { map -> partitionTiersForBlocks(blockCount, map, stop) }
}

private fun SearchHints.partitionTiersForBlocks(
    blockCount: Int,
    map: BlockVariableMap,
    stop: ExecutionControl,
): Array<SearchHints>? {
    val perBlockTiers = Array(blockCount) { ArrayList<SearchGroup>() }
    val tierBools = arrayOfNulls<IntArrayList>(blockCount)
    val tierInts = arrayOfNulls<IntArrayList>(blockCount)
    val touched = IntArrayList()
    val seen = BooleanArray(blockCount)
    fun record(parentVars: IntArray, owners: IntArray, locals: IntArray, buckets: Array<IntArrayList?>) {
        for (parentId in parentVars) {
            if (parentId !in owners.indices) continue
            val owner = owners[parentId]
            if (owner < 0) continue
            if (!seen[owner]) {
                seen[owner] = true
                touched.add(owner)
            }
            val list = buckets[owner] ?: IntArrayList().also { buckets[owner] = it }
            list.add(locals[parentId])
        }
    }
    for (tier in tiers) {
        if (stop.stoppedAfter(tier.boolVars.size.toLong() + tier.intVars.size)) return null
        record(tier.boolVars, map.boolOwner, map.boolLocal, tierBools)
        record(tier.intVars, map.intOwner, map.intLocal, tierInts)
        for (k in 0 until touched.size) {
            val owner = touched[k]
            seen[owner] = false
            val bs = tierBools[owner]?.takeIf { it.size > 0 }?.let { it.toIntArray().also { _ -> it.clear() } }
                ?: emptyIntArray()
            val xs = tierInts[owner]?.takeIf { it.size > 0 }?.let { it.toIntArray().also { _ -> it.clear() } }
                ?: emptyIntArray()
            perBlockTiers[owner].add(tier.copy(boolVars = bs, intVars = xs))
        }
        touched.clear()
    }
    return Array(blockCount) { owner -> copy(tiers = perBlockTiers[owner]) }
}

private class BlockPoint(problem: BakedProblem) {
    private val bools = BooleanArray(problem.numBoolVars)
    private val ints = LongArray(problem.numIntVars)
    private val reals = DoubleArray(problem.numRealVars)
    private var exact: MutableList<BigFraction>? = MutableList(problem.numRealVars) { BigFraction.ZERO }

    fun setBool(id: Int, value: Boolean) {
        bools[id] = value
    }

    fun setInt(id: Int, value: Long) {
        ints[id] = value
    }

    fun add(block: IndependentSourceProjection, point: Sample) {
        block.bools.forEachIndexed { local, id -> bools[id] = point.boolValue(local) }
        block.ints.forEachIndexed { local, id -> ints[id] = point.intValue(local) }
        block.reals.forEachIndexed { local, id ->
            reals[id] = point.approximateRealValue(local)
            if (point.exactReals == null) exact = null else exact?.set(id, point.exactReals[local])
        }
    }

    fun sample(): Sample = Sample(bools.copyOf(), ints.copyOf(), reals.copyOf(),
        exact?.takeIf { it.isNotEmpty() }?.toList())
}
