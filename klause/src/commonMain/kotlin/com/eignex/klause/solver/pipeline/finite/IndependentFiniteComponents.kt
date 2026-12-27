package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.engine.SearchInitializationCancelled
import com.eignex.klause.engine.SlicePausableSearch
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SearchGroup
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.portfolio.ResumableBlockSearch
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.floorDouble
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.independentShare
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.GroupCoordinates
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.plan.extractGroupLayout
import com.eignex.klause.solver.plan.objective
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.solver.plan.projectGroup
import com.eignex.klause.solver.plan.projectGroups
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
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import kotlin.time.TimeSource

internal fun FinitePipeline.executeIndependent(
    layout: IndependentLayout?,
    request: FiniteExecutionRequest,
    callbacks: FiniteExecutionCallbacks,
): FiniteExecutionResult {
    if (layout == null || layout.groups.size < 2 || !request.separable()) return execute(request, callbacks)
    val started = TimeSource.Monotonic.markNow()
    val stop = request.cancellation
    val root = request.problem.rootDeductions as? PropagationResult.Implied ?: return execute(request, callbacks)
    val groupLayout = layout.selection.extractGroupLayout(layout.groups, stop)
        ?: return execute(request, callbacks)

    val problem = request.problem
    val objective = request.objective
    val joined = BlockPoint(problem)
    val outcomes = ArrayList<String>()
    var stats = SolveStats.EMPTY
    var complete = true
    var reason: TerminationReason? = null
    var direction: List<BigFraction>? = null
    var bound: BigFraction? = objective?.let { BigFraction.ofLong(it.constant) }
    var baseBound: BigFraction? = bound
    var activeOptStates: List<ActiveBlockState> = emptyList()
    var retainedSample: Sample? = null
    var retainedValue: BigFraction? = null
    var publishedCount = 0L
    var toleranceDeclined = false
    var allBlocksDecided = true
    val detailedOutcomes = groupLayout.groups.size <= MAX_INDIVIDUAL_OUTCOMES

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
        verdict: FiniteExecutionVerdict,
        sample: Sample? = null,
        gap: Double? = null,
    ): FiniteExecutionResult.Completed {
        val elapsed = started.elapsedNow().inWholeMilliseconds
        val run = stats.run.copy(backend = stats.run.backend.ifEmpty { "components" }, wallMs = elapsed)
        val coreGuided = if (stats.coreGuided.lowerBound != null) {
            stats.coreGuided.copy(
                lowerBound = composeCoreGuidedLowerBound(baseBound, problem, root, objective, activeOptStates),
            )
        } else {
            stats.coreGuided
        }
        val report = stats.copy(
            run = run,
            presolve = PresolveStats(components = layout.stats.copy(outcomes = outcomes.toList())),
            coreGuided = coreGuided,
        )
        return FiniteExecutionResult.Completed(
            verdict, report, publishedCount, sample, elapsed,
            direction.takeIf { verdict == FiniteExecutionVerdict.UNBOUNDED },
            terminationReason = reason.takeIf {
                verdict == FiniteExecutionVerdict.UNKNOWN || verdict == FiniteExecutionVerdict.BEST_FOUND
            },
            gapBound = gap,
        ).also {
            it.completeSearchAdmitted = complete
            if (allBlocksDecided && verdict != FiniteExecutionVerdict.UNSAT) it.componentBound = bound
        }
    }

    // Partition groups into root-fixed, optimistic-clause-satisfied, and active search groups before projecting.
    val fixedGroups = ArrayList<GroupCoordinates>()
    val optimisticGroups = ArrayList<GroupCoordinates>()
    val activeGroups = ArrayList<GroupCoordinates>()
    for (group in groupLayout.groups) {
        if (stop()) {
            allBlocksDecided = false
            reason = interruptedReason()
            return finish(FiniteExecutionVerdict.UNKNOWN)
        }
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

    if (fixedGroups.isNotEmpty()) {
        when (val checked = verifyDiscreteBatch(layout.selection, problem, root, fixedGroups, stop, ::optBool,
            ::optInt)) {
            BatchCheck.Rejected -> {
                allBlocksDecided = false
                outcomes.add(FiniteExecutionVerdict.UNSAT.name)
                return finish(FiniteExecutionVerdict.UNSAT)
            }
            is BatchCheck.Accepted -> {
                joined.add(checked.projection, checked.sample)
                if (objective != null && bound != null) {
                    bound = bound + checked.projection.objective(objective).evaluateExact(checked.sample)
                }
                recordBatchOutcome(if (request.optimize) FiniteExecutionVerdict.OPTIMAL.name else
                    FiniteExecutionVerdict.SAT.name, fixedGroups.size)
            }
            BatchCheck.Indeterminate -> {
                if (stop()) {
                    allBlocksDecided = false
                    reason = interruptedReason()
                    return finish(FiniteExecutionVerdict.UNKNOWN)
                }
                activeGroups.addAll(fixedGroups)
            }
        }
    }

    if (optimisticGroups.isNotEmpty()) {
        when (val checked = verifyDiscreteBatch(layout.selection, problem, root, optimisticGroups, stop, ::optBool,
            ::optInt)) {
            is BatchCheck.Accepted -> {
                joined.add(checked.projection, checked.sample)
                if (objective != null && bound != null) {
                    bound = bound + checked.projection.objective(objective).evaluateExact(checked.sample)
                }
                recordBatchOutcome(if (request.optimize) FiniteExecutionVerdict.OPTIMAL.name else
                    FiniteExecutionVerdict.SAT.name, optimisticGroups.size)
            }
            BatchCheck.Rejected, BatchCheck.Indeterminate -> {
                if (stop()) {
                    allBlocksDecided = false
                    reason = interruptedReason()
                    return finish(FiniteExecutionVerdict.UNKNOWN)
                }
                activeGroups.addAll(optimisticGroups)
            }
        }
    }

    // Resolve unused discrete coordinates directly at their individually optimal root bounds.
    for (id in groupLayout.unusedBools) {
        val value = optBool(id)
        joined.setBool(id, value)
        if (value && objective != null && bound != null) {
            val weight = objective.boolWeightValues.getOrElse(id) { 0L }
            if (weight != 0L) bound = bound + BigFraction.ofLong(weight)
        }
    }
    for (id in groupLayout.unusedInts) {
        val value = optInt(id)
        joined.setInt(id, value)
        if (objective != null && bound != null) {
            val coeff = objective.intCoefficientValues.getOrElse(id) { 0L }
            if (coeff != 0L) bound = bound + BigFraction.ofLong(coeff) * BigFraction.ofLong(value)
        }
    }
    baseBound = bound
    if (groupLayout.unusedReals.isNotEmpty()) {
        if (activeGroups.isEmpty()) return execute(request, callbacks)
        val first = activeGroups[0]
        activeGroups[0] = GroupCoordinates(first.factors, first.bools, first.ints,
            first.reals + groupLayout.unusedReals)
    }

    fun groupHasObjective(group: GroupCoordinates): Boolean {
        if (!request.optimize || objective == null) return false
        return group.bools.any { objective.boolWeightValues.getOrElse(it) { 0L } != 0L } ||
            group.ints.any { objective.intCoefficientValues.getOrElse(it) { 0L } != 0L } ||
            group.reals.any { objective.realCoefficientValues.getOrElse(it) { 0.0 } != 0.0 }
    }

    fun groupUnfixedVars(group: GroupCoordinates): Int {
        var count = group.reals.size
        for (id in group.bools) if (root.boolValueOrNull(id) == null) count++
        for (id in group.ints) if (problem.rootIntDomain(id).let { it.min != it.max }) count++
        return count
    }

    // Merge zero-objective blocks during optimization and tiny discrete blocks when many exist
    // so hundreds of trivial components do not pay per-block preparation and portfolio startup.
    val compactedGroups = compactFiniteGroups(activeGroups, request.optimize, ::groupHasObjective)

    // Solve feasibility-only blocks first (as satisfaction) and smallest blocks before larger ones.
    compactedGroups.sortWith(
        compareBy<GroupCoordinates>({ if (groupHasObjective(it)) 1 else 0 }, ::groupUnfixedVars, { it.factors.size }),
    )

    val activeBlocks = layout.selection.projectGroups(compactedGroups, stop)
        ?: return execute(request, callbacks)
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
    if (stop()) {
        allBlocksDecided = false
        reason = interruptedReason()
        return finish(FiniteExecutionVerdict.UNKNOWN)
    }
    val states = Array(activeBlocks.size) { index ->
        ActiveBlockState(
            activeBlocks[index],
            groupHasObjective(compactedGroups[index]),
            blockHints?.get(index),
            blockSearchHints?.get(index),
        )
    }
    var coveredCount = 0

    fun tryCommitJoined(workerLabel: String, allowAfterStop: Boolean): Boolean {
        if (coveredCount != states.size) return false
        val stoppedNow = stop()
        if (stoppedNow && (!allowAfterStop || request.toleranceCheck != null)) return false
        val candidate = joined.sample()
        val candidateValue = objective?.evaluateExact(candidate)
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
            callbacks.onImprovement(FiniteImprovement(candidate, workerLabel, elapsed,
                requireNotNull(objective).evaluate(candidate)))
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
            return finish(FiniteExecutionVerdict.UNKNOWN)
        }
        return finish(if (request.optimize) FiniteExecutionVerdict.OPTIMAL else FiniteExecutionVerdict.SAT, sample)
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
                    val child = state.child ?: request.child(
                        state.block, root, companions, childOptimize = false, blockHints = state.blockHints,
                        childSearchHints = state.searchHints,
                    )?.also { state.child = it }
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
                        var witness: Sample? = null
                        val result = execute(child, FiniteExecutionCallbacks({ witness = it }, { witness = it.sample }))
                        if (result !is FiniteExecutionResult.Completed) return result
                        stats = stats.mergedWith(result.stats)
                        state.completeAdmitted = result.completeSearchAdmitted == true
                        state.finished = true
                        remaining--
                        state.child = null
                        if (result.verdict == FiniteExecutionVerdict.UNSAT) {
                            satRefuted = true
                            break
                        }
                        val point = result.bestSample ?: witness
                        if (point != null) {
                            state.outcome = FiniteExecutionVerdict.SAT.name
                            state.lowerBound = BigFraction.ZERO
                            recordPoint(state, point, BigFraction.ZERO, "components", allowAfterStop = true)
                        } else {
                            state.outcome = FiniteExecutionVerdict.UNKNOWN.name
                            allBlocksDecided = false
                            reason = reason ?: result.terminationReason ?: TerminationReason.BudgetExhausted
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
                            state.outcome = FiniteExecutionVerdict.UNSAT.name
                            satRefuted = true
                            break
                        }
                        is SolveResult.Sat -> {
                            state.outcome = FiniteExecutionVerdict.SAT.name
                            state.lowerBound = BigFraction.ZERO
                            recordPoint(state, solved.assignment, BigFraction.ZERO, "components", allowAfterStop = true)
                        }
                        is SolveResult.Unknown -> {
                            state.outcome = FiniteExecutionVerdict.UNKNOWN.name
                            allBlocksDecided = false
                            reason = reason ?: solved.reason
                        }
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
        if (satRefuted) {
            outcomes.add(FiniteExecutionVerdict.UNSAT.name)
            return finish(FiniteExecutionVerdict.UNSAT)
        }
        for (state in satStates) {
            if (!state.finished) allBlocksDecided = false
            outcomes.add(state.outcome ?: FiniteExecutionVerdict.UNKNOWN.name)
            complete = complete && state.completeAdmitted
        }
    } else for (state in satStates) {
        if (stop() || request.nodeBudget?.exhausted() == true) {
            allBlocksDecided = false
            break
        }
        val child = request.child(
            state.block, root, companions, childOptimize = false, blockHints = state.blockHints,
            childSearchHints = state.searchHints,
        ) ?: run {
            allBlocksDecided = false
            break
        }
        var witness: Sample? = null
        val result = execute(child, FiniteExecutionCallbacks({ witness = it }, { witness = it.sample }))
        if (result !is FiniteExecutionResult.Completed) return result
        stats = stats.mergedWith(result.stats)
        state.completeAdmitted = result.completeSearchAdmitted == true
        complete = complete && state.completeAdmitted
        state.finished = true
        if (result.verdict == FiniteExecutionVerdict.UNSAT) {
            outcomes.add(FiniteExecutionVerdict.UNSAT.name)
            return finish(FiniteExecutionVerdict.UNSAT)
        }
        val point = result.bestSample ?: witness
        if (point != null) {
            state.outcome = if (request.optimize) FiniteExecutionVerdict.OPTIMAL.name else
                FiniteExecutionVerdict.SAT.name
            state.lowerBound = BigFraction.ZERO
            outcomes.add(state.outcome!!)
            recordPoint(state, point, BigFraction.ZERO, "components", allowAfterStop = true)
        } else {
            state.outcome = FiniteExecutionVerdict.UNKNOWN.name
            outcomes.add(state.outcome!!)
            allBlocksDecided = false
            reason = reason ?: result.terminationReason ?: TerminationReason.BudgetExhausted
        }
    }

    fun applyCompleted(
        state: ActiveBlockState,
        child: FiniteExecutionRequest,
        result: FiniteExecutionResult.Completed,
    ) {
        mergeBlockStats(state, result.stats)
        state.completeAdmitted = state.completeAdmitted && result.completeSearchAdmitted == true
        val point = result.bestSample
        if (point != null) {
            val exact = child.objective?.evaluateExact(point)
            recordPoint(state, point, exact, "components", allowAfterStop = true)
            result.unboundedDirection?.let { liftRay(state.block, it) }
        }
        val lower = when {
            result.gapBound != null -> BigFraction.ofDouble(result.gapBound)
            result.verdict == FiniteExecutionVerdict.OPTIMAL && point != null -> child.objective?.evaluateExact(point)
            else -> result.nativeObjectiveBound?.value
        }
        if (lower != null && (state.lowerBound == null || lower > requireNotNull(state.lowerBound))) {
            state.lowerBound = lower
        }
        if (result.verdict == FiniteExecutionVerdict.OPTIMAL || result.verdict == FiniteExecutionVerdict.UNBOUNDED) {
            state.finished = true
            state.outcome = result.verdict.name
        } else if (result.verdict == FiniteExecutionVerdict.UNKNOWN ||
            result.verdict == FiniteExecutionVerdict.BEST_FOUND
        ) {
            reason = reason ?: result.terminationReason ?: TerminationReason.BudgetExhausted
            state.outcome = if (state.hasPoint) FiniteExecutionVerdict.BEST_FOUND.name else
                FiniteExecutionVerdict.UNKNOWN.name
        }
    }

    fun applyMinimizeTerminal(
        state: ActiveBlockState,
        child: FiniteExecutionRequest,
        resumable: ResumableBlockSearch,
        terminal: MinimizeResult,
    ): Boolean {
        state.finished = true
        when (terminal) {
            is MinimizeResult.Infeasible -> {
                state.outcome = FiniteExecutionVerdict.UNSAT.name
                return true
            }
            is MinimizeResult.Optimal -> {
                val exact = child.objective?.evaluateExact(terminal.sample)
                recordPoint(state, terminal.sample, exact, resumable.workerLabel, allowAfterStop = true)
                state.lowerBound = terminal.gapBound?.let(BigFraction::ofDouble) ?: exact
                state.outcome = FiniteExecutionVerdict.OPTIMAL.name
            }
            is MinimizeResult.Unbounded -> {
                val exact = child.objective?.evaluateExact(terminal.sample)
                recordPoint(state, terminal.sample, exact, resumable.workerLabel, allowAfterStop = true)
                liftRay(state.block, terminal.direction)
                state.outcome = FiniteExecutionVerdict.UNBOUNDED.name
            }
            is MinimizeResult.BestFound -> {
                val exact = child.objective?.evaluateExact(terminal.sample)
                recordPoint(state, terminal.sample, exact, resumable.workerLabel, allowAfterStop = true)
                state.lowerBound = resumable.nativeObjectiveBound?.value ?: state.lowerBound
                state.outcome = FiniteExecutionVerdict.BEST_FOUND.name
                reason = reason ?: terminal.reason
            }
            is MinimizeResult.Unknown -> {
                state.lowerBound = resumable.nativeObjectiveBound?.value ?: state.lowerBound
                state.outcome = if (state.hasPoint) FiniteExecutionVerdict.BEST_FOUND.name else
                    FiniteExecutionVerdict.UNKNOWN.name
                reason = reason ?: terminal.reason
            }
        }
        return false
    }

    if (optStates.size == 1) {
        val state = optStates[0]
        if (!stop() && request.nodeBudget?.exhausted() != true) {
            val child = request.child(
                state.block, root, companions, childOptimize = true, blockHints = state.blockHints,
                childSearchHints = state.searchHints,
            )
            if (child != null) {
                var lastSample: Sample? = null
                val result = execute(
                    child,
                    FiniteExecutionCallbacks(
                        onSample = { sample ->
                            lastSample = sample
                            recordPoint(state, sample, child.objective?.evaluateExact(sample), "components",
                                allowAfterStop = false)
                        },
                        onImprovement = { improvement ->
                            lastSample = improvement.sample
                            recordPoint(state, improvement.sample,
                                child.objective?.evaluateExact(improvement.sample), improvement.workerLabel,
                                allowAfterStop = false)
                        },
                    ),
                )
                if (result !is FiniteExecutionResult.Completed) return result
                if (result.verdict == FiniteExecutionVerdict.UNSAT) {
                    mergeBlockStats(state, result.stats)
                    outcomes.add(FiniteExecutionVerdict.UNSAT.name)
                    return finish(FiniteExecutionVerdict.UNSAT)
                }
                val finalResult = if (result.bestSample == null && lastSample != null) {
                    FiniteExecutionResult.Completed(result.verdict, result.stats, result.solutions, lastSample,
                        result.elapsedMs, result.unboundedDirection, result.nativeSourceResult,
                        result.nativeSourceMinimum, result.terminationReason, result.gapBound).also {
                        it.completeSearchAdmitted = result.completeSearchAdmitted
                        it.nativeObjectiveBound = result.nativeObjectiveBound
                    }
                } else result
                applyCompleted(state, child, finalResult)
                state.finished = true
                outcomes.add(state.outcome ?: FiniteExecutionVerdict.UNKNOWN.name)
                complete = complete && state.completeAdmitted
                bound = if (bound != null && state.lowerBound != null) bound + state.lowerBound!! else null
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

        fun ensureResumable(state: ActiveBlockState): ResumableBlockSearch? {
            state.resumable?.let { return it }
            val fullChild = state.child ?: request.child(
                state.block, root, companions, childOptimize = true, blockHints = state.blockHints,
                childSearchHints = state.searchHints,
            )?.also { state.child = it }
            if (fullChild == null) {
                state.finished = true
                allBlocksDecided = false
                return null
            }
            return try {
                openResumableOptimize(fullChild)?.also {
                    state.resumable = it
                    state.completeAdmitted = it.completeSearchAdmitted
                }
            } catch (stopped: SearchInitializationCancelled) {
                mergeBlockStats(state, stopped.stats)
                reason = reason ?: interruptedReason()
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
                recordPoint(state, inc.sample, fullChild.objective?.evaluateExact(inc.sample),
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
                } else if (handle is SlicePausableSearch) {
                    val pause = Cancellation {
                        yieldAfterPoint || (decisionCap >= 0L && !resumable.boundsDecisionsDirectly &&
                            request.nodeBudget != null && request.nodeBudget.spent - startSpent >= decisionCap)
                    }
                    handle.runSliceWithPause(stop, sliceMillis, sliceNodes, pause, onIncumbent)
                } else {
                    handle.runSlice(stop, sliceMillis, sliceNodes, onIncumbent)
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

        try {
            // Phase 1: give blocks without a point the first slices and pause upon landing a point.
            var phaseNodes = COMPONENT_INITIAL_SLICE_NODES
            var phaseMillis = COMPONENT_INITIAL_SLICE_MS
            while (!refuted && !stop() && request.nodeBudget?.exhausted() != true) {
                val unpointed = optStates.filter { !it.finished && !it.hasPoint }
                if (unpointed.isEmpty()) break
                val lone = unpointed.size == 1
                val onlyActive = lone && optStates.count { !it.finished } == 1
                var remaining = unpointed.size
                var progressed = false
                for (state in unpointed) {
                    if (stop() || request.nodeBudget?.exhausted() == true) break
                    val activeRemaining = remaining.coerceAtLeast(1)
                    val decisionCap = if (lone) -1L else request.sliceNodes(phaseNodes, activeRemaining)
                    val sliceMillis =
                        if (lone) Long.MAX_VALUE else request.sliceMillis(phaseMillis, stop, activeRemaining + 1)
                    progressed = true
                    if (runBlockTurn(state, decisionCap, sliceMillis, yieldOnPoint = !onlyActive)) {
                        refuted = true
                        break
                    }
                    if (state.finished || state.hasPoint) remaining--
                }
                if (!progressed) break
                phaseNodes = growSlice(phaseNodes, COMPONENT_MAX_SLICE_NODES)
                phaseMillis = growSlice(phaseMillis, COMPONENT_MAX_SLICE_MS)
            }

            // Phase 2: resume unfinished blocks with their own cutoffs to improve incumbents and prove optimality.
            if (!refuted && coveredCount == states.size) {
                phaseNodes = COMPONENT_INITIAL_SLICE_NODES
                phaseMillis = COMPONENT_INITIAL_SLICE_MS
                while (!refuted && direction == null && !stop() && request.nodeBudget?.exhausted() != true) {
                    if (parentGapClosed()) break
                    val pending = optStates.filter { !it.finished }
                    if (pending.isEmpty()) break
                    val lone = pending.size == 1
                    var remaining = pending.size
                    var progressed = false
                    for (state in pending) {
                        if (stop() || request.nodeBudget?.exhausted() == true) break
                        if (direction != null || parentGapClosed()) break
                        val activeRemaining = remaining.coerceAtLeast(1)
                        val decisionCap = if (lone) -1L else request.sliceNodes(phaseNodes, activeRemaining)
                        val sliceMillis =
                            if (lone) Long.MAX_VALUE else request.sliceMillis(phaseMillis, stop, activeRemaining)
                        progressed = true
                        if (runBlockTurn(state, decisionCap, sliceMillis, yieldOnPoint = false)) {
                            refuted = true
                            break
                        }
                        if (state.finished) remaining--
                    }
                    if (!progressed) break
                    phaseNodes = growSlice(phaseNodes, COMPONENT_MAX_SLICE_NODES)
                    phaseMillis = growSlice(phaseMillis, COMPONENT_MAX_SLICE_MS)
                }
            }
        } finally {
            for (state in optStates) {
                val handle = state.resumable ?: continue
                state.resumable = null
                handle.close()
                mergeBlockStats(state, handle.stats)
                if (state.lowerBound == null) state.lowerBound = handle.nativeObjectiveBound?.value
            }
        }
        if (refuted) {
            outcomes.add(FiniteExecutionVerdict.UNSAT.name)
            return finish(FiniteExecutionVerdict.UNSAT)
        }
        for (state in optStates) {
            if (!state.finished) allBlocksDecided = false
            val label = state.outcome ?: if (state.hasPoint) FiniteExecutionVerdict.BEST_FOUND.name else
                FiniteExecutionVerdict.UNKNOWN.name
            outcomes.add(label)
            complete = complete && state.completeAdmitted
            bound = if (bound != null && state.lowerBound != null) bound + state.lowerBound!! else null
        }
    }

    if (retainedSample == null && coveredCount == states.size) {
        tryCommitJoined("components", allowAfterStop = true)
    }

    val sample = retainedSample
    if (sample == null) {
        reason = if (toleranceDeclined) TerminationReason.RepresentationDeclined
        else reason ?: interruptedReason()
        return finish(FiniteExecutionVerdict.UNKNOWN)
    }
    if (!request.optimize) return finish(FiniteExecutionVerdict.SAT, sample)
    if (direction != null) return finish(FiniteExecutionVerdict.UNBOUNDED, sample)
    val value = retainedValue ?: requireNotNull(objective).evaluateExact(sample)
    if (allBlocksDecided && bound != null && (value == bound || request.optimalityGap?.closes(value, bound) == true)) {
        val gapBound = if (bound < value) bound.floorDouble() else null
        return finish(FiniteExecutionVerdict.OPTIMAL, sample, gapBound)
    }
    reason = reason ?: interruptedReason()
    return finish(FiniteExecutionVerdict.BEST_FOUND, sample)
}

private fun composeCoreGuidedLowerBound(
    baseBound: BigFraction?,
    problem: BakedProblem,
    root: PropagationResult.Implied,
    objective: LinearObjective?,
    optStates: List<ActiveBlockState>,
): BigInt? {
    if (objective == null || baseBound == null || baseBound.den != BIG_ONE) return null
    var total = baseBound.num
    for (state in optStates) {
        val blockLower = state.coreGuidedLower
            ?: state.lowerBound?.floorInteger()
            ?: trivialComponentLowerBound(state.block, problem, root, objective)
            ?: return null
        total += blockLower
    }
    return total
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

private fun compactFiniteGroups(
    activeGroups: List<GroupCoordinates>,
    optimize: Boolean,
    hasObjective: (GroupCoordinates) -> Boolean,
): ArrayList<GroupCoordinates> {
    if (!optimize) return compactTinyDiscreteGroups(activeGroups)
    val satBatch = ArrayList<GroupCoordinates>()
    val optGroups = ArrayList<GroupCoordinates>()
    for (group in activeGroups) {
        if (hasObjective(group)) optGroups.add(group) else satBatch.add(group)
    }
    val compacted = ArrayList<GroupCoordinates>()
    if (satBatch.size > 1) compacted.add(mergeGroups(satBatch)) else compacted.addAll(satBatch)
    compacted.addAll(compactTinyDiscreteGroups(optGroups))
    return compacted
}

private fun compactTinyDiscreteGroups(groups: List<GroupCoordinates>): ArrayList<GroupCoordinates> {
    if (groups.size <= COMPONENT_COMPACTION_MIN_GROUPS) return ArrayList(groups)
    val compacted = ArrayList<GroupCoordinates>()
    val smallBatch = ArrayList<GroupCoordinates>()
    for (group in groups) {
        if (group.factors.size <= COMPONENT_TINY_MAX_FACTORS && group.reals.isEmpty()) {
            smallBatch.add(group)
        } else {
            compacted.add(group)
        }
    }
    if (smallBatch.size > 1) compacted.add(mergeGroups(smallBatch)) else compacted.addAll(smallBatch)
    return compacted
}

private fun mergeGroups(groups: List<GroupCoordinates>): GroupCoordinates {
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
    var resumable: ResumableBlockSearch? = null
    var resumableSolve: ResumableBlockSolve? = null
}

private fun FiniteExecutionRequest.separable(): Boolean {
    // Leaf recovery and scoped controls use the parent's original coordinates.
    val source = toleranceCheck as? FiniteSourceAcceptance
    if (source?.leafInteriorModel != null || source?.leafToleranceModel != null) return false
    if (!optimize && (allSolutions || (solutionCap ?: 1L) > 1L)) return false
    if (sourceControls != null ||
        preparedPlan.weightedClauses != null || (optimize && objective == null) ||
        numericalRepairCheck != null || onPortfolioSession != null || onPortfolioRootPoint != null ||
        onPortfolioJointRepair != null || problem.rootDeductions !is PropagationResult.Implied
    ) return false
    val options = executionOptions.bound
    return options[ExecutionOption.dryRunSolver] != true && options[ExecutionOption.maxDecisions] == null &&
        options[ExecutionOption.maxInstructions] == null && options[ExecutionOption.maxFlips] == null &&
        options[ExecutionOption.portfolioWork] == null && options[ExecutionOption.alnsIterations] == null
}

private fun FiniteExecutionRequest.child(
    block: IndependentSourceProjection,
    root: PropagationResult.Implied,
    companions: TheoryParams?,
    childOptimize: Boolean = optimize,
    childCancellation: ExecutionControl = cancellation,
    childBudget: NodeBudget? = nodeBudget?.trackedChild(),
    blockHints: ProjectedDefinitionHints? = null,
    childSearchHints: SearchHints? = null,
): FiniteExecutionRequest? {
    val baked = block.bakeFrom(problem, root, childCancellation)
    if (childCancellation()) return null
    val cost = if (childOptimize) objective?.let(block::objective) else null
    val plan = baked.prepareExecutionPlan(cost, preferFinite = true, cancellation = childCancellation)
    if (plan.decline == PreparedPlanDecline.RESOURCE || childCancellation()) return null
    return FiniteExecutionRequest(
        baked, plan, engine, childOptimize, cost, childSearchHints, cores,
        executionOptions, randomSeed, defaultArms, lpConfig, childCancellation,
        childBudget, solveBudgetMillis, false, null, deadlineExceeded,
        onEvent, onPortfolioEvent, onPortfolioFault, lpSolveContext,
        toleranceCheck = capturedRealAcceptance(baked, cancellation),
        sourceInvocation = sourceInvocation.takeIf { blockHints != null },
        sourceBlockHints = blockHints,
        numericalCompanionParams = companions?.copy(nodeBudget = childBudget),
        onPortfolioLpQuery = onPortfolioLpQuery, onPortfolioGuidance = onPortfolioGuidance,
    )
}

private class BlockVariableMap(
    val boolOwner: IntArray,
    val boolLocal: IntArray,
    val intOwner: IntArray,
    val intLocal: IntArray,
)

private fun buildBlockVariableMap(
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
