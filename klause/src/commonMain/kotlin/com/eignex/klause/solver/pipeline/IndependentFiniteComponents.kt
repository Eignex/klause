package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SearchInitializationCancelled
import com.eignex.klause.solver.SlicePausableSearch
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.floorDouble
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.PresolveStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.solver.withRealDifferenceSystem
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

private const val MAX_INDIVIDUAL_OUTCOMES = 64
private const val PORTFOLIO_PHASE1_GRACE_NODES = 128L
private const val PORTFOLIO_PHASE1_GRACE_MS = 200L
private const val RESUMABLE_ROUND_ROBIN_NODES = 512L
private const val RESUMABLE_ROUND_ROBIN_MS = 1_000L
private const val MIN_DEADLINE_SLICE_MS = 50L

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
        val report = stats.copy(
            run = run,
            presolve = PresolveStats(components = layout.stats.copy(outcomes = outcomes.toList())),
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

    // Merge zero-objective blocks during optimization (and tiny blocks when many exist in satisfaction)
    // so hundreds of trivial feasibility blocks do not pay per-block preparation and portfolio startup.
    val compactedGroups = ArrayList<GroupCoordinates>()
    if (request.optimize) {
        val satBatch = ArrayList<GroupCoordinates>()
        for (group in activeGroups) {
            if (groupHasObjective(group)) compactedGroups.add(group) else satBatch.add(group)
        }
        if (satBatch.size > 1) compactedGroups.add(mergeGroups(satBatch))
        else compactedGroups.addAll(satBatch)
    } else if (activeGroups.size > 8) {
        val smallBatch = ArrayList<GroupCoordinates>()
        for (group in activeGroups) {
            if (group.factors.size <= 4 && group.reals.isEmpty()) smallBatch.add(group)
            else compactedGroups.add(group)
        }
        if (smallBatch.size > 1) compactedGroups.add(mergeGroups(smallBatch))
        else compactedGroups.addAll(smallBatch)
    } else {
        compactedGroups.addAll(activeGroups)
    }

    // Solve feasibility-only blocks first (as satisfaction) and smallest blocks before larger ones.
    compactedGroups.sortWith(
        compareBy<GroupCoordinates>({ if (groupHasObjective(it)) 1 else 0 }, ::groupUnfixedVars, { it.factors.size }),
    )

    val activeBlocks = layout.selection.projectGroups(compactedGroups, stop)
        ?: return execute(request, callbacks)
    val states = Array(activeBlocks.size) { index ->
        ActiveBlockState(activeBlocks[index], groupHasObjective(compactedGroups[index]))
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

    // Feasibility-only blocks run as satisfaction: any single point proves a zero objective contribution.
    for (state in satStates) {
        if (stop() || request.nodeBudget?.exhausted() == true) {
            allBlocksDecided = false
            break
        }
        val child = request.child(state.block, root, companions, childOptimize = false) ?: run {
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
        stats = stats.mergedWith(result.stats)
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
            val child = request.child(state.block, root, companions, childOptimize = true)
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
                    stats = stats.mergedWith(result.stats)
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
        try {
            // Phase 1: give every objective block a bounded turn to find a point before any block monopolizes proofs.
            for (state in optStates) {
                if (stop() || request.nodeBudget?.exhausted() == true) break
                val withoutPoint = optStates.count { !it.hasPoint && !it.finished }
                val hasOtherUnfinished = optStates.any { it !== state && !it.finished }
                val sliceNodes = request.nodeBudget?.let { maxOf(1L, it.decisionsLeft() / withoutPoint) } ?: -1L
                val sliceMillis = deadlineSliceMillis(stop, withoutPoint + 1)
                val fullChild = request.child(state.block, root, companions, childOptimize = true)
                if (fullChild == null) {
                    state.finished = true
                    break
                }
                state.child = fullChild
                val resumable = try {
                    openResumableOptimize(fullChild)
                } catch (stopped: SearchInitializationCancelled) {
                    stats = stats.mergedWith(stopped.stats)
                    reason = reason ?: interruptedReason()
                    break
                }
                if (resumable != null) {
                    state.resumable = resumable
                    state.completeAdmitted = resumable.completeSearchAdmitted
                    val runToEnd = !hasOtherUnfinished
                    var yieldAfterPoint = false
                    val onIncumbent: (MinimizeResult.WithSample) -> Unit = { inc ->
                        recordPoint(state, inc.sample, fullChild.objective?.evaluateExact(inc.sample),
                            resumable.workerLabel, allowAfterStop = false)
                        if (withoutPoint > 1) yieldAfterPoint = true
                    }
                    val terminal = try {
                        val handle = resumable.handle
                        if (runToEnd) {
                            handle.runSlice(stop, Long.MAX_VALUE, -1L, onIncumbent)
                        } else if (handle is SlicePausableSearch) {
                            handle.runSliceWithPause(stop, sliceMillis, sliceNodes,
                                Cancellation { yieldAfterPoint }, onIncumbent)
                        } else {
                            handle.runSlice(stop, sliceMillis, sliceNodes, onIncumbent)
                        }
                    } catch (_: SearchInitializationCancelled) {
                        reason = reason ?: interruptedReason()
                        null
                    }
                    if (terminal != null && applyMinimizeTerminal(state, fullChild, resumable, terminal)) {
                        refuted = true
                        break
                    }
                } else {
                    val runToEnd = !hasOtherUnfinished
                    val sliceBudget = if (runToEnd) request.nodeBudget?.trackedChild()
                    else request.nodeBudget?.trackedChild(sliceNodes.coerceAtLeast(1L))
                    var graceNodesEnd = Long.MAX_VALUE
                    var graceDeadline: ComparableTimeMark? = null
                    val phase1Deadline = if (runToEnd) null else deadlineSliceMark(stop, withoutPoint + 1)
                    val sliceStop = if (runToEnd) stop else object : ExecutionControl(stop) {
                        override fun isCancelled(): Boolean {
                            if (stop()) return true
                            if (phase1Deadline?.hasPassedNow() == true) return true
                            if (graceDeadline?.hasPassedNow() == true) return true
                            if (sliceBudget != null && sliceBudget.spent >= graceNodesEnd) return true
                            return false
                        }

                        override fun deadline(): ComparableTimeMark? {
                            val a = stop.deadline()
                            val b = phase1Deadline
                            val c = graceDeadline
                            var earliest = a
                            if (b != null && (earliest == null || b < earliest)) earliest = b
                            if (c != null && (earliest == null || c < earliest)) earliest = c
                            return earliest
                        }
                    }
                    val sliceChild = if (runToEnd) fullChild else request.child(
                        state.block, root, companions, childOptimize = true,
                        childCancellation = sliceStop, childBudget = sliceBudget,
                    ) ?: continue
                    fun noteGrace() {
                        if (withoutPoint <= 1) return
                        if (sliceBudget != null && graceNodesEnd == Long.MAX_VALUE) {
                            graceNodesEnd = sliceBudget.spent + minOf(sliceNodes, PORTFOLIO_PHASE1_GRACE_NODES)
                        }
                        if (graceDeadline == null) {
                            stop.deadline()?.let { end ->
                                val rem = (-end.elapsedNow()).inWholeMilliseconds
                                if (rem > 0L) {
                                    val grace = minOf(rem, PORTFOLIO_PHASE1_GRACE_MS)
                                    graceDeadline = end - (rem - grace).milliseconds
                                }
                            }
                        }
                    }
                    val result = execute(
                        sliceChild,
                        FiniteExecutionCallbacks(
                            onSample = { sample ->
                                recordPoint(state, sample, sliceChild.objective?.evaluateExact(sample),
                                    "components", allowAfterStop = false)
                                noteGrace()
                            },
                            onImprovement = { improvement ->
                                recordPoint(state, improvement.sample,
                                    sliceChild.objective?.evaluateExact(improvement.sample), improvement.workerLabel,
                                    allowAfterStop = false)
                                noteGrace()
                            },
                        ),
                    )
                    if (result !is FiniteExecutionResult.Completed) return result
                    if (result.verdict == FiniteExecutionVerdict.UNSAT) {
                        stats = stats.mergedWith(result.stats)
                        refuted = true
                        break
                    }
                    applyCompleted(state, sliceChild, result)
                    if (runToEnd) state.finished = true
                }
            }

            // Phase 2: resume unfinished blocks to improve incumbents and prove optimality.
            while (!refuted && !stop() && request.nodeBudget?.exhausted() != true) {
                val pending = optStates.filter { !it.finished }
                if (pending.isEmpty()) break
                var progressed = false
                for ((pendingIndex, state) in pending.withIndex()) {
                    if (stop() || request.nodeBudget?.exhausted() == true) break
                    val remainingPending = pending.size - pendingIndex
                    val resumable = state.resumable
                    if (resumable != null) {
                        val child = state.child ?: continue
                        progressed = true
                        val sliceNodes = when {
                            pending.size == 1 -> -1L
                            request.nodeBudget != null -> minOf(
                                RESUMABLE_ROUND_ROBIN_NODES,
                                maxOf(1L, request.nodeBudget.decisionsLeft() / remainingPending),
                            )
                            else -> RESUMABLE_ROUND_ROBIN_NODES
                        }
                        val sliceMillis = when {
                            pending.size == 1 -> Long.MAX_VALUE
                            else -> minOf(RESUMABLE_ROUND_ROBIN_MS, deadlineSliceMillis(stop, remainingPending))
                        }
                        val terminal = try {
                            resumable.handle.runSlice(stop, sliceMillis, sliceNodes) { inc ->
                                recordPoint(state, inc.sample, child.objective?.evaluateExact(inc.sample),
                                    resumable.workerLabel, allowAfterStop = false)
                            }
                        } catch (_: SearchInitializationCancelled) {
                            reason = reason ?: interruptedReason()
                            null
                        }
                        if (terminal != null && applyMinimizeTerminal(state, child, resumable, terminal)) {
                            refuted = true
                            break
                        }
                    } else {
                        progressed = true
                        val sliceBudget = if (remainingPending == 1) request.nodeBudget?.trackedChild()
                        else request.nodeBudget?.let {
                            it.trackedChild(maxOf(1L, it.decisionsLeft() / remainingPending))
                        }
                        val sliceStop = if (remainingPending == 1) stop
                        else stop.shorten(1.0 / remainingPending.toDouble())
                        val phase2Child = request.child(
                            state.block, root, companions, childOptimize = true,
                            childCancellation = sliceStop, childBudget = sliceBudget,
                        )
                        if (phase2Child == null) {
                            state.finished = true
                            continue
                        }
                        val result = execute(
                            phase2Child,
                            FiniteExecutionCallbacks(
                                onSample = { sample ->
                                    recordPoint(state, sample, phase2Child.objective?.evaluateExact(sample),
                                        "components", allowAfterStop = false)
                                },
                                onImprovement = { improvement ->
                                    recordPoint(state, improvement.sample,
                                        phase2Child.objective?.evaluateExact(improvement.sample),
                                        improvement.workerLabel, allowAfterStop = false)
                                },
                            ),
                        )
                        if (result !is FiniteExecutionResult.Completed) return result
                        if (result.verdict == FiniteExecutionVerdict.UNSAT) {
                            stats = stats.mergedWith(result.stats)
                            refuted = true
                            break
                        }
                        applyCompleted(state, phase2Child, result)
                        state.finished = true
                    }
                }
                if (!progressed) break
            }
        } finally {
            for (state in optStates) {
                state.resumable?.let { handle ->
                    stats = stats.mergedWith(handle.stats)
                    if (state.lowerBound == null) state.lowerBound = handle.nativeObjectiveBound?.value
                    handle.close()
                }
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
    val factors = IntArrayList()
    val bools = IntArrayList()
    val ints = IntArrayList()
    for (group in groups) {
        for (f in group.factors) factors.add(f)
        for (b in group.bools) bools.add(b)
        for (x in group.ints) ints.add(x)
    }
    val merged = GroupCoordinates(factors.toIntArray(), bools.toIntArray(), ints.toIntArray(), IntArray(0))
    val projection = selection.projectGroup(merged, stop) ?: return BatchCheck.Indeterminate
    val model = projection.selection.problem
    val pinnedIds = IntArrayList()
    for (local in projection.bools.indices) {
        if (root.boolValueOrNull(projection.bools[local]) != null) pinnedIds.add(local)
    }
    val pins = PropagationResult.Implied(
        pinnedIds.toIntArray(),
        BooleanArray(pinnedIds.size) { requireNotNull(root.boolValueOrNull(projection.bools[pinnedIds[it]])) },
        IntArray(0),
        LongArray(0),
    )
    val baked = BakedProblem(
        model.numBoolVars, model.numIntVars, Array(projection.ints.size) { parent.rootIntDomain(projection.ints[it]) },
        model.factors, pins, model.impliedFactorMask, model.hasSymmetryBreaking,
        0, DoubleArray(0), DoubleArray(0),
        modelBounds = model.intBounds, cancellation = stop, settings = model.settings,
        projectionProviders = projection.selection.providers, projectionSelection = projection.selection::forEngineView,
        semantics = model.semantics,
    )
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

private fun deadlineSliceMillis(stop: ExecutionControl, parts: Int): Long {
    val end = stop.deadline() ?: return Long.MAX_VALUE
    val remaining = (-end.elapsedNow()).inWholeMilliseconds
    if (remaining <= 0L) return 1L
    return maxOf(MIN_DEADLINE_SLICE_MS, remaining / parts.coerceAtLeast(1))
}

private fun deadlineSliceMark(stop: ExecutionControl, parts: Int): ComparableTimeMark? {
    val end = stop.deadline() ?: return null
    val remaining = (-end.elapsedNow()).inWholeMilliseconds
    if (remaining <= 0L) return end
    val slice = maxOf(MIN_DEADLINE_SLICE_MS, remaining / parts.coerceAtLeast(1))
    return end - (remaining - slice).coerceAtLeast(0L).milliseconds
}

private class ActiveBlockState(
    val block: IndependentSourceProjection,
    val hasObjective: Boolean,
) {
    var hasPoint: Boolean = false
    var finished: Boolean = false
    var bestSample: Sample? = null
    var bestValue: BigFraction? = null
    var lowerBound: BigFraction? = null
    var outcome: String? = null
    var completeAdmitted: Boolean = true
    var child: FiniteExecutionRequest? = null
    var resumable: ResumableBlockSearch? = null
}

private fun FiniteExecutionRequest.separable(): Boolean {
    // Leaf recovery and scoped controls use the parent's original coordinates.
    val source = toleranceCheck as? FiniteSourceAcceptance
    if (source?.leafInteriorModel != null || source?.leafToleranceModel != null) return false
    if (!optimize && (allSolutions || (solutionCap ?: 1L) > 1L)) return false
    if (sourceControls != null ||
        preparedPlan.weightedClauses != null || localSearchObjective != null || (optimize && objective == null) ||
        numericalRepairCheck != null || onPortfolioSession != null || onPortfolioRootPoint != null ||
        onPortfolioJointRepair != null || problem.rootDeductions !is PropagationResult.Implied
    ) return false
    val options = executionOptions.reader()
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
): FiniteExecutionRequest? {
    val model = block.selection.problem
    val fixed = IntArrayList()
    for (local in block.bools.indices) {
        if (root.boolValueOrNull(block.bools[local]) != null) fixed.add(local)
    }
    val pins = PropagationResult.Implied(
        fixed.toIntArray(),
        BooleanArray(fixed.size) { requireNotNull(root.boolValueOrNull(block.bools[fixed[it]])) },
        IntArray(0),
        LongArray(0),
    )
    val baked = BakedProblem(
        model.numBoolVars, model.numIntVars, Array(block.ints.size) { problem.rootIntDomain(block.ints[it]) },
        model.factors, pins, model.impliedFactorMask, model.hasSymmetryBreaking,
        model.numRealVars, model.realLower, model.realUpper,
        modelBounds = model.intBounds, cancellation = childCancellation, settings = model.settings,
        projectionProviders = block.selection.providers, projectionSelection = block.selection::forEngineView,
        semantics = model.semantics,
    ).withRealDifferenceSystem(childCancellation)
    if (childCancellation()) return null
    val cost = if (childOptimize) objective?.let(block::objective) else null
    val plan = baked.prepareExecutionPlan(cost, preferFinite = true, cancellation = childCancellation)
    if (plan.decline == PreparedPlanDecline.RESOURCE || childCancellation()) return null
    return FiniteExecutionRequest(
        baked, plan, engine, childOptimize, cost, null, null, searchHints?.project(block), cores,
        executionOptions, randomSeed, defaultArms, lpConfig, zeroObjectivePricing, childCancellation,
        childBudget, solveBudgetMillis, false, null, deadlineExceeded,
        onEvent, onPortfolioEvent, onPortfolioFault, lpSolveContext,
        toleranceCheck = capturedRealAcceptance(baked, cancellation),
        numericalCompanionParams = companions?.copy(nodeBudget = childBudget),
        onPortfolioLpQuery = onPortfolioLpQuery, onPortfolioGuidance = onPortfolioGuidance,
    )
}

private fun SearchHints.project(block: IndependentSourceProjection): SearchHints {
    val bools = block.bools.withIndex().associate { it.value to it.index }
    val ints = block.ints.withIndex().associate { it.value to it.index }
    return copy(tiers = tiers.mapNotNull { tier ->
        val bs = tier.boolVars.asList().mapNotNull { bools[it] }.toIntArray()
        val xs = tier.intVars.asList().mapNotNull { ints[it] }.toIntArray()
        if (bs.isEmpty() && xs.isEmpty()) null else tier.copy(boolVars = bs, intVars = xs)
    })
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
