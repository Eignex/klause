package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.SearchHints
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.Candidate
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.floorDouble
import com.eignex.klause.solver.result.PresolveStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.FinitePointCheck
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.capturedRealAcceptance
import com.eignex.klause.solver.withRealDifferenceSystem
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal fun FinitePipeline.executeIndependent(
    layout: IndependentLayout?,
    request: FiniteExecutionRequest,
    callbacks: FiniteExecutionCallbacks,
): FiniteExecutionResult {
    if (layout == null || layout.groups.size < 2 || !request.separable()) return execute(request, callbacks)
    val started = TimeSource.Monotonic.markNow()
    val stop = request.cancellation
    val blocks = layout.selection.projectBlocks(layout.groups, stop)
        ?: return execute(request, callbacks)
    val root = request.problem.rootDeductions as? PropagationResult.Implied ?: return execute(request, callbacks)
    val joined = BlockPoint(request.problem)
    val outcomes = ArrayList<String>()
    var stats = SolveStats.EMPTY
    var complete = true
    var missing = false
    var reason: TerminationReason? = null
    var direction: List<BigFraction>? = null
    val objective = request.objective
    var bound: BigFraction? = objective?.let { BigFraction.ofLong(it.constant) }

    fun finish(
        verdict: FiniteExecutionVerdict,
        sample: Sample? = null,
        gap: Double? = null,
    ): FiniteExecutionResult.Completed {
        val elapsed = started.elapsedNow().inWholeMilliseconds
        val run = stats.run.copy(backend = stats.run.backend.ifEmpty { "components" }, wallMs = elapsed)
        val report = stats.copy(run = run,
            presolve = PresolveStats(components = layout.stats.copy(outcomes = outcomes.toList())))
        if (sample != null) {
            if (request.optimize && request.engine != FiniteEngine.FIXED) {
                callbacks.onImprovement(FiniteImprovement(sample, "components", elapsed,
                    requireNotNull(objective).evaluate(sample)))
            } else callbacks.onSample(sample)
        }
        return FiniteExecutionResult.Completed(verdict, report, if (sample == null) 0 else 1, sample, elapsed,
            direction.takeIf { verdict == FiniteExecutionVerdict.UNBOUNDED },
            terminationReason = reason.takeIf {
                verdict == FiniteExecutionVerdict.UNKNOWN || verdict == FiniteExecutionVerdict.BEST_FOUND
            }, gapBound = gap).also {
            it.completeSearchAdmitted = complete
            if (outcomes.size == blocks.size && verdict != FiniteExecutionVerdict.UNSAT) it.componentBound = bound
        }
    }

    val companions = request.numericalCompanionParams?.independentShare(blocks.size)
    for (block in blocks) {
        if (stop()) break
        val child = request.child(block, root, companions) ?: break
        val fixed = child.fixedBlock()
        if (fixed == null && request.nodeBudget?.exhausted() == true) break
        var witness: Sample? = null
        val result = fixed ?: execute(child,
            FiniteExecutionCallbacks({ witness = it }, { witness = it.sample }))
        if (result !is FiniteExecutionResult.Completed) return result
        stats = stats.mergedWith(result.stats)
        outcomes.add(result.verdict.name)
        complete = complete && result.completeSearchAdmitted == true
        if (result.verdict == FiniteExecutionVerdict.UNSAT) return finish(FiniteExecutionVerdict.UNSAT)
        val point = result.bestSample ?: witness
        if (point == null) {
            missing = true
        } else {
            joined.add(block, point)
            result.unboundedDirection?.let { local ->
                val ray = MutableList(request.problem.numRealVars) { BigFraction.ZERO }
                block.reals.forEachIndexed { index, id -> ray[id] = local[index] }
                direction = ray
            }
        }
        if (result.verdict == FiniteExecutionVerdict.UNKNOWN || result.verdict == FiniteExecutionVerdict.BEST_FOUND) {
            reason = reason ?: result.terminationReason ?: TerminationReason.BudgetExhausted
        }
        val lower = when {
            result.gapBound != null -> BigFraction.ofDouble(result.gapBound)
            result.verdict == FiniteExecutionVerdict.OPTIMAL && point != null -> child.objective?.evaluateExact(point)
            else -> result.nativeObjectiveBound?.value
        }
        bound = if (bound != null && lower != null) bound + lower else null
    }
    if (outcomes.size != blocks.size || stop()) {
        reason = when {
            request.deadlineExceeded() -> TerminationReason.Timeout
            stop() -> TerminationReason.Cancelled
            else -> TerminationReason.BudgetExhausted
        }
        return finish(FiniteExecutionVerdict.UNKNOWN)
    }
    if (missing) return finish(FiniteExecutionVerdict.UNKNOWN)
    val sample = joined.sample()
    if (request.toleranceCheck?.invoke(sample) == false) {
        reason = TerminationReason.RepresentationDeclined
        return finish(FiniteExecutionVerdict.UNKNOWN)
    }
    if (!request.optimize) return finish(FiniteExecutionVerdict.SAT, sample)
    if (direction != null) return finish(FiniteExecutionVerdict.UNBOUNDED, sample)
    val value = requireNotNull(objective).evaluateExact(sample)
    if (bound != null && (value == bound || request.optimalityGap?.closes(value, bound) == true)) {
        val gapBound = if (bound < value) bound.floorDouble() else null
        return finish(FiniteExecutionVerdict.OPTIMAL, sample, gapBound)
    }
    reason = reason ?: TerminationReason.BudgetExhausted
    return finish(FiniteExecutionVerdict.BEST_FOUND, sample)
}

// A fully propagated block has a single possible point, even when search has spent its last node.
private fun FiniteExecutionRequest.fixedBlock(): FiniteExecutionResult.Completed? {
    if (problem.numRealVars != 0) return null
    val pins = problem.rootDeductions as? PropagationResult.Implied ?: return null
    if (pins.numBools != problem.numBoolVars) return null
    val ints = LongArray(problem.numIntVars) {
        val domain = problem.rootIntDomain(it)
        if (domain.min != domain.max) return null
        domain.min
    }
    val sample = Sample(pins.boolValues.copyOf(), ints)
    val check = FinitePointCheck(problem).check(Candidate(sample, Unit), cancellation,
        onWork = { cancellation.charge(it) })
    if (check !is Verification.Accepted) return null
    val verdict = if (optimize) FiniteExecutionVerdict.OPTIMAL else FiniteExecutionVerdict.SAT
    return FiniteExecutionResult.Completed(verdict, SolveStats.EMPTY, 1, sample, 0).also {
        it.completeSearchAdmitted = true
    }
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
): FiniteExecutionRequest? {
    val model = block.selection.problem
    val fixed = block.bools.indices.filter { root.boolValueOrNull(block.bools[it]) != null }
    val pins = PropagationResult.Implied(fixed.toIntArray(), BooleanArray(fixed.size) {
        requireNotNull(root.boolValueOrNull(block.bools[fixed[it]]))
    }, IntArray(0), LongArray(0))
    val baked = BakedProblem(
        model.numBoolVars, model.numIntVars, Array(block.ints.size) { problem.rootIntDomain(block.ints[it]) },
        model.factors, pins, model.impliedFactorMask, model.hasSymmetryBreaking,
        model.numRealVars, model.realLower, model.realUpper,
        modelBounds = model.intBounds, cancellation = cancellation, settings = model.settings,
        projectionProviders = block.selection.providers, projectionSelection = block.selection::forEngineView,
        semantics = model.semantics,
    ).withRealDifferenceSystem(cancellation)
    if (cancellation()) return null
    val cost = objective?.let(block::objective)
    val plan = baked.prepareExecutionPlan(cost, preferFinite = true, cancellation = cancellation)
    if (plan.decline == PreparedPlanDecline.RESOURCE || cancellation()) return null
    val allowance = nodeBudget?.trackedChild()
    return FiniteExecutionRequest(
        baked, plan, engine, optimize, cost, null, null, searchHints?.project(block), cores,
        executionOptions, randomSeed, defaultArms, lpConfig, zeroObjectivePricing, cancellation,
        allowance, solveBudgetMillis, false, null, deadlineExceeded,
        onEvent, onPortfolioEvent, onPortfolioFault, lpSolveContext,
        toleranceCheck = capturedRealAcceptance(baked, cancellation),
        numericalCompanionParams = companions?.copy(nodeBudget = allowance),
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

    fun add(block: IndependentSourceProjection, point: Sample) {
        block.bools.forEachIndexed { local, id -> bools[id] = point.boolValue(local) }
        block.ints.forEachIndexed { local, id -> ints[id] = point.intValue(local) }
        block.reals.forEachIndexed { local, id ->
            reals[id] = point.approximateRealValue(local)
            if (point.exactReals == null) exact = null else exact?.set(id, point.exactReals[local])
        }
    }

    fun sample(): Sample = Sample(bools, ints, reals, exact?.takeIf { it.isNotEmpty() })
}
