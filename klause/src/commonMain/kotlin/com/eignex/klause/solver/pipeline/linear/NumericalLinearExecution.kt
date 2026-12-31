package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.bnb.linear.LinearAuthorityInvocation
import com.eignex.klause.bnb.linear.NumericalLinearModel
import com.eignex.klause.bnb.linear.NumericalLinearSearch
import com.eignex.klause.bnb.linear.NumericalRepairStep
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ToleranceRowScale
import com.eignex.klause.ir.semantic
import com.eignex.klause.ir.toleranceRows
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.lp.relaxation.provesUnboundedWithinTolerance
import com.eignex.klause.lp.relaxation.simplexFeasibilityTolerance
import com.eignex.klause.presolve.PreparedSource
import com.eignex.klause.presolve.PresolvePipeline
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.smallestFirst
import com.eignex.klause.solver.execution.sourceValue
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.incompleteOpenExecution
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.compactGroups
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.plan.independentLayout
import com.eignex.klause.solver.plan.objective
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.plan.weighs
import com.eignex.klause.solver.resources.lpWorkToMoves
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.Completion
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.PreparedLinearSource
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.check
import com.eignex.klause.solver.source.workingGapTolerance
import com.eignex.klause.solver.validation.ExactRealPoint
import com.eignex.klause.solver.validation.LinearSourceCheck
import com.eignex.klause.solver.validation.RealToleranceScope
import com.eignex.klause.solver.validation.booleanTruth
import com.eignex.klause.solver.validation.checkExactRealRows
import com.eignex.klause.solver.validation.checkLinearSourceRecession
import com.eignex.klause.solver.validation.verifyCapturedRealTolerance
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import com.eignex.klause.util.latched
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.random.Random

internal fun executeNumericalOpenLinear(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    params: TheoryParams,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): OpenTheoryExecution {
    val linear = invocation.linearSource
    val model = linear?.view?.model ?: request.preparedPlan.sourceModel ?: request.model
    val retained = params.copy(cancellation = params.cancellation.latched(), timeout = params.timeout.latched())
    val stop = retained.cancellation.includingStop(retained.timeout)
    val presolveStop = request.presolveCancellation.includingStop(stop)
    val prepared = if (!invocation.request.engine.isWitnessOnly) {
        PresolvePipeline.prepareSource(
            problem = model,
            config = request.presolveConfig,
            linearObjective = request.minimizedObjective,
            solutionSetSensitive = request.solutionSetSensitive,
            cancellation = presolveStop,
            presolveBudget = request.presolveBudget,
            allowRealColumnReductions = !request.solutionSetSensitive && linear?.quadratic == null,
        )
    } else {
        PreparedSource.unchanged(model, request.presolveBudget)
    }
    if (prepared.infeasible) {
        val stats = SolveStats(presolve = prepared.stats)
        return if (request.objective == null) {
            OpenTheoryExecution.Satisfy(OpenTheoryResult.Unsat(stats, invocation.source.semantics))
        } else {
            OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(stats, semantics = invocation.source.semantics))
        }
    }
    val workingModel = prepared.problem
    val selection = if (prepared.changed) {
        FactorProjectionProviders.default().prepare(workingModel)
    } else {
        request.componentPlan.factorProjections.forEngineView(model)
    }
    val layout = selection.independentLayout(stop, request.presolveBudget)
    val presolveStats = prepared.stats.copy(components = layout.stats)
    if (invocation.request.engine.pureLocalSearch) {
        return numericalLinearWalk(invocation, request, retained, selection, onAccepted, tuning)
            .withSourceSemantics(invocation.source.semantics)
            .mapComponentStats { it.copy(presolve = presolveStats) }
    }
    if (layout.groups.size > 1 && model === request.model &&
        linear?.quadratic == null &&
        linear?.view?.source?.extensions.isNullOrEmpty() &&
        !invocation.request.engine.isWitnessOnly
    ) {
        decomposeNumericalOpenBlocks(
            invocation, request, retained, model, prepared, selection, layout, presolveStats, onAccepted, tuning,
        )?.let { return it }
    }
    return numericalLinearSearch(
        invocation, request, retained, onAccepted, null, prepared, tuning,
    ).mapComponentStats {
        it.copy(presolve = presolveStats)
    }
}

private fun decomposeNumericalOpenBlocks(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    retained: TheoryParams,
    model: Problem,
    prepared: PreparedSource,
    selection: PreparedFactorProjections,
    layout: IndependentLayout,
    presolveStats: PresolveStats,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    tuning: EngineTuning,
): OpenTheoryExecution? {
    val stop = retained.cancellation.includingStop(retained.timeout)
    val workingModel = prepared.problem
    val workingObjective = if (prepared.changed) prepared.objective ?: request.minimizedObjective else {
        request.minimizedObjective
    }
    val groups = compactGroups(
        layout.groups,
        OPEN_BLOCK_COMPACTION_MIN_GROUPS,
        hasObjective = workingObjective?.let { cost ->
            { group: IntArray ->
                group.any { id ->
                    val factor = workingModel.factors[id]
                    cost.weighs(factor.boolVars, factor.intVars, factor.variables.reals)
                }
            }
        },
        isTiny = { it.size <= OPEN_BLOCK_TINY_MAX_FACTORS },
        merge = ::mergeOpenFactorGroups,
    )
    if (groups.size < 2) return null
    val projected = selection.projectBlocks(groups, stop) ?: return null
    fun hasObjective(block: IndependentSourceProjection): Boolean =
        workingObjective?.weighs(block.bools, block.ints, block.reals) == true
    val blocks = projected.smallestFirst(::hasObjective)
    val linear = invocation.linearSource
    val semantics = invocation.source.semantics
    val hasPositiveTolerance = semantics.effective.feasibilityTolerance?.isExact == false
    val blockRowScales = if (hasPositiveTolerance) {
        val scales = buildBlockRowScales(blocks, workingModel, prepared, linear, stop) ?: return null
        // Simplex equilibration reads each block's own matrix; split only when every block keeps the parent's
        // exponents.
        val scalesMatch = blocks.indices.all { i ->
            val own = blocks[i].selection.problem.toleranceRowScale(stop)
            own != null && scales[i].sameExponents(own)
        }
        if (!scalesMatch) return null
        scales
    } else null
    val wholeTolerance = linear?.workingGapTolerance() ?: request.gapTolerance
    val weightedCount = if (workingObjective != null) blocks.count(::hasObjective) else 0
    val blockTolerance = if (wholeTolerance != null && !wholeTolerance.isExact && weightedCount > 1) {
        val splitAbs = wholeTolerance.absolute.fraction() * BigFraction.ofLong(weightedCount.toLong()).reciprocal()
        wholeTolerance.copy(absolute = splitAbs.semantic())
    } else {
        wholeTolerance
    }
    val adjustment = prepared.mapping.objectiveAdjustment
    val composed = composeOpenBlocks(
        request, layout, retained, blocks, null, SourcePublicationObserver(null),
        workingModel = workingModel,
        workingObjective = workingObjective,
        gapTolerance = wholeTolerance,
        objectiveAdjustment = adjustment,
    ) { index, controls ->
        val block = blocks[index]
        val weighted = workingObjective != null && hasObjective(block)
        numericalLinearSearch(
            invocation, request, controls, null, block, null, tuning,
            blockObjective = if (weighted) workingObjective.let(block::objective) else null,
            blockRowScale = blockRowScales?.get(index),
            blockTolerance = if (weighted) blockTolerance else null,
            blockOptimize = weighted,
        )
    }
    return finalizeComposedNumerical(
        invocation, request, model, prepared, composed, layout, presolveStats, onAccepted, stop,
    )
}

// Preserve the parent source's equilibrated row exponents per block so each block reads the exact same feasibility
// slack as whole-model solving, even when blocks have widely differing coefficient magnitudes or presolve ran.
private fun buildBlockRowScales(
    blocks: List<IndependentSourceProjection>,
    workingModel: Problem,
    prepared: PreparedSource,
    linear: PreparedLinearSource?,
    stop: ExecutionControl,
): List<ToleranceRowScale>? {
    if (linear == null) {
        val parentScale = workingModel.toleranceRowScale(stop) ?: return null
        return blocks.map { parentScale.projectGroups(it.factors) }
    }
    val sourceScale = linear.view.source.toleranceRowScale(stop) ?: return null
    var workingScale: ToleranceRowScale? = null
    return blocks.map { block ->
        val blockFactors = block.selection.problem.factors
        val groupStart = IntArray(blockFactors.size + 1)
        for (local in blockFactors.indices) {
            groupStart[local + 1] = groupStart[local] + blockFactors[local].toleranceRows.size
        }
        val exponents = IntArray(groupStart[blockFactors.size])
        for (local in blockFactors.indices) {
            val count = groupStart[local + 1] - groupStart[local]
            if (count == 0) continue
            val workingIdx = block.factors[local]
            val origIdx = if (prepared.changed) (prepared.sourceFactorIds?.getOrNull(workingIdx) ?: -1) else workingIdx
            val sourceRowIdx = if (origIdx >= 0) linear.view.sourceRowIndex(origIdx) else -1
            if (origIdx >= 0 && sourceRowIdx >= 0 && linear.view.sourceRowScale(origIdx) == BIG_ONE) {
                val exp = sourceScale.exponent(sourceRowIdx, 0)
                for (pos in 0 until count) exponents[groupStart[local] + pos] = exp
            } else {
                val fallback = workingScale
                    ?: (workingModel.toleranceRowScale(stop) ?: return null).also { workingScale = it }
                for (pos in 0 until count) exponents[groupStart[local] + pos] = fallback.exponent(workingIdx, pos)
            }
        }
        ToleranceRowScale.ofExponents(groupStart, exponents)
    }
}

private fun finalizeComposedNumerical(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    model: Problem,
    prepared: PreparedSource,
    composed: OpenTheoryExecution,
    layout: IndependentLayout,
    presolveStats: PresolveStats,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    stop: ExecutionControl,
): OpenTheoryExecution? {
    val semantics = invocation.source.semantics
    val policy = checkNotNull(semantics.effective.feasibilityTolerance)
    val linear = invocation.linearSource
    val workingModel = prepared.problem
    fun withStats(execution: OpenTheoryExecution): OpenTheoryExecution =
        execution.withSourceSemantics(semantics).mapComponentStats {
            val outcomes = it.presolve?.components?.outcomes
            val components = if (outcomes != null) layout.stats.copy(outcomes = outcomes) else layout.stats
            it.copy(presolve = presolveStats.copy(components = components))
        }
    val workingAssignment = when (composed) {
        is OpenTheoryExecution.Satisfy -> (composed.result as? OpenTheoryResult.Sat)?.assignment
        is OpenTheoryExecution.Optimize -> when (val r = composed.result) {
            is OpenTheoryOptimum.Optimal -> r.assignment
            is OpenTheoryOptimum.Unbounded -> r.witness
            is OpenTheoryOptimum.Bounded -> r.incumbent
            else -> null
        }
    } ?: return withStats(composed)
    val workingSample = workingAssignment.toSample(workingModel)
    val liftedSample = if (prepared.changed) {
        prepared.mapping.reconstructFrom(workingModel, workingSample)
    } else {
        workingSample
    }
    val checkedLinear = linear?.check(liftedSample, stop)
    val accepted = when {
        linear != null -> checkedLinear is LinearSourceCheck.Accepted
        prepared.changed -> checksOriginalDiscreteFactors(model, liftedSample, stop) &&
            (verifyCapturedRealTolerance(model, liftedSample, policy, stop, integerRows = false) is
                Verification.Accepted)
        else -> true
    }
    if (!accepted) return null
    val rawDir = (composed as? OpenTheoryExecution.Optimize)?.evidence?.recessionDirection
    val liftedDir = rawDir?.let { dir ->
        if (prepared.changed && !prepared.rebuild.isEmpty) {
            liftPreparedDirection(prepared, workingModel, model, dir)
        } else {
            dir
        }
    }
    val sourceDir = if (liftedDir != null && linear != null) {
        linear.view.sourceDirection(liftedDir, model.numRealVars)
    } else liftedDir
    if (composed is OpenTheoryExecution.Optimize && composed.result is OpenTheoryOptimum.Unbounded) {
        val rayValid = if (linear != null) {
            val base = (checkedLinear as LinearSourceCheck.Accepted).witness
            sourceDir != null && checkLinearSourceRecession(base, sourceDir, stop, withinRounding = true)
        } else {
            liftedDir != null && request.minimizedObjective?.let {
                model.provesUnboundedWithinTolerance(
                    it, liftedSample, liftedDir.take(model.numRealVars), policy, stop,
                    integers = liftedDir.drop(model.numRealVars),
                )
            } == true
        }
        if (!rayValid) return null
    }
    val originalSample = (linear?.originalNumericalSample(liftedSample) ?: liftedSample).withSourceSemantics(semantics)
    val originalAssignment = OpenTheoryAssignment.Sampled(originalSample)
    if (composed is OpenTheoryExecution.Satisfy) {
        val updated = when (val r = composed.result) {
            is OpenTheoryResult.Sat -> r.copy(assignment = originalAssignment, semantics = semantics)
            else -> r
        }
        return withStats(OpenTheoryExecution.Satisfy(updated))
    }
    val optimize = composed as OpenTheoryExecution.Optimize
    val publication = SourcePublicationObserver(onAccepted)
    val published = publication.execute {
        val workingValue = when (val r = optimize.result) {
            is OpenTheoryOptimum.Optimal -> r.value
            is OpenTheoryOptimum.Unbounded -> r.value
            is OpenTheoryOptimum.Bounded -> r.value
            else -> null
        }
        if (workingValue != null && request.objective != null) {
            val directed = if (request.maximize) workingValue.negated() else workingValue
            val originalValue = linear?.let { directed * it.view.objectiveScale.reciprocal() } ?: directed
            publication.accepted(originalSample, SourceValue.Rational(originalValue))
        }
        val updated = when (val r = optimize.result) {
            is OpenTheoryOptimum.Optimal -> r.copy(assignment = originalAssignment, semantics = semantics)
            is OpenTheoryOptimum.Unbounded -> r.copy(witness = originalAssignment, semantics = semantics)
            is OpenTheoryOptimum.Bounded -> r.copy(incumbent = originalAssignment, semantics = semantics)
            else -> r
        }
        OpenTheoryExecution.Optimize(
            updated,
            optimize.evidence.copy(
                publication = publication.latest,
                recessionDirection = if (optimize.result is OpenTheoryOptimum.Unbounded) sourceDir else null,
            ),
            semantics,
        )
    }
    return withStats(published)
}

private fun liftPreparedDirection(
    prepared: PreparedSource,
    workingModel: Problem,
    originalModel: Problem,
    direction: List<BigFraction>,
): List<BigFraction>? {
    val nReal = workingModel.numRealVars
    val nInt = workingModel.numIntVars
    if (direction.size != nReal + nInt) return null
    val (liftedReals, liftedInts) = prepared.rebuild.liftDirection(
        realDirection = direction.take(nReal),
        intDirection = direction.drop(nReal),
        numSourceReals = originalModel.numRealVars,
        numSourceInts = originalModel.numIntVars,
    ) ?: return null
    return liftedReals + liftedInts
}

private fun numericalLinearWalk(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    params: TheoryParams,
    selection: PreparedFactorProjections,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    tuning: EngineTuning,
): OpenTheoryExecution {
    val problem = selection.problem
    val linear = invocation.linearSource
    val semantics = invocation.source.semantics
    val policy = checkNotNull(semantics.effective.feasibilityTolerance)
    val scope = RealToleranceScope.of(problem)
    val stop = params.cancellation.includingStop(params.timeout)
    val objective = request.minimizedObjective
    fun accepts(sample: Sample, checking: ExecutionControl): Boolean = if (linear != null) {
        linear.check(sample, checking) is LinearSourceCheck.Accepted
    } else {
        checksOriginalDiscreteFactors(problem, sample, checking) &&
            scope.verify(problem, sample, policy, checking, integerRows = false) is Verification.Accepted
    }
    val controls = LocalSearchParams(
        maxFlips = params.maxFlips, maxInstructions = params.maxInstructions, nodeBudget = params.nodeBudget,
        randomSeed = params.randomSeed, cancellation = stop,
    )
    val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
    funding.grant(funding.remainingWork)
    val context = LpSolveContext.finite(true, policy.simplexFeasibilityTolerance(), tuning.lp.engine)
    val budget = SourceLpBudget(
        maxOperations = params.sourceLpOperations, solveContext = { context }, funding = funding, lpTuning = tuning.lp,
    )
    val source = if (problem.numRealVars == 0 || funding.paused || params.sourceLpOperations == 0) null else {
        NumericalLinearModel.capture(problem, objective, funding, stop,
            rangedIndicators = linear?.view?.source?.extensions?.isNotEmpty() == true)
    }
    val repair = source?.let {
        NumericalLinearSearch(it, budget, null, ::accepts, { _, _, _ -> false }, { _, _ -> }, tuning.bnb)
    }
    val random = Random(params.randomSeed)
    var charged = 0L
    return repair.use {
        val completion = CandidateCompletion { candidate, checking ->
            val point = if (repair == null || source == null || budget.paused || budget.operationDenied) null else {
                source.completeReals(repair, candidate, random, checking, funding.availableWork)
            }
            val work = lpWorkToMoves((funding.spent - charged).toDouble())
            charged = funding.spent
            when {
                checking() -> Completion.Undecided(work)
                point != null && accepts(point, checking) -> Completion.Witness(point, work)
                accepts(candidate, checking) -> Completion.Witness(candidate, work)
                else -> Completion.Refuted(work = work)
            }
        }
        val walk = NumericalOpenLocalSearch(
            LocalSearchModel.open(problem, selection), controls, completion, tuning.localSearch,
            original = { (linear?.originalNumericalSample(it) ?: it).withSourceSemantics(semantics) },
            stopped = { if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled },
        )
        if (objective == null) OpenTheoryExecution.Satisfy(walk.satisfy())
        else walk.optimize(objective, onAccepted, invocation::sourceValue)
    }
}

// The numerical model has private Boolean selectors for disjunctions and disequality sides. Sample those choices
// while retaining every discrete coordinate of the walk. The LP supplies only the continuous coordinates.
private fun NumericalLinearModel.completeReals(
    repair: NumericalLinearSearch,
    candidate: Sample,
    random: Random,
    checking: ExecutionControl,
    work: Long,
): Sample? {
    val boolCount = context.coordinateCount - candidate.numIntVars - candidate.numRealVars
    val bools = (0 until boolCount).associateWith { id ->
        if (checking()) return null
        if (id < candidate.numBoolVars) candidate.boolValue(id) else random.nextBoolean()
    }
    val pins = (0 until candidate.numIntVars).associate { id ->
        if (checking()) return null
        coordinate(id) to BigFraction.ofInteger(candidate.exactIntValue(id))
    }
    val step = repair.repairPoint(SourceCondition(bools, pins, pins), checking, ExecutionControl.Never,
        quantum = work, largerPreparationOfferPossible = false)
    val point = (step as? NumericalRepairStep.RelaxedPoint)?.point ?: return null
    return candidate.copy(reals = point.copyOfRange(0, candidate.numRealVars), exactReals = null)
}

private fun numericalLinearSearch(
    invocation: PreparedSourceInvocation,
    request: OpenTheoryRequest,
    params: TheoryParams,
    onAccepted: ((SourceIncumbentPublication) -> Unit)?,
    block: IndependentSourceProjection?,
    prepared: PreparedSource?,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    blockObjective: LinearObjective? = null,
    blockRowScale: ToleranceRowScale? = null,
    blockTolerance: OptimalityTolerance? = null,
    blockOptimize: Boolean = request.objective != null,
): OpenTheoryExecution {
    val semantics = invocation.source.semantics
    val policy = checkNotNull(semantics.effective.feasibilityTolerance)
    val cancellation = params.cancellation
    val timeout = params.timeout
    val stop = cancellation.includingStop(timeout)
    val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
    funding.grant(funding.remainingWork)
    val linear = invocation.linearSource.takeIf { block == null }
    val activePrepared = prepared.takeIf { block == null }
    val hasPresolveChange = activePrepared?.changed == true
    val originalProblem = block?.selection?.problem ?: linear?.view?.model ?: request.preparedPlan.sourceModel
        ?: request.model
    val problem = if (hasPresolveChange) checkNotNull(activePrepared).problem else originalProblem
    val objective = if (block != null) {
        blockObjective
    } else {
        activePrepared?.objective ?: request.minimizedObjective
    }
    val objectiveOffset = if (hasPresolveChange) {
        checkNotNull(activePrepared).mapping.objectiveAdjustment.offset
    } else {
        BigFraction.ZERO
    }
    fun incomplete(reason: TerminationReason) =
        incompleteOpenExecution(if (blockOptimize) request.objective else null, reason).withSourceSemantics(semantics)
    if (invocation.request.engine.isWitnessOnly) {
        return incomplete(TerminationReason.Unsupported)
    }
    val rangedIndicators = linear?.view?.source?.extensions?.isNotEmpty() == true
    val source = NumericalLinearModel.capture(
        problem, objective, funding, stop,
        rangedIndicators = rangedIndicators,
        objectiveOffset = objectiveOffset,
        rowScaleOverride = blockRowScale,
    ) ?: return incomplete(when {
        timeout() -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        funding.exhausted -> TerminationReason.BudgetExhausted
        else -> TerminationReason.Unsupported
    })
    val tolerance = if (block != null) blockTolerance else (linear?.workingGapTolerance() ?: request.gapTolerance)
    fun liftSample(sample: Sample): Sample =
        if (hasPresolveChange) checkNotNull(activePrepared).mapping.reconstructFrom(problem, sample) else sample
    fun accepted(sample: Sample, checking: ExecutionControl): Boolean {
        val lifted = liftSample(sample)
        return when {
            linear != null -> linear.check(lifted, checking) is LinearSourceCheck.Accepted
            hasPresolveChange -> checksOriginalDiscreteFactors(originalProblem, lifted, checking) &&
                (verifyCapturedRealTolerance(originalProblem, lifted, policy, checking, integerRows = false) is
                    Verification.Accepted)
            else -> {
                val allRowsTolerated = invocation.linearSource != null && semantics.effective.floats == null
                (if (allRowsTolerated) true else source.checksDiscreteRows(sample, checking)) &&
                    (verifyCapturedRealTolerance(
                        problem, sample, policy, checking, integerRows = allRowsTolerated,
                        rowScaleOverride = blockRowScale,
                    ) is Verification.Accepted)
            }
        }
    }
    fun liftDirection(direction: List<BigFraction>): List<BigFraction>? {
        if (!hasPresolveChange || activePrepared.rebuild.isEmpty) return direction
        return liftPreparedDirection(activePrepared, problem, originalProblem, direction)
    }
    fun originalDirection(direction: List<BigFraction>): List<BigFraction> =
        checkNotNull(linear).view.sourceDirection(direction, originalProblem.numRealVars)
    fun checkedRay(sample: Sample, direction: List<BigFraction>, checking: ExecutionControl): Boolean {
        val lifted = liftSample(sample)
        val liftedDir = liftDirection(direction) ?: return false
        return if (linear != null) {
            val base = (linear.check(lifted, checking) as? LinearSourceCheck.Accepted)?.witness
            base != null && checkLinearSourceRecession(
                base, originalDirection(liftedDir), checking, withinRounding = true,
            )
        } else {
            val originalObj = if (block != null) objective else request.minimizedObjective
            originalObj?.let {
                originalProblem.provesUnboundedWithinTolerance(
                    it, lifted, liftedDir.take(originalProblem.numRealVars), policy,
                    checking, integers = liftedDir.drop(originalProblem.numRealVars),
                    rowScaleOverride = blockRowScale,
                )
            } == true
        }
    }

    val publication = SourcePublicationObserver(onAccepted)
    fun originalSample(sample: Sample): Sample {
        val lifted = liftSample(sample)
        return (linear?.originalNumericalSample(lifted) ?: lifted).withSourceSemantics(semantics)
    }
    val numericalContext = LpSolveContext.finite(
        numerical = true,
        feasibilityTolerance = policy.simplexFeasibilityTolerance(),
        tuning = tuning.lp.engine,
    )
    return publication.execute {
        LinearAuthorityInvocation(source.context, params, funding = funding,
            gapTolerance = tolerance, useSourceGap = false, solveContext = { numericalContext },
            numerical = { budget, publish ->
                NumericalLinearSearch(source, budget, tolerance, ::accepted, ::checkedRay, publish, tuning.bnb)
            }, bnbTuning = tuning.bnb, lpTuning = tuning.lp).use { search ->
            val result = search.run { sample, workingValue ->
                if (blockOptimize) {
                    val value = if (request.maximize) workingValue.negated() else workingValue
                    val original = linear?.let { value * it.view.objectiveScale.reciprocal() } ?: value
                    publication.accepted(originalSample(sample), SourceValue.Rational(original))
                }
            }
            val numerical = checkNotNull(search.numericalSearch)
            val complete = result.reason == TerminationReason.SearchExhausted
            val stats = search.stats
            val assignment = result.incumbent?.let {
                OpenTheoryAssignment.Sampled(originalSample(it))
            }
            if (!blockOptimize) {
                val verdict = when {
                    assignment != null -> OpenTheoryResult.Sat(assignment, stats, semantics)
                    complete && !numerical.hasUnresolvedLeaves -> OpenTheoryResult.Unsat(stats, semantics)
                    else -> OpenTheoryResult.Unknown(
                        if (complete) TerminationReason.RepresentationDeclined else result.reason, stats, semantics)
                }
                return@use OpenTheoryExecution.Satisfy(verdict)
            }

            val value = result.value
            val recession = numerical.unbounded?.takeIf { complete }
            val optimum = when {
                recession != null -> OpenTheoryOptimum.Unbounded(
                    OpenTheoryAssignment.Sampled(originalSample(recession.witness.sample)),
                    recession.witness.value, stats,
                    semantics = semantics)
                complete && value == null && !numerical.hasUnresolvedLeaves ->
                    OpenTheoryOptimum.Infeasible(stats, semantics = semantics)
                complete && value != null && numerical.covers(value) ->
                    OpenTheoryOptimum.Optimal(checkNotNull(assignment), value, stats,
                        semantics = semantics, gapBound = numerical.gapBound(value))
                else -> OpenTheoryOptimum.Bounded(
                    assignment, value, if (complete) TerminationReason.RepresentationDeclined else result.reason,
                    stats, semantics = semantics,
                )
            }
            OpenTheoryExecution.Optimize(optimum, OpenEvidence(
                publication = publication.latest,
                recessionDirection = recession?.direction?.let { rawDir ->
                    val liftedDir = liftDirection(rawDir)
                    when {
                        liftedDir == null -> null
                        linear != null -> originalDirection(liftedDir)
                        else -> liftedDir.takeIf { block != null }
                    }
                },
            ))
        }
    }
}

private fun checksOriginalDiscreteFactors(
    original: Problem,
    lifted: Sample,
    stop: ExecutionControl,
): Boolean {
    // Only rows without real coordinates reach this point.
    val point = ExactRealPoint(lifted, emptyList())
    for ((id, factor) in original.factors.withIndex()) {
        if (stop()) return false
        val holds = factor.booleanTruth(lifted)
            ?: (factor.variables.reals.isNotEmpty() ||
                checkExactRealRows(id, factor, point, ExecutionControl.Never) == null)
        if (!holds) return false
    }
    return true
}
