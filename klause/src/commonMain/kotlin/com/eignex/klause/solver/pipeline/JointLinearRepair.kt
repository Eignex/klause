package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.SOURCE_LP_WORK_QUANTUM
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityFeedbackRequest
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.SearchInvocationResources
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.toLongExact
import kotlin.math.round
import kotlin.time.TimeSource

internal data class JointRepairAttempt(
    val result: ExactNeighborhoodResult,
    val reason: TerminationReason? = null,
    val feasiblePoint: Sample? = null,
    val bound: SourceEvidence? = null,
)

internal data class JointRepairComparison(
    val condition: Long,
    val phase: String,
    val rawValue: BigFraction? = null,
    val completedValue: BigFraction? = null,
    val cutoff: BigFraction? = null,
    val candidateValue: BigFraction? = null,
    val disposition: String,
)

internal class JointLinearRepair(
    private val model: Problem,
    private val source: SourceProofContext,
    private val objective: LinearObjective?,
    private val params: TheoryParams,
    private val guidancePolicy: SparseSourceLpPolicy = SparseSourceLpPolicy(),
    private val boundOrdered: Boolean = false,
    private val external: () -> Sample? = { null },
    private val publicationLifetime: ExecutionControl? = null,
    sourceIntegers: IntArray? = null,
    private val onIncumbentImport: (() -> Unit)? = null,
    private val onIncumbentUse: (() -> Unit)? = null,
    private val observeExternalIncumbents: Boolean = false,
    sharedCompletions: LinearIncumbentSharing? = null,
    private val incumbentCompletionCheck: ((Sample, BigFraction, ExecutionControl) -> Boolean)? = null,
    private val onComparison: ((JointRepairComparison) -> Unit)? = null,
    private val repairGuidance: LinearRepairGuidance? = null,
    private val guideCapacityClosures: Boolean = false,
    onObservation: ((JointRepairObservation) -> Unit)? = null,
) : ExactNeighborhoodCompletion, AutoCloseable {
    private class CheckedCenter(val sample: Sample, val value: BigFraction?)
    private class CheckedProposal(val condition: ExactNeighborhoodCondition, val sample: Sample)

    private val sourceIntegers = sourceIntegers?.copyOf()
    private val stop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    private val state = OpenTheorySolveState(params)
    private val funding = SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit)
    private val budget = SourceLpBudget(maxOperations = params.sourceLpOperations,
        onWork = state.smt::observeSourceLp, funding = funding)
    private val stages = linkedMapOf<String, Long>()
    private val centerProgress = if (params.sourceRefutationCenterStep)
        JointRepairCenter(model, budget, stop) { selection?.eligibleInteger(it) == true } else null
    private var queryOriginalCondition: ExactNeighborhoodCondition? = null
    private var queryCenterStep: JointRepairCenter.Step? = null
    private var readyCenterStep: JointRepairCenter.Step? = null
    private var proposalHasCheckedCenter = false
    private val openingReporter = onObservation?.takeIf { guideCapacityClosures }
    private val observation = onObservation?.takeUnless { guideCapacityClosures }
        ?.let { JointRepairObservationCapture(budget, stop, it) }
    private var capturedOpening: JointLinkedOpening? = null
    private var proposalSequence = 0L
    private var observationQuery = 0L
    private var observedOperator = 0
    private var observedSchedulingRound = 0L
    private var observedRoots: List<Int> = emptyList()
    private val completion = if (params.sourceIncumbentCompletion)
        LinearIncumbentCompletion(budget, incumbentCompletionCheck, sharedCompletions) { stage, count ->
            val key = "jointRepairExternalCompletion$stage"
            stages[key] = combine(key, stages[key] ?: 0L, count)
        } else null
    private var comparisonCount = 0
    private var conditionSequence = 0L
    private var importedCenter: Sample? = null
    private var preparedCenter: CheckedCenter? = null
    private var checkedProposal: CheckedProposal? = null
    private var relaxationProposal: ExactNeighborhoodCondition? = null
    private var retainedProposal: ExactNeighborhoodCondition? = null
    private var publishedQueryIncumbent: Sample? = null
    private var bootstrapHint: LinearRepairGuidance.Hint? = null
    private var bootstrapPending = false
    private var bootstrapTried = false
    private var relaxationAttempted = false
    private val authority = LinearAuthority(budget, onLpShape = { shape ->
        if (shape.sparse) observe(shape.phase?.let { "jointRepairLpPhase_$it" } ?: "jointRepairLpNoPhase")
        if (!shape.admitted) observe("jointRepairLpDeclinedAttempts")
        stages["jointRepairLpMaxRows"] = maxOf(stages["jointRepairLpMaxRows"] ?: 0, shape.rows.toLong())
        stages["jointRepairLpMaxColumns"] = maxOf(stages["jointRepairLpMaxColumns"] ?: 0, shape.columns.toLong())
    }, retainLp = true, guidancePolicy = guidancePolicy,
        aggregateCuts = boundOrdered && params.sourceAggregateCuts)
    private var selection: JointRepairNeighborhood? = null
    private var rootPoint: Map<SourceCoordinate, Double>? = null
    private var rootStarted = false
    private var rootPreparationPending = false
    private var query: LinearAuthorityInvocation? = null
    private var linkedRegionAttempted = false
    private var linkedRegionActive = false
    private var rankedProbe: LiveJointCapacityProbe? = null
    private var rankedProbeAttempted = false
    private var anchor: Sample? = null
    private var pending: ExactNeighborhoodCondition? = null
    private val refutedConditions = ArrayDeque<ExactNeighborhoodCondition>()
    private var queryRefutationKey: ExactNeighborhoodCondition? = null
    private var queryRefutationScope: SourceScope? = null
    private var querySawExternal = false
    private var guidedProposal: ExactNeighborhoodCondition? = null
    private var queryFreedIntegers = 0
    private var checkedTrialWidth = 0
    private var checkedTrialCenter: Sample? = null
    private var enlargedTrialPending = false
    private var enlargedTrialAfterWitness = false
    private var enlargedTrialProposal: ExactNeighborhoodCondition? = null
    var incumbentTrialPending = false
        private set
    private var closed = false
    private var declined = false
    private var preparationWork = 0L
    val exhausted: Boolean get() = declined || funding.exhausted ||
        (!rootPreparationPending && budget.operations >= params.sourceLpOperations) ||
        (!rootPreparationPending && pending == null && (!state.work.hasAllowance() ||
            state.work.acceptedChecks >= params.maxLeaves))
    val work: Long get() = state.work.spent + funding.spent / LP_WORK_PER_NODE + preparationWork +
        (selection?.visitedEntries ?: 0)
    val stats: SolveStats get() = SolveStats(openTheory = state.work.snapshot(), smt = state.smt.snapshot().copy(
        completeSearchStages = (observations() + mapOf(
            "jointRepairSelectedIntegers" to (selection?.selectedIntegers ?: 0),
            "jointRepairConnectivityVisits" to (selection?.visitedEntries ?: 0),
            "jointRepairRefutationSeeds" to (selection?.refutationSeeds ?: 0),
            "jointRepairAdditionalRefutationSeeds" to (selection?.additionalRefutationSeeds ?: 0),
            "jointRepairPreparationEntries" to preparationWork,
            "jointRepairLpPreparations" to authority.preparations,
            "jointRepairLpReuses" to authority.reuses,
            "jointRepairFundedWork" to funding.spent,
            "jointRepairFundedAllocation" to funding.allocated,
        )).let { counters -> if (observation == null) counters else counters + observation.observations() }))

    private fun observe(stage: String) {
        stages[stage] = (stages[stage] ?: 0) + 1
    }

    private fun observeExternal(stage: String) {
        if (observeExternalIncumbents) observe("jointRepairExternal$stage")
    }

    private fun comparisonValue(sample: Sample): BigFraction? {
        if (onComparison == null || comparisonCount >= 64 || stop()) return null
        return objectiveValue(sample)
    }

    private fun objectiveValue(sample: Sample): BigFraction? {
        if (stop()) return null
        if (sample.numBoolVars != model.numBoolVars || sample.numIntVars != model.numIntVars ||
            sample.numRealVars != model.numRealVars || sample.algebraicReals != null || sample.symbolicReals != null ||
            sample.exactReals?.let { it.size != model.numRealVars } == true ||
            (sample.exactReals == null &&
                (0 until model.numRealVars).any { !sample.approximateRealValue(it).isFinite() })
        ) return null
        budget.observe(boundCertification = 1L + model.numBoolVars + model.numIntVars + model.numRealVars)
        if (funding.exhausted || completion?.checking(stop)?.invoke() == true) return null
        return objective?.evaluateExact(sample)
    }

    private fun compare(phase: String, disposition: String, raw: BigFraction? = null,
        completed: BigFraction? = null, cutoff: BigFraction? = null, candidate: BigFraction? = null) {
        if (onComparison == null || comparisonCount >= 64 || stop() || funding.exhausted) return
        comparisonCount++
        onComparison.invoke(JointRepairComparison(if (pending == null) 0L else conditionSequence,
            phase, raw, completed, cutoff, candidate, disposition))
    }

    private fun externalIncumbent(cutoff: BigFraction? = pending?.cutoff, allowEqual: Boolean = false): Sample? {
        val offered = external() ?: return null
        val raw = if (completion != null && offered.exactReals != null && cutoff != null)
            objectiveValue(offered) else comparisonValue(offered)
        val declined = cutoff != null && raw != null && (if (allowEqual) raw > cutoff else raw >= cutoff)
        if (completion != null && offered.exactReals != null && declined) {
            compare("external", "not-improving", raw = raw, cutoff = cutoff)
            return null
        }
        val completed = if (completion != null)
            completion.complete(source, offered, stop) else offered
        compare("external", if (completed == null) "completion-unavailable" else "available",
            raw = raw, completed = completed?.let(::comparisonValue), cutoff = cutoff)
        return completed
    }

    private fun checkedExternalCenter(cutoff: BigFraction? = null, allowEqual: Boolean = false): CheckedCenter? {
        val sample = externalIncumbent(cutoff, allowEqual) ?: return null
        if (completion != null) {
            budget.observe(boundCertification = 1L + model.numBoolVars + model.numIntVars + model.numRealVars)
            if (completion.checking(stop)()) return null
        }
        val value = objective?.evaluateExact(sample)
        if (model.numRealVars != 0 && sample.exactReals?.size != model.numRealVars) {
            observeExternal("MissingExactReals")
            return null
        }
        if (cutoff != null && (value == null || if (allowEqual) value > cutoff else value >= cutoff)) {
            observeExternal("NotImproving")
            compare("center", "not-improving", completed = value, cutoff = cutoff)
            return null
        }
        val checking = completion?.checking(stop) ?: stop
        val checked = SourceEvidenceVerifier(source.withLinearAuthority()).verify(
            SourceEvidence(source.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness), checking)
        if (checked != SourceEvidenceCheck.Checked) {
            observeExternal(if (checked is SourceEvidenceCheck.Rejected) "PointRejected" else "PointUnavailable")
            return null
        }
        compare("center", "checked", completed = value, cutoff = cutoff)
        selection?.clearRefutation()
        refutedConditions.clear()
        return CheckedCenter(sample, value)
    }

    private fun refreshedCenter(center: CheckedCenter): CheckedCenter {
        val cutoff = center.value ?: return center
        if (completion == null || stop()) return center
        val sample = external() ?: return center
        if (sample.algebraicReals != null || sample.symbolicReals != null ||
            (model.numRealVars != 0 && sample.exactReals?.size != model.numRealVars)
        ) return center
        budget.observe(boundCertification = 1L + model.numBoolVars + model.numIntVars + model.numRealVars)
        val checking = completion.checking(stop)
        if (checking()) return center
        val evidence = SourceEvidence(source.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
        if (SourceEvidenceVerifier(source.withLinearAuthority()).verify(evidence, checking) !=
            SourceEvidenceCheck.Checked
        ) return center
        val value = objective?.evaluateExact(sample) ?: return center
        if (value >= cutoff) return center
        if (incumbentCompletionCheck?.invoke(sample, value, checking) == false || checking()) return center
        observe("jointRepairCheckedCutoffRefreshes")
        compare("cutoff", "refreshed", completed = value, cutoff = cutoff)
        observe("jointRepairCheckedCenterRefreshes")
        compare("center", "refreshed", completed = value, cutoff = cutoff)
        return CheckedCenter(sample, value)
    }

    private fun queryObservations(authorityCuts: Set<String>): Map<String, Long> =
        query?.stats?.smt?.completeSearchStages.orEmpty().filterKeys { it !in authorityCuts }.mapKeys { (key, _) ->
            when (key) {
                "numericalRetainedNodes" -> "jointRepairPeakRetainedNodes"
                "numericalPendingLeaves" -> "jointRepairUnresolvedLeaves"
                "numericalFrontierPending" -> "jointRepairFrontierUnresolved"
                else -> if (key.startsWith("numericalExternal"))
                    "jointRepairQueryExternal" + key.removePrefix("numericalExternal")
                else "jointRepair" + key.removePrefix("numerical")
            }
        }

    private fun combine(key: String, before: Long, after: Long): Long =
        if ("Max" in key || "Peak" in key) maxOf(before, after) else before + after

    private fun observations(): Map<String, Long> {
        val cuts = authority.cutObservations()
        val current = queryObservations(cuts.keys)
        return (stages.keys + current.keys).associateWith { combine(it, stages[it] ?: 0, current[it] ?: 0) } +
            cuts.mapKeys { (key, _) -> "jointRepair" + key.removePrefix("numerical") }
    }

    fun search(
        adaptive: Boolean, seed: Long = params.randomSeed, sourceInputPass: Boolean = sourceIntegers != null,
    ): ExactNeighborhood {
        var focusedCutoff: BigFraction? = null
        var focusedRemaining = 0
        return ExactNeighborhood(
            model.numBoolVars, List(model.numIntVars + model.numRealVars) { BigFraction.ZERO }, this, objective,
            coordinateValues = { sample ->
                List(model.numIntVars) { BigFraction.of(sample.exactIntValue(it), BIG_ONE) } +
                    sample.exactReals.orEmpty()
            }, adaptive = adaptive, seed = seed, nodeBudget = params.nodeBudget?.allowance,
            maximumMoves = params.maxFlips, maximumInstructions = params.maxInstructions ?: Long.MAX_VALUE,
            maximumImprovementMoves = if (adaptive) params.alnsIterations.toLong() else null,
            nativeWork = { work }, completionStats = { stats }, onClose = ::close,
            prepareBooleanCenter = { prepare(it, bootstrap = !adaptive) }, rootCoordinateValue = ::center,
            rootCoordinateCount = model.numIntVars,
            completionExhausted = { exhausted },
            centerPreparationPending = { rootPreparationPending },
            continuePausedCompletion = {
                val proposal = checkedProposal
                val carriesRanked = proposal != null && proposal.condition === rankedProbe?.condition
                val carries = carriesRanked || proposal != null && proposal.condition === queryOriginalCondition &&
                    (query?.hasIncumbent == true || linkedRegionActive)
                if (carries) observe("jointRepairGrantedQueryResumeRequests")
                carries
            },
            reviseRefutedCenter = centerProgress?.let { ::reviseRefutedCenter },
            onProposalOperator = observation?.let {
                { operator, round ->
                    observedOperator = operator
                    observedSchedulingRound = round
                }
            },
            proposal = ExactNeighborhoodProposal { centers, bools, count, round, radius, cutoff ->
                retainedProposal?.let { return@ExactNeighborhoodProposal it }
                var bootstrap = bootstrapPending
                val checked = preparedCenter?.takeIf {
                    round == 0L &&
                        (cutoff == null || it.value?.let { value -> value < cutoff } == true)
                } ?: checkedExternalCenter(cutoff, allowEqual = bootstrapTried)
                checked?.sample?.let { sample ->
                    observe("jointRepairImportedCenters")
                    if (sample !== importedCenter) {
                        importedCenter = sample
                        onIncumbentImport?.invoke()
                    }
                }
                val current = if (round == 0L && checked != null && checked === preparedCenter)
                    refreshedCenter(checked) else checked
                val pooled = current?.sample
                if (bootstrap && current != null && dominatedBootstrap(current)) {
                    bootstrap = false
                    bootstrapPending = false
                    bootstrapTried = true
                    bootstrapHint = null
                    observe("jointRepairDominatedBootstrapsSkipped")
                }
                if (centerProgress != null) proposalHasCheckedCenter = pooled != null
                pooled?.let { sample ->
                    if (sample !== importedCenter) {
                        importedCenter = sample
                        onIncumbentImport?.invoke()
                    }
                }
                val from = pooled?.takeUnless { bootstrap }?.let { sample ->
                    List(model.numIntVars) { BigFraction.of(sample.exactIntValue(it), BIG_ONE) } +
                        sample.exactReals.orEmpty()
                } ?: centers
                val limit = current?.value ?: cutoff
                if (sourceInputPass && !adaptive && limit != null && limit != focusedCutoff) {
                    focusedCutoff = limit
                    focusedRemaining = sourceIntegers?.size ?: model.numIntVars
                    observe("jointRepairSourceInputPasses")
                }
                val checkedStart = pooled != null && completion != null && !bootstrap &&
                    (round == 0L || (bootstrapTried && !relaxationAttempted))
                if (round == 0L && completion != null) incumbentTrialPending = pooled != null
                val width = if (enlargedTrialAfterWitness) checkedTrialWidth + 1 else if (checkedStart) {
                    observe("jointRepairCheckedCenterStarts")
                    minOf(count, 2)
                } else if (sourceInputPass && !adaptive && round > 0L && focusedRemaining > 0) {
                    focusedRemaining--
                    observe("jointRepairSourceInputProposals")
                    minOf(count, 2)
                } else count
                if (pooled != null) {
                    selection?.clearRefutation()
                    onIncumbentUse?.invoke()
                }
                // A checked center needs no all-pinned rounded-root bootstrap.
                val proposalRound = if (bootstrap) 0L else if (pooled != null && completion != null)
                    round.coerceAtMost(Long.MAX_VALUE - 1) + 1 else round
                val size = if (enlargedTrialPending && width > checkedTrialWidth)
                    minOf(width, checkedTrialWidth + 1) else width
                val hint = if (pooled != null && completion != null) repairGuidance?.find(source) else null
                val guided = requireNotNull(selection).guide(hint, from, budget, stop)
                val binary = if (!adaptive && pooled != null && completion != null && !bootstrap)
                    requireNotNull(selection).binaryNeighborhood(hint, from, model.intBounds,
                        pooled.bools, limit, budget, stop) else null
                val relaxation = if (checkedStart && binary == null) requireNotNull(selection).relaxationNeighborhood(
                    hint, from, requireNotNull(pooled).bools, limit, budget, stop) else null
                if (checkedStart && hint != null) relaxationAttempted = true
                if (relaxation != null) observe("jointRepairRelaxationNeighborhoods")
                if (binary != null) observe("jointRepairBinarySupportNeighborhoods")
                (binary ?: relaxation ?: requireNotNull(selection).propose(
                    from, pooled?.bools ?: bools, size, proposalRound, radius, limit))
                    .also { condition ->
                        if (bootstrap) {
                            bootstrapPending = false
                            bootstrapTried = true
                            bootstrapHint = null
                            observe("jointRepairPaidRootBootstraps")
                        }
                        relaxationProposal = condition.takeIf { relaxation != null || binary != null }
                        checkedProposal = pooled?.takeIf { completion != null && !bootstrap }
                            ?.let { CheckedProposal(condition, it) }
                        if (observation != null) {
                            proposalSequence++
                            observationQuery = 0L
                            observation.proposal(proposalSequence, observedOperator, observedSchedulingRound,
                                proposalRound, count, size, when {
                                    bootstrap -> "rounded-paid-root"
                                    pooled == null -> "stored"
                                    else -> "checked-pooled"
                                },
                                from, model.numIntVars, sourceIntegers, observedRoots, condition)
                        }
                        guidedProposal = condition.takeIf { guided }
                        if (checkedStart) {
                            checkedTrialCenter = pooled
                            checkedTrialWidth = (sourceIntegers?.size ?: model.numIntVars) - condition.lower.size
                            enlargedTrialPending = adaptive &&
                                (sourceIntegers?.size ?: model.numIntVars) > checkedTrialWidth
                        }
                        if (enlargedTrialPending && width > checkedTrialWidth) enlargedTrialProposal = condition
                    }
            },
        )
    }

    private fun requestIncumbentPreparation() {
        if (completion == null || incumbentTrialPending) return
        budget.observe(preparation = 1L)
        val seed = external() ?: return
        if (seed.numBoolVars == model.numBoolVars && seed.numIntVars == model.numIntVars &&
            seed.numRealVars == model.numRealVars && seed.algebraicReals == null && seed.symbolicReals == null
        ) {
            incumbentTrialPending = true
            observe("jointRepairIncumbentPreparationStarts")
        }
    }

    private fun prepare(cancellation: ExecutionControl, bootstrap: Boolean): Boolean {
        check(!closed)
        if (stop() || exhausted || cancellation()) return false
        if (selection == null) {
            val token = stop or cancellation
            val construction = object : ExecutionControl() {
                override fun isCancelled(): Boolean = token()
                override fun deadline() = token.deadline()
                override val accounting: WorkMeter = WorkMeter { units ->
                    preparationWork += units
                    token.charge(units)
                }
            }
            selection = JointRepairNeighborhood.prepare(source, model.numIntVars, model.numRealVars, construction,
                sourceIntegers)
            selection?.onRefutationRoots = observation?.let { { roots -> observedRoots = roots } }
            if (selection == null) {
                declined = !stop() && !cancellation()
                return false
            }
        }
        if (rootPoint == null) {
            funding.grant(SOURCE_LP_WORK_QUANTUM)
            requestIncumbentPreparation()
            if (!rootStarted && completion != null) {
                preparedCenter = preparedCenter ?: checkedExternalCenter()
                if (stop() || exhausted || cancellation()) return false
                if (preparedCenter != null) {
                    bootstrapHint = repairGuidance?.find(source)?.takeIf { bootstrap }
                    bootstrapPending = bootstrapHint != null
                    rootPoint = emptyMap()
                    observe("jointRepairCheckedCenterPreparations")
                    return true
                }
            }
            if (!rootStarted) {
                if (!state.work.theoryCheck()) return false
                rootStarted = true
                observe("jointRepairRootQueries")
            }
            val result = if (boundOrdered && params.sourceCuts && params.sourcePointCuts)
                authority.advanceWithPointCuts(source, stop, retainBasePoint = true)
            else authority.advance(source, stop, cuts = boundOrdered && params.sourceCuts)
            for ((stage, count) in result.primalStages) {
                val key = "jointRepairRoot$stage"
                stages[key] = combine(key, stages[key] ?: 0L, count)
            }
            observe("jointRepairRootConsultations")
            rootPreparationPending = result.paused
            if (rootPreparationPending) {
                observe("jointRepairRootPauses")
                return false
            }
            if (stop()) return false
            val guidance = result.advisoryPoint ?: result.relaxedPoint
            rootPoint = guidance
            requireNotNull(selection).guide(guidance)
            stages["jointRepairGuidedIntegers"] = guidance.keys.count {
                it.kind == SourceCoordinate.Kind.Integer
            }.toLong()
            if (guidance.isEmpty()) observe("jointRepairRootGuidanceUnavailable")
        }
        return true
    }

    private fun center(index: Int): BigFraction {
        val prepared = preparedCenter?.let { BigFraction.of(it.sample.exactIntValue(index), BIG_ONE) }
        if (!bootstrapPending && prepared != null) return prepared
        val coordinate = SourceCoordinate(SourceCoordinate.Kind.Integer, index)
        val hint = bootstrapHint?.integer(index) ?: rootPoint?.get(coordinate)
        var value = hint?.takeIf { it.isFinite() }?.let { BigFraction.ofDouble(round(it)) }
            ?: prepared ?: BigFraction.ZERO
        val bounds = model.intBounds
        if (bounds.hasLower(index)) {
            val lower = BigFraction.ofLong(bounds.lower(index))
            if (value < lower) value = lower
        }
        if (bounds.hasUpper(index)) {
            val upper = BigFraction.ofLong(bounds.upper(index))
            if (value > upper) value = upper
        }
        return value
    }

    private fun dominatedBootstrap(checked: CheckedCenter): Boolean {
        val objective = objective ?: return false
        val cutoff = checked.value ?: return false
        val entries = model.numBoolVars.toLong() + model.numIntVars + model.numRealVars
        val work = 32L * (entries + 1L)
        val bytes = 256L * (entries + 1L)
        if (sourceIntegers != null || stop() || funding.availableWork <= work ||
            funding.remainingAllocation <= bytes) return false
        budget.observe(preparation = work)
        funding.charge(0L, bytes)
        if (objective.realCoefficientValues.any { it != 0.0 }) return false
        val integers = LongArray(model.numIntVars)
        for (id in integers.indices) {
            if (stop()) return false
            val value = center(id)
            if (value.den != BIG_ONE || !value.num.fitsLong()) return false
            integers[id] = value.num.toLongExact()
        }
        val rounded = Sample(checked.sample.bools, integers, DoubleArray(model.numRealVars))
        // With every discrete coordinate fixed, a zero continuous objective cannot repair this cutoff.
        return objective.evaluateExact(rounded) >= cutoff && !stop() && !funding.exhausted
    }

    override fun check(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl): ExactNeighborhoodResult =
        attempt(condition, cancellation).result

    fun attempt(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl): JointRepairAttempt {
        readyCenterStep = null
        val linked = linkedRegionActive && queryOriginalCondition === condition
        val beforeWork = funding.spent
        val beforeAllocation = funding.allocated
        val result = advanceAttempt(condition, cancellation)
        if (linked) {
            val work = "jointRepairLinkedRegionUseWork"
            val allocation = "jointRepairLinkedRegionUseAllocation"
            stages[work] = (stages[work] ?: 0L) + (funding.spent - beforeWork)
            stages[allocation] = (stages[allocation] ?: 0L) + (funding.allocated - beforeAllocation)
        }
        if (result.result != ExactNeighborhoodResult.Paused) {
            observation?.event(proposalSequence, observationQuery, "result", when (result.result) {
                is ExactNeighborhoodResult.Witness -> "checked-source-witness"
                ExactNeighborhoodResult.Refuted -> "regional-refutation"
                else -> "undecided-${result.reason}"
            })
            if (queryFreedIntegers > 2 && (result.result == ExactNeighborhoodResult.Refuted ||
                    result.result is ExactNeighborhoodResult.Witness)) {
                observe("jointRepairLargerNeighborhoodCompletions")
                if (result.result is ExactNeighborhoodResult.Witness) {
                    observe("jointRepairLargerNeighborhoodCheckedIncumbents")
                }
            }
            val enlarged = condition === enlargedTrialProposal
            if (enlarged && (result.result == ExactNeighborhoodResult.Refuted ||
                    result.result is ExactNeighborhoodResult.Witness)) observe("jointRepairEnlargedTrialCompletions")
            val continuing = enlargedTrialPending && !enlarged && !exhausted && !stop() &&
                when (val outcome = result.result) {
                    ExactNeighborhoodResult.Refuted -> true
                    is ExactNeighborhoodResult.Witness -> sameDiscreteCenter(outcome.sample).also {
                        enlargedTrialAfterWitness = it
                    }
                    else -> false
                }
            if (continuing) observe("jointRepairEnlargedTrialContinuations")
            else {
                enlargedTrialPending = false
                enlargedTrialAfterWitness = false
                enlargedTrialProposal = null
                checkedTrialCenter = null
            }
            incumbentTrialPending = continuing
        }
        return result
    }

    private fun sameDiscreteCenter(sample: Sample): Boolean {
        val center = checkedTrialCenter ?: return false
        budget.observe(boundCertification = 1L + model.numBoolVars + model.numIntVars)
        return !stop() && !funding.exhausted && sample.bools.contentEquals(center.bools) &&
            (0 until model.numIntVars).all { sample.exactIntValue(it) == center.exactIntValue(it) }
    }

    private fun advanceAttempt(condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl): JointRepairAttempt {
        check(!closed)
        if (stop() || exhausted) return stoppedAttempt()
        if (cancellation()) return JointRepairAttempt(ExactNeighborhoodResult.Paused)
        advanceRankedProbe(condition, cancellation)?.let { return it }
        if (pending != condition) {
            retire()
            val key = refutationKey(condition, cancellation)
            val reused = key != null && refutedConditions.any { it == key }
            if (stop() || exhausted) return stoppedAttempt()
            if (cancellation()) return JointRepairAttempt(ExactNeighborhoodResult.Paused)
            if (reused) {
                queryFreedIntegers = 0
                selection?.clearRefutation()
                observe("jointRepairRepeatedQueriesSkipped")
                observation?.event(proposalSequence, 0L, "reuse", "checked-regional-refutation")
                compare("reuse", "checked-refutation")
                return JointRepairAttempt(ExactNeighborhoodResult.Refuted, TerminationReason.SearchExhausted)
            }
            val captured = key ?: condition
            val bounds = queryCondition(captured, cancellation) ?: return if (cancellation() && !stop())
                JointRepairAttempt(ExactNeighborhoodResult.Paused) else stoppedAttempt()
            val pinnedIntegers = captured.lower.count { (id, value) ->
                id < model.numIntVars && captured.upper[id] == value
            }
            pending = captured
            if (onComparison != null || observation != null || openingReporter != null) conditionSequence++
            observationQuery = conditionSequence
            observation?.event(proposalSequence, observationQuery, "query", "opened")
            compare("query", "opened", cutoff = condition.cutoff)
            val querySource = source.atScope(source.scope.copy(condition = bounds))
            queryRefutationKey = key
            queryRefutationScope = querySource.scope
            querySawExternal = false
            queryOriginalCondition = condition
            val refutationGuidance = completion != null && anchor == null && preparedCenter == null &&
                condition.cutoff == null
            val seed = checkedProposal?.takeIf { it.condition === condition }?.sample
            query = LinearAuthorityInvocation(querySource,
                params.copy(sourceIncumbentCompletion = false, sourceRefutationCenterStep = false),
                external = {
                    (if (seed != null && query?.hasIncumbent != true) seed
                    else externalIncumbent() ?: seed ?: anchor).also { sample ->
                        if (sample != null) {
                            querySawExternal = true
                            refutedConditions.clear()
                        }
                    }
                }, state = state, borrowedAuthority = authority,
                boundOrdered = boundOrdered, guidance = true, funding = funding,
                onNumericalFeedback = if (refutationGuidance) { feedback ->
                    guideRefutation(captured, querySource, feedback)
                } else null,
                feedbackRequest = if (refutationGuidance) LinearAuthorityFeedbackRequest(refutation = true) else null,
                useSourceGap = false, guideIncumbent = seed != null,
                capacityBranchGuidance = guideCapacityClosures && seed != null,
                capacityBranchAllowNearOpen = true, capacitySupportSharing = repairGuidance,
                capacitySupportParent = source,
                captureCapacityExchange = guideCapacityClosures && seed != null && !linkedRegionAttempted,
                observeExternalIncumbents = observeExternalIncumbents)
            val freed = (sourceIntegers?.size ?: model.numIntVars) - pinnedIntegers
            queryFreedIntegers = freed
            if (condition === guidedProposal) observe("jointRepairSharedGuidanceQueries")
            stages["jointRepairMaxFreedIntegers"] = maxOf(stages["jointRepairMaxFreedIntegers"] ?: 0L, freed.toLong())
            if (condition === enlargedTrialProposal) observe("jointRepairEnlargedTrialStarts")
            observe("jointRepairCandidates")
        }
        val active = requireNotNull(query)
        val millis = cancellation.deadline()?.let { (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds }
            ?.coerceIn(1, QUERY_SLICE_MILLIS) ?: QUERY_SLICE_MILLIS
        val opening = capturedOpening.takeIf { linkedRegionActive }
        val openingWork = if (opening == null) 0L else funding.spent
        val openingAllocation = if (opening == null) 0L else funding.allocated
        val openingMark = opening?.let { TimeSource.Monotonic.markNow() }
        val result = active.runSlice(ExecutionControl.Never, millis, QUERY_SLICE_WORK) { _, _ -> }
        if (opening != null) {
            opening.record(funding.spent - openingWork, funding.allocated - openingAllocation,
                requireNotNull(openingMark).elapsedNow().inWholeNanoseconds, result?.reason?.name)
        }
        val snapshot = result ?: active.snapshot(TerminationReason.BudgetExhausted)
        val wideBound = snapshot.bound.takeUnless { linkedRegionActive }
        val imported = completion != null && active.incumbentIsImported
        if (imported && snapshot.incumbent != null) observe("jointRepairImportedPointWithheld")
        if (result == null && imported && !linkedRegionAttempted) {
            val exchange = active.paidCapacityExchange
            val second = active.secondPaidCapacityExchange
            if (exchange != null && second != null && exchange.incumbent === snapshot.incumbent &&
                checkedProposal?.sample === exchange.incumbent &&
                snapshot.value != null && openLinkedRegion(condition, exchange, second, snapshot.value, cancellation)
            ) return JointRepairAttempt(ExactNeighborhoodResult.Paused, feasiblePoint = exchange.incumbent)
        }
        val sample = snapshot.incumbent?.takeUnless { imported || it === publishedQueryIncumbent }?.takeIf {
            condition.cutoff == null || requireNotNull(objective).evaluateExact(it) < condition.cutoff
        }
        if (sample != null) {
            val evidence = SourceEvidence(source.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
            // Full-source point verification has no retained cursor across slice boundaries.
            val verification = stop or (publicationLifetime ?: cancellation)
            val mark = TimeSource.Monotonic.markNow()
            observe("jointRepairPublicationChecks")
            val checked = SourceEvidenceVerifier(source.withLinearAuthority()).verify(evidence, verification)
            var originalChecked = true
            if (checked == SourceEvidenceCheck.Checked && incumbentCompletionCheck != null) {
                val checking = publicationChecking(verification)
                observe("jointRepairOriginalPublicationChecks")
                val value = objective?.evaluateExact(sample)
                originalChecked = value != null && incumbentCompletionCheck.invoke(sample, value, checking)
                if (checking()) {
                    originalChecked = false
                    observe("jointRepairOriginalPublicationUnavailable")
                } else observe(if (originalChecked) "jointRepairOriginalPublicationChecked"
                else "jointRepairOriginalPublicationRejected")
            }
            observation?.event(proposalSequence, observationQuery, "publication", when {
                checked != SourceEvidenceCheck.Checked -> "source-unchecked"
                !originalChecked -> "original-unchecked"
                else -> "checked"
            })
            stages["jointRepairPublicationNs"] = (stages["jointRepairPublicationNs"] ?: 0L) +
                mark.elapsedNow().inWholeNanoseconds
            if (publicationLifetime == null && cancellation() && !stop()) {
                observe("jointRepairPublicationPauses")
                return JointRepairAttempt(ExactNeighborhoodResult.Paused, feasiblePoint = sample,
                    bound = wideBound)
            }
            val accepted = checked == SourceEvidenceCheck.Checked && originalChecked
            if (accepted) {
                compare("discovery", "checked", cutoff = condition.cutoff, candidate = comparisonValue(sample))
                if (linkedRegionActive) observe("jointRepairLinkedRegionChecked")
            }
            val liveRelaxation = result == null && condition === relaxationProposal
            if (accepted && liveRelaxation && !stop() && !exhausted) {
                retainedProposal = condition
                publishedQueryIncumbent = sample
                observe("jointRepairRetainedQueryIncumbents")
            } else retire()
            if (accepted) {
                anchor = sample
                selection?.clearRefutation()
                refutedConditions.clear()
                observe("jointRepairCheckedIncumbents")
                return JointRepairAttempt(ExactNeighborhoodResult.Witness(sample),
                    feasiblePoint = sample, bound = wideBound)
            }
            return JointRepairAttempt(ExactNeighborhoodResult.Undecided, when {
                params.timeout() -> TerminationReason.Timeout
                stop() -> TerminationReason.Cancelled
                else -> TerminationReason.Unsupported
            },
                bound = wideBound)
        }
        if (condition.cutoff != null) {
            val bound = ((snapshot.bound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
            val minimized = if (source.scope.objective?.sense == ObjectiveSense.MAXIMIZE) bound?.negated() else bound
            if (minimized != null && minimized >= condition.cutoff) {
                observe("jointRepairCutoffClosures")
                val outcome = if (linkedRegionActive) {
                    observe("jointRepairLinkedRegionClosed")
                    ExactNeighborhoodResult.Undecided
                } else ExactNeighborhoodResult.Refuted
                retire()
                return JointRepairAttempt(outcome, TerminationReason.SearchExhausted,
                    snapshot.incumbent, wideBound)
            }
        }
        if (result == null) {
            observe("jointRepairPauses")
            return JointRepairAttempt(ExactNeighborhoodResult.Paused, feasiblePoint = snapshot.incumbent,
                bound = wideBound)
        }
        if (linkedRegionActive && result.terminal?.claim == SourceClaim.Refutation) {
            observe("jointRepairLinkedRegionClosed")
        }
        val refuted = !linkedRegionActive && result.terminal?.claim == SourceClaim.Refutation
        val completedKey = queryRefutationKey.takeIf {
            refuted && !querySawExternal &&
                result.terminal?.scope == queryRefutationScope
        }
        val completedStep = queryCenterStep.takeIf {
            refuted && !querySawExternal &&
                result.terminal?.scope == queryRefutationScope && anchor == null && preparedCenter == null
        }
        retire()
        if (completedKey != null) rememberRefutation(completedKey, cancellation)
        readyCenterStep = completedStep
        return JointRepairAttempt(
            if (refuted) ExactNeighborhoodResult.Refuted
            else ExactNeighborhoodResult.Undecided,
            if (result.terminal?.claim is SourceClaim.Ray) TerminationReason.Unsupported else result.reason,
            result.incumbent, wideBound)
    }

    private fun advanceRankedProbe(
        condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl,
    ): JointRepairAttempt? {
        if (!guideCapacityClosures) return null
        val checked = checkedProposal?.takeIf { it.condition === condition } ?: return null
        val cutoff = condition.cutoff ?: return null
        val objective = objective ?: return null
        val originalCheck = incumbentCompletionCheck ?: return null
        val token = stop or cancellation
        if (!rankedProbeAttempted && sourceIntegers == null && model.numBoolVars == 0) {
            val supports = repairGuidance?.findCapacity(source) ?: return null
            rankedProbeAttempted = true
            val bounds = model.intBounds
            if ((0 until model.numIntVars).any {
                    !bounds.hasLower(it) || !bounds.hasUpper(it) || bounds.lower(it) < 0 || bounds.upper(it) > 1
                }
            ) return null
            observe("jointRepairRankedPoseAttempts")
            val beforeWork = funding.spent
            val beforeAllocation = funding.allocated
            val plan = JointCapacityPoseRank.prepare(source, checked.sample, supports, budget, token, currentGrant = true)
            stages["jointRepairRankedPoseSetupWork"] = funding.spent - beforeWork
            stages["jointRepairRankedPoseSetupAllocation"] = funding.allocated - beforeAllocation
            if (plan != null) {
                rankedProbe = LiveJointCapacityProbe(condition, plan, budget, guidancePolicy)
                linkedRegionAttempted = true
                observe("jointRepairRankedPoseOpened")
            }
        }
        val probe = rankedProbe?.takeIf { it.condition === condition } ?: return null
        val beforeWork = funding.spent
        val beforeAllocation = funding.allocated
        val sample = probe.advance(token, stop)
        val value = sample?.let(objective::evaluateExact)
        val accepted = sample != null && value != null && value < cutoff && run {
            val verification = stop or (publicationLifetime ?: cancellation)
            val evidence = SourceEvidence(source.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness)
            SourceEvidenceVerifier(source.withLinearAuthority()).verify(evidence, verification) ==
                SourceEvidenceCheck.Checked && originalCheck(sample, value, publicationChecking(verification))
        }
        val work = "jointRepairRankedPoseUseWork"
        val allocation = "jointRepairRankedPoseUseAllocation"
        stages[work] = (stages[work] ?: 0L) + (funding.spent - beforeWork)
        stages[allocation] = (stages[allocation] ?: 0L) + (funding.allocated - beforeAllocation)
        stages["jointRepairRankedPoseVisited"] = probe.posesVisited.toLong()
        stages["jointRepairRankedPoseUnresolved"] = probe.unresolved.toLong()
        stages["jointRepairRankedPosePaused"] = probe.paused.toLong()
        if (accepted) {
            val acceptedSample = requireNotNull(sample)
            compare("discovery", "checked-ranked-pose", cutoff = cutoff, candidate = comparisonValue(acceptedSample))
            observe("jointRepairRankedPoseChecked")
            observe("jointRepairCheckedIncumbents")
            retire()
            anchor = acceptedSample
            selection?.clearRefutation()
            refutedConditions.clear()
            return JointRepairAttempt(ExactNeighborhoodResult.Witness(acceptedSample), feasiblePoint = acceptedSample)
        }
        if (!probe.isDone) return JointRepairAttempt(ExactNeighborhoodResult.Paused, feasiblePoint = checked.sample)
        closeRankedProbe()
        return null
    }

    private fun openLinkedRegion(
        wide: ExactNeighborhoodCondition,
        exchange: PaidCapacityExchange,
        second: PaidCapacityExchange,
        centerValue: BigFraction,
        cancellation: ExecutionControl,
    ): Boolean {
        linkedRegionAttempted = true
        observe("jointRepairLinkedRegionProposalAttempts")
        val supports = repairGuidance?.findCapacity(source) ?: return false
        val columns = model.numIntVars
        val scanWork = 1L + 24L * columns
        val scanBytes = 512L + 192L * columns
        if (wide.cutoff == null || stop() || cancellation() || funding.availableWork <= scanWork ||
            funding.remainingAllocation <= scanBytes
        ) return false
        budget.observe(preparation = scanWork)
        funding.charge(0L, scanBytes)
        stages["jointRepairLinkedRegionProposalWork"] = scanWork
        stages["jointRepairLinkedRegionProposalAllocation"] = scanBytes
        val center = exchange.incumbent
        val roots = listOf(exchange.closing, exchange.opening, second.closing, second.opening)
        val free = roots.toMutableSet()
        for (root in roots) {
            while (free.size < MAX_LINKED_REGION_INTEGERS && !stop() && !cancellation()) {
                val linked = supports.firstLinkedCapacity(root) { id ->
                    id !in free && if (center.exactIntValue(id) == BIG_ONE) {
                        wide.lower[id]?.let { it <= BigFraction.ZERO } != false
                    } else {
                        wide.upper[id]?.let { it >= BigFraction.ONE } != false
                    }
                } ?: break
                free.add(linked)
            }
        }
        if (columns - wide.lower.count { (id, value) -> id < columns && wide.upper[id] == value } <= free.size ||
            stop() || cancellation()
        ) return false
        val lower = wide.lower.toMutableMap()
        val upper = wide.upper.toMutableMap()
        for (id in 0 until columns) {
            if (stop() || cancellation()) return false
            if (id in free) continue
            val value = BigFraction.of(center.exactIntValue(id), BIG_ONE)
            lower[id] = value
            upper[id] = value
        }
        val narrower = wide.copy(lower = lower, upper = upper)
        val previousWork = funding.spent
        val previousAllocation = funding.allocated
        val bounds = queryCondition(narrower, cancellation, required = false)
        stages["jointRepairLinkedRegionSetupWork"] = funding.spent - previousWork
        stages["jointRepairLinkedRegionSetupAllocation"] = funding.allocated - previousAllocation
        if (bounds == null) return false
        retire()
        pending = wide
        queryOriginalCondition = wide
        queryFreedIntegers = free.size
        linkedRegionActive = true
        val querySource = source.atScope(source.scope.copy(condition = bounds))
        query = LinearAuthorityInvocation(querySource,
            params.copy(sourceIncumbentCompletion = false, sourceRefutationCenterStep = false),
            external = { center }, state = state, borrowedAuthority = authority,
            boundOrdered = boundOrdered, guidance = true, funding = funding, useSourceGap = false,
            guideIncumbent = true, capacityBranchGuidance = guideCapacityClosures,
            capacityBranchAllowNearOpen = true, capacitySupportSharing = repairGuidance,
            capacitySupportParent = source, observeExternalIncumbents = observeExternalIncumbents)
        observe("jointRepairLinkedRegionOpened")
        observe("jointRepairLinkedRegionPair_${exchange.closing}_${exchange.opening}")
        observe("jointRepairLinkedRegionPair_${second.closing}_${second.opening}")
        stages["jointRepairLinkedRegionFreedIntegers"] = free.size.toLong()
        val report = openingReporter
        val checker = incumbentCompletionCheck
        val objective = objective
        if (report != null && checker != null && objective != null && funding.availableWork > 256 &&
            funding.remainingAllocation > 4096 && !stop() && !cancellation()
        ) {
            budget.observe(preparation = 256L)
            funding.charge(0L, 4096L)
            val now = TimeSource.Monotonic.markNow()
            val opening = JointLinkedOpening(wide, narrower, querySource, free.toList(), listOf(exchange, second),
                center, centerValue, funding.availableWork, funding.remainingWork,
                funding.remainingAllocation, (params.sourceLpOperations - budget.operations).coerceAtLeast(0),
                cancellation.deadline()?.let { (it - now).inWholeNanoseconds },
                stop.deadline()?.let { (it - now).inWholeNanoseconds }, source, objective, params, guidancePolicy,
                boundOrdered, supports, checker)
            capturedOpening = opening
            report(JointRepairObservation(proposalSequence, observationQuery, "linked-opening", "checked",
                linkedOpening = opening))
        }
        return true
    }

    private fun stoppedAttempt() = JointRepairAttempt(ExactNeighborhoodResult.Undecided, when {
        params.timeout() -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    })

    private fun queryCondition(condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl, required: Boolean = true): SourceCondition? {
        val original = source.scope.condition
        val entries = 1L + original.coordinateRestrictionCount + condition.bools.size +
            condition.lower.size + condition.upper.size
        val work = 16L * entries
        val bytes = 256L * entries
        if (stop() || cancellation()) return null
        if ((if (required) funding.remainingWork else funding.availableWork) <= work ||
            funding.remainingAllocation <= bytes
        ) {
            if (required) declined = true
            return null
        }
        budget.observe(preparation = work)
        funding.charge(0L, bytes)
        val bools = original.bools.toMutableMap()
        val lower = original.lower.toMutableMap()
        val upper = original.upper.toMutableMap()
        for ((id, value) in condition.bools) {
            if (stop() || cancellation()) return null
            bools[id] = value
        }
        for ((isUpper, entries) in listOf(false to condition.lower, true to condition.upper)) {
            val target = if (isUpper) upper else lower
            for ((id, value) in entries) {
                if (stop() || cancellation()) return null
                val coordinate = if (id < model.numIntVars) SourceCoordinate(SourceCoordinate.Kind.Integer, id)
                else SourceCoordinate(SourceCoordinate.Kind.Real, id - model.numIntVars)
                val before = target[coordinate]
                target[coordinate] = if (before == null || (if (isUpper) value < before else value > before))
                    value else before
            }
        }
        val result = original.copy(bools, lower, upper)
        return result.takeUnless { stop() || cancellation() || funding.exhausted }
    }

    private fun refutationKey(condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl): ExactNeighborhoodCondition? {
        if (anchor != null || preparedCenter != null || condition.cutoff != null) return null
        val entries = condition.bools.size.toLong() + condition.lower.size + condition.upper.size
        if (entries > MAX_REFUTATION_ENTRIES || stop() || cancellation()) return null
        // Metadata work spends the owner ledger without renewing a numerical query grant.
        val scan = 1L + entries
        if (funding.remainingWork <= scan || funding.remainingAllocation <= 64L) return null
        budget.observe(preparation = scan)
        funding.charge(0L, 64L)
        var work = 1L + 16L * entries
        var bytes = 256L + 64L * entries
        for (values in listOf(condition.lower, condition.upper)) {
            for (value in values.values) {
                if (stop() || cancellation() || funding.exhausted) return null
                val bits = value.num.magnitudeBitLength().toLong() + value.den.magnitudeBitLength()
                if (bits > MAX_REFUTATION_SCALAR_BITS) return null
                work += MAX_REFUTED_CONDITIONS * (1L + bits * bits / 64L)
                bytes += 64L + (bits + 7L) / 8L
                if (work >= funding.remainingWork || bytes >= funding.remainingAllocation ||
                    bytes > MAX_REFUTATION_BYTES) return null
            }
        }
        if (work >= funding.remainingWork || bytes >= funding.remainingAllocation ||
            bytes > MAX_REFUTATION_BYTES) return null
        budget.observe(preparation = work)
        funding.charge(0L, bytes)
        if (stop() || cancellation() || funding.exhausted) return null
        return condition.copy(bools = condition.bools.toMap(), lower = condition.lower.toMap(),
            upper = condition.upper.toMap())
    }

    private fun rememberRefutation(key: ExactNeighborhoodCondition, cancellation: ExecutionControl) {
        if (stop() || cancellation() || anchor != null || preparedCenter != null ||
            funding.remainingWork <= 1L || funding.remainingAllocation <= 64L) return
        budget.observe(preparation = 1L)
        funding.charge(0L, 64L)
        if (stop() || cancellation() || funding.exhausted) return
        if (refutedConditions.size == MAX_REFUTED_CONDITIONS) refutedConditions.removeFirst()
        refutedConditions.addLast(key)
    }

    private fun guideRefutation(condition: ExactNeighborhoodCondition, querySource: SourceProofContext,
        feedback: SourceNumericalFeedbackResult) {
        observe("jointRepairRefutationFeedbackObserved")
        if (feedback !is SourceNumericalFeedbackResult.Available) {
            observe("jointRepairRefutationFeedbackUnavailable")
            observation?.event(proposalSequence, observationQuery, "feedback", "unavailable")
            return
        }
        if (!feedback.compatible(querySource, null)) {
            observe("jointRepairRefutationScopeIncompatible")
            observation?.event(proposalSequence, observationQuery, "feedback", "incompatible-scope")
            return
        }
        if (feedback.query.refutation == null) {
            observe("jointRepairRefutationClaimMissing")
            observation?.event(proposalSequence, observationQuery, "feedback", "missing-refutation")
            return
        }
        when (val support = sourceNumericalRefutationSupport(feedback, funding, stop)) {
            is SourceNumericalSupportResult.Available -> {
                observe("jointRepairRefutationSupportAvailable")
                val selector = selection
                val disposition = when {
                    selector == null -> "jointRepairRefutationSelectorMissing"
                    selector.guideRefutation(support.assumptions, condition, budget, stop) ->
                        "jointRepairRefutationGuidance"
                    else -> "jointRepairRefutationSeedDeclined"
                }
                observe(disposition)
                if (queryCenterStep == null && centerProgress != null && !proposalHasCheckedCenter) {
                    queryOriginalCondition?.let { original ->
                        queryCenterStep = centerProgress.suggest(support.assumptions, condition, original)
                        if (queryCenterStep != null) observe("jointRepairAdvisoryCenterProposals")
                    }
                }
                observation?.feedback(proposalSequence, observationQuery, disposition, support.assumptions,
                    condition, model.numIntVars)
            }
            is SourceNumericalSupportResult.Unavailable -> {
                observe("jointRepairRefutationSupport${support.reason}")
                observation?.event(proposalSequence, observationQuery, "feedback",
                    "support-${support.reason}-${support.limitStage}")
                support.limitStage?.let { observe("jointRepairRefutationSupportLimit$it") }
                if (support.reason == SourceNumericalSupportResult.Reason.Funding) {
                    observe(if (funding.exhausted) "jointRepairRefutationOwnerExhausted"
                    else "jointRepairRefutationGrantPaused")
                }
            }
        }
    }

    private fun reviseRefutedCenter(centers: MutableList<BigFraction>, bools: BooleanArray,
        condition: ExactNeighborhoodCondition, cancellation: ExecutionControl) {
        val step = readyCenterStep
        readyCenterStep = null
        if (step == null || anchor != null || preparedCenter != null || completion == null ||
            proposalHasCheckedCenter) return
        if (centerProgress?.apply(step, centers, bools, condition, cancellation) != true) {
            observe("jointRepairAdvisoryCenterDeclined")
            return
        }
        selection?.clearRefutation()
        observe("jointRepairAdvisoryCenterMoves")
        observation?.event(proposalSequence, observationQuery, "center", "advisory-step")
    }

    private fun retire() {
        closeRankedProbe()
        val observations = queryObservations(authority.cutObservations().keys)
        for ((key, value) in observations) stages[key] = combine(key, stages[key] ?: 0, value)
        val active = query
        query = null
        pending = null
        queryRefutationKey = null
        queryRefutationScope = null
        queryOriginalCondition = null
        linkedRegionActive = false
        queryCenterStep = null
        querySawExternal = false
        retainedProposal = null
        publishedQueryIncumbent = null
        active?.close()
    }

    private fun closeRankedProbe() {
        val probe = rankedProbe
        rankedProbe = null
        probe?.close()
    }

    private fun publicationChecking(cancellation: ExecutionControl): ExecutionControl = object : ExecutionControl() {
        private val meter = WorkMeter { units -> budget.observe(boundCertification = units) }
        override fun isCancelled(): Boolean {
            charge(1L)
            // Atomic publication spends the containing funding after the query's slice grant ends.
            return closed || cancellation() || funding.exhausted
        }
        override fun deadline() = cancellation.deadline()
        override val accounting: WorkMeter get() = meter
    }

    override fun close() {
        if (closed) return
        closed = true
        incumbentTrialPending = false
        enlargedTrialPending = false
        enlargedTrialAfterWitness = false
        enlargedTrialProposal = null
        checkedTrialCenter = null
        checkedProposal = null
        relaxationProposal = null
        bootstrapHint = null
        guidedProposal = null
        readyCenterStep = null
        selection?.clearRefutation()
        refutedConditions.clear()
        queryFreedIntegers = 0
        val resources = SearchInvocationResources()
        resources.own(authority)
        completion?.let(resources::own)
        resources.own(AutoCloseable { retire() })
        resources.close()
    }
}

private const val MAX_LINKED_REGION_INTEGERS = 8

private const val QUERY_SLICE_MILLIS = 10L
private const val QUERY_SLICE_WORK = 64L
private const val MAX_REFUTED_CONDITIONS = 4
private const val MAX_REFUTATION_ENTRIES = 4096
private const val MAX_REFUTATION_SCALAR_BITS = 4096
private const val MAX_REFUTATION_BYTES = 1_048_576L
