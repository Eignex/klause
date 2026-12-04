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
import com.eignex.klause.solver.evidence.checkWitness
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
    val seedVersion: Long? = null,
)

internal class JointLinearRepair(
    private val model: Problem,
    private val source: SourceProofContext,
    private val objective: LinearObjective?,
    private val params: TheoryParams,
    private val guidancePolicy: SparseSourceLpPolicy = SparseSourceLpPolicy(),
    private val boundOrdered: Boolean = false,
    private val external: () -> Sample? = { null },
    private val externalVersion: () -> Long = { 0L },
    private val externalCutoff: (() -> BigFraction?)? = null,
    private val publicationLifetime: ExecutionControl? = null,
    sourceIntegers: IntArray? = null,
    private val onIncumbentImport: (() -> Unit)? = null,
    private val onIncumbentUse: (() -> Unit)? = null,
    private val onReceivingOfferUsed: ((Long) -> Unit)? = null,
    private val observeExternalIncumbents: Boolean = false,
    sharedCompletions: LinearIncumbentSharing? = null,
    private val incumbentCompletionCheck: ((Sample, BigFraction, ExecutionControl) -> Boolean)? = null,
    private val automaticIncumbentCheck: ((Sample, BigFraction, ExecutionControl) -> Boolean)? = null,
    private val onComparison: ((JointRepairComparison) -> Unit)? = null,
    private val repairGuidance: LinearRepairGuidance? = null,
    private val ownsRepairGuidance: Boolean = false,
    onObservation: ((JointRepairObservation) -> Unit)? = null,
) : ExactNeighborhoodCompletion, AutoCloseable {
    private class CheckedCenter(val sample: Sample, val value: BigFraction?)
    private class CheckedProposal(val condition: ExactNeighborhoodCondition, val sample: Sample)
    private class ReceivingOffer(val receipt: LinearIncumbentCompletion.CheckedOffer, val value: BigFraction,
        val version: Long) {
        val sample: Sample get() = receipt.sample
        var windows = 0
        var search: JointMixedResidual.ReceivingSearch? = null
    }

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
    private val observation = onObservation?.let { JointRepairObservationCapture(budget, stop, it) }
    private var proposalSequence = 0L
    private var observationQuery = 0L
    private var observedOperator = 0
    private var observedSchedulingRound = 0L
    private var observedRoots: List<Int> = emptyList()
    private val completion = if (params.sourceIncumbentCompletion)
        LinearIncumbentCompletion(budget, incumbentCompletionCheck, sharedCompletions,
            observe = ::observeCompletion) else null
    private val automaticMixedResidual = automaticIncumbentCheck != null && !params.sourceIncumbentCompletion
    private var automaticCompletion: LinearIncumbentCompletion? = null
    private var automaticProjection: JointMixedResidual? = null
    private var automaticProjectionFinished = false
    private var automaticOfferedSample: Sample? = null
    private var automaticOfferedVersion = 0L
    private var automaticOfferedRaw: BigFraction? = null
    private var automaticDeclinedVersion = 0L
    private var reconstructedOffer: Pair<Sample, Sample>? = null
    private var lastCheckedTargetVersion = 0L
    private var comparisonCount = 0
    private var conditionSequence = 0L
    private var importedCenter: Sample? = null
    private var preparedCenter: CheckedCenter? = null
    private var checkedProposal: CheckedProposal? = null
    private var rankedProbe: LiveJointCapacityProbe? = null
    private var rankedProbeAttempted = false
    private var mixedResidualEnabled = false
    private var mixedResidualAttempted = false
    private var mixedStructuralAttempted = false
    private var receivingOffer: ReceivingOffer? = null
    private var receivingReceipt: LinearIncumbentCompletion.CheckedOffer? = null
    private var receivingCutoff: BigFraction? = null
    private var receivingVersion = 0L
    private var receivingSliceAllowance: (() -> Long)? = null
    private var receivingShape: Boolean? = null
    private var relaxationProposal: ExactNeighborhoodCondition? = null
    private var retainedProposal: ExactNeighborhoodCondition? = null
    private var retainedMixedCutoff: BigFraction? = null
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
        completed: BigFraction? = null, cutoff: BigFraction? = null, candidate: BigFraction? = null,
        seedVersion: Long? = null) {
        if (onComparison == null || comparisonCount >= 64 || stop() || funding.exhausted) return
        comparisonCount++
        onComparison.invoke(JointRepairComparison(if (pending == null) 0L else conditionSequence,
            phase, raw, completed, cutoff, candidate, disposition, seedVersion))
    }

    private fun externalIncumbent(cutoff: BigFraction? = pending?.cutoff, allowEqual: Boolean = false,
        receiving: Boolean = false): Sample? {
        val offered = external() ?: return null
        val version = if (receiving) externalVersion() else 0L
        val raw = if (completion != null && offered.exactReals != null && cutoff != null)
            objectiveValue(offered) else comparisonValue(offered)
        if (automaticMixedResidual && version > automaticOfferedVersion && query?.canPayReceivingReceipt() == true) {
            automaticOfferedSample = offered
            automaticOfferedVersion = version
            automaticOfferedRaw = raw
        }
        val declined = cutoff != null && raw != null && (if (allowEqual) raw > cutoff else raw >= cutoff)
        if (completion != null && offered.exactReals != null && declined) {
            compare("external", "not-improving", raw = raw, cutoff = cutoff)
            return null
        }
        val completed = when {
            completion == null -> offered
            receiving && cutoff != null && receivingSliceAllowance != null ->
                completion.completeForReceiving(source, offered, stop,
                    {
                        receivingWindowOpen() && query?.canPayReceivingReceipt() == true &&
                            (receivingSliceAllowance?.invoke() ?: 0L) > 0L
                    }) {
                    receivingReceipt = it
                    receivingCutoff = cutoff
                    receivingVersion = version
                }
            else -> completion.complete(source, offered, stop)
        }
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
        val fundedMixedRepair = mixedResidualEnabled || automaticMixedResidual
        return ExactNeighborhood(
            model.numBoolVars, List(model.numIntVars + model.numRealVars) { BigFraction.ZERO }, this, objective,
            coordinateValues = { sample ->
                List(model.numIntVars) { BigFraction.of(sample.exactIntValue(it), BIG_ONE) } +
                    sample.exactReals.orEmpty()
            }, adaptive = adaptive, seed = seed, nodeBudget = params.nodeBudget?.allowance,
            maximumMoves = params.maxFlips, maximumInstructions = params.maxInstructions ?: Long.MAX_VALUE,
            maximumImprovementMoves = if (adaptive) params.alnsIterations.toLong() else null,
            nativeWork = { work }, completionStats = { stats }, onClose = ::close,
            completeWithinWork = if (fundedMixedRepair) { condition, cancellation, allowance ->
                attempt(condition, cancellation, allowance).result
            } else null,
            prepareBooleanCenter = { prepare(it, bootstrap = !adaptive) }, rootCoordinateValue = ::center,
            rootCoordinateCount = model.numIntVars,
            completionExhausted = { exhausted },
            centerPreparationPending = { rootPreparationPending },
            continuePausedCompletion = {
                val proposal = checkedProposal
                val carries = proposal != null && (proposal.condition === rankedProbe?.condition ||
                    (proposal.condition === queryOriginalCondition && query?.hasIncumbent == true))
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
                retireSupersededMixedQuery()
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

    fun attempt(condition: ExactNeighborhoodCondition, cancellation: ExecutionControl,
        receivingAllowance: (() -> Long)? = null): JointRepairAttempt {
        readyCenterStep = null
        val result = advanceAttempt(condition, cancellation, receivingAllowance)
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
        cancellation: ExecutionControl, receivingAllowance: (() -> Long)?): JointRepairAttempt {
        check(!closed)
        if (stop() || exhausted) return stoppedAttempt()
        if (cancellation()) return JointRepairAttempt(ExactNeighborhoodResult.Paused)
        if (retireSupersededMixedQuery()) return JointRepairAttempt(ExactNeighborhoodResult.Undecided)
        advanceRankedProbe(condition, cancellation)?.let { return it }
        advanceMixedResidual(condition, cancellation)?.let { return it }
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
            if (onComparison != null || observation != null) conditionSequence++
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
                    else externalIncumbent(receiving = true) ?: seed ?: anchor).also { sample ->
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
                observeExternalIncumbents = observeExternalIncumbents)
            val freed = (sourceIntegers?.size ?: model.numIntVars) - pinnedIntegers
            queryFreedIntegers = freed
            if (condition === guidedProposal) observe("jointRepairSharedGuidanceQueries")
            stages["jointRepairMaxFreedIntegers"] = maxOf(stages["jointRepairMaxFreedIntegers"] ?: 0L, freed.toLong())
            if (condition === enlargedTrialProposal) observe("jointRepairEnlargedTrialStarts")
            observe("jointRepairCandidates")
        }
        val active = requireNotNull(query)
        if (retainedMixedCutoff != null) observe("jointRepairLateMixedRetainedQueryResumes")
        val millis = cancellation.deadline()?.let { (it - TimeSource.Monotonic.markNow()).inWholeMilliseconds }
            ?.coerceIn(1, QUERY_SLICE_MILLIS) ?: QUERY_SLICE_MILLIS
        receivingSliceAllowance = receivingAllowance.takeIf { mixedResidualEnabled }
        val result = try {
            active.runSlice(ExecutionControl.Never, millis, QUERY_SLICE_WORK) { _, _ -> }
        } finally {
            receivingSliceAllowance = null
        }
        val snapshot = result ?: active.snapshot(TerminationReason.BudgetExhausted)
        val imported = completion != null && active.incumbentIsImported
        if (imported && snapshot.incumbent != null) observe("jointRepairImportedPointWithheld")
        val receivingTarget = retainedMixedCutoff ?: condition.cutoff
        val sample = snapshot.incumbent?.takeUnless { imported || it === publishedQueryIncumbent }?.takeIf {
            receivingTarget == null || requireNotNull(objective).evaluateExact(it) < receivingTarget
        }
        if (automaticMixedResidual && receivingAllowance != null) {
            prepareAutomaticReceiving(receivingTarget, cancellation, receivingAllowance())
        }
        val received = receivingAllowance?.let { advanceReceivingOffer(cancellation, it()) }
        if (received != null && !stop() && !(publicationLifetime ?: cancellation)()) {
            val candidate = requireNotNull(received.sample)
            val value = requireNotNull(received.value)
            val improvesRetained = retainedMixedCutoff?.let { value < it } ?: true
            if (improvesRetained && (sample == null || value < requireNotNull(objective).evaluateExact(sample))) {
                val retained = result == null && automaticMixedResidual && retainedMixedCutoff == null &&
                    retainCompatibleMixedQuery(condition, candidate, value, cancellation,
                        receivingAllowance?.invoke() ?: 0L)
                if (stop() || (publicationLifetime ?: cancellation)()) {
                    retire()
                    val reason = if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled
                    return JointRepairAttempt(ExactNeighborhoodResult.Undecided, reason)
                }
                observe("jointRepairLateMixedPublished")
                observe("jointRepairCheckedIncumbents")
                compare("discovery", "checked-late-mixed", cutoff = receivingOffer?.value, candidate = value,
                    seedVersion = receivingOffer?.version)
                if (retained) {
                    observe("jointRepairLateMixedRetainedQueries")
                    clearReceivingProgress()
                } else retire()
                anchor = candidate
                selection?.clearRefutation()
                refutedConditions.clear()
                return JointRepairAttempt(ExactNeighborhoodResult.Witness(candidate), feasiblePoint = candidate)
            }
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
                    bound = snapshot.bound)
            }
            val accepted = checked == SourceEvidenceCheck.Checked && originalChecked
            if (accepted) {
                compare("discovery", "checked", cutoff = condition.cutoff, candidate = comparisonValue(sample))
            }
            val liveRelaxation = result == null && condition === relaxationProposal
            if (accepted && liveRelaxation && !stop() && !exhausted) {
                retainedProposal = condition
                publishedQueryIncumbent = sample
                if (retainedMixedCutoff != null) {
                    retainedMixedCutoff = requireNotNull(objective).evaluateExact(sample)
                }
                observe("jointRepairRetainedQueryIncumbents")
            } else retire()
            if (accepted) {
                anchor = sample
                selection?.clearRefutation()
                refutedConditions.clear()
                observe("jointRepairCheckedIncumbents")
                return JointRepairAttempt(ExactNeighborhoodResult.Witness(sample),
                    feasiblePoint = sample, bound = snapshot.bound)
            }
            return JointRepairAttempt(ExactNeighborhoodResult.Undecided, when {
                params.timeout() -> TerminationReason.Timeout
                stop() -> TerminationReason.Cancelled
                else -> TerminationReason.Unsupported
            },
                bound = snapshot.bound)
        }
        if (condition.cutoff != null) {
            val bound = ((snapshot.bound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
            val minimized = if (source.scope.objective?.sense == ObjectiveSense.MAXIMIZE) bound?.negated() else bound
            if (minimized != null && minimized >= condition.cutoff) {
                observe("jointRepairCutoffClosures")
                retire()
                return JointRepairAttempt(ExactNeighborhoodResult.Refuted, TerminationReason.SearchExhausted,
                    snapshot.incumbent, snapshot.bound)
            }
        }
        if (result == null) {
            observe("jointRepairPauses")
            return JointRepairAttempt(ExactNeighborhoodResult.Paused, feasiblePoint = snapshot.incumbent,
                bound = snapshot.bound)
        }
        val refuted = result.terminal?.claim == SourceClaim.Refutation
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
            result.incumbent, result.bound)
    }

    private fun stoppedAttempt() = JointRepairAttempt(ExactNeighborhoodResult.Undecided, when {
        params.timeout() -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    })

    private fun queryCondition(condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl): SourceCondition? {
        val original = source.scope.condition
        val entries = 1L + original.coordinateRestrictionCount + condition.bools.size +
            condition.lower.size + condition.upper.size
        val work = 16L * entries
        val bytes = 256L * entries
        if (stop() || cancellation()) return null
        if (funding.remainingWork <= work || funding.remainingAllocation <= bytes) {
            declined = true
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

    fun enableMixedResidual() {
        mixedResidualEnabled = true
    }

    private fun receivingWindowOpen(): Boolean =
        receivingShape != false && sourceIntegers == null && !stop() && !funding.paused

    private fun observeCompletion(stage: String, count: Long) {
        val key = "jointRepairExternalCompletion$stage"
        stages[key] = combine(key, stages[key] ?: 0L, count)
    }

    private fun prepareAutomaticProjection(token: ExecutionControl) {
        val originalCheck = automaticIncumbentCheck ?: return
        if (automaticProjectionFinished || token() || funding.availableWork <= 8L) return
        val before = funding.spent
        val bytes = funding.allocated
        try {
            budget.observe(preparation = 8L)
            if (!JointMixedResidual.hasRequiredShape(source, model.numIntVars, model.numRealVars, model.numBoolVars)) {
                automaticProjectionFinished = true
                return
            }
            val afterShape = funding.spent
            val projection = JointMixedResidual.prepare(source, model.numIntVars, model.numRealVars, model.numBoolVars,
                budget, token)
            automaticProjectionFinished = projection != null || funding.spent > afterShape
            if (projection != null && !token() && !funding.exhausted) {
                automaticProjection = projection
                automaticCompletion = LinearIncumbentCompletion(budget, originalCheck, boundedExact = true,
                    observe = ::observeCompletion)
                observe("jointRepairAutomaticResidualSelected")
            }
        } finally {
            val workKey = "jointRepairAutomaticResidualWork"
            val bytesKey = "jointRepairAutomaticResidualAllocation"
            stages[workKey] = combine(workKey, stages[workKey] ?: 0L, funding.spent - before)
            stages[bytesKey] = combine(bytesKey, stages[bytesKey] ?: 0L, funding.allocated - bytes)
        }
    }

    private fun prepareAutomaticReceiving(cutoff: BigFraction?, cancellation: ExecutionControl, allowance: Long) {
        val offered = automaticOfferedSample ?: return
        val version = automaticOfferedVersion
        if (allowance == 0L || cancellation() || version == receivingVersion || version == automaticDeclinedVersion ||
            version == lastCheckedTargetVersion || !receivingWindowOpen() ||
            repairGuidance?.find(source) == null
        ) return
        val before = funding.spent
        val bytes = funding.allocated
        val token = stop or cancellation
        try {
            funding.withinWorkAllowance(receivingSourceWork(allowance)) {
                prepareAutomaticProjection(token)
                val completion = automaticCompletion ?: return@withinWorkAllowance
                val projection = automaticProjection ?: return@withinWorkAllowance
                val candidate = automaticReceivingSample(offered, projection, token) ?: return@withinWorkAllowance
                val checking = completion.checking(token)
                if (checking()) return@withinWorkAllowance
                checking.charge(1L + model.numBoolVars + model.numIntVars + model.numRealVars)
                if (checking()) return@withinWorkAllowance
                val value = objective?.evaluateExact(candidate) ?: return@withinWorkAllowance
                if (checking()) return@withinWorkAllowance
                if ((cutoff != null && value > cutoff) || receivingOffer?.let { it.value < value } == true) {
                    automaticDeclinedVersion = version
                    return@withinWorkAllowance
                }
                val checked = completion.completeForReceiving(source, candidate, token, ::receivingWindowOpen) {
                    receivingReceipt = it
                    receivingCutoff = cutoff ?: value
                    receivingVersion = version
                }
                compare("external", if (checked == null) "receiving-unavailable" else "receiving-checked",
                    raw = automaticOfferedRaw, completed = value.takeIf { checked != null }, cutoff = cutoff,
                    seedVersion = version)
            }
        } catch (_: IncumbentCheckExhausted) {
            observe("jointRepairAutomaticReceivingAllowanceSpent")
        } finally {
            val workKey = "jointRepairAutomaticReceivingWork"
            val bytesKey = "jointRepairAutomaticReceivingAllocation"
            stages[workKey] = combine(workKey, stages[workKey] ?: 0L, funding.spent - before)
            stages[bytesKey] = combine(bytesKey, stages[bytesKey] ?: 0L, funding.allocated - bytes)
        }
    }

    private fun automaticReceivingSample(offered: Sample, projection: JointMixedResidual,
        token: ExecutionControl): Sample? {
        if (offered.exactReals != null) return offered
        reconstructedOffer?.takeIf { it.first === offered }?.let { return it.second }
        val sample = projection.reconstruct(offered, budget, token) ?: return null
        reconstructedOffer = offered to sample
        observe("jointRepairAutomaticReconstructedOffers")
        return sample
    }

    private fun receivingSourceWork(allowance: Long): Long {
        val work = minOf(allowance, Long.MAX_VALUE / LP_WORK_PER_NODE) * LP_WORK_PER_NODE
        val remainder = if (automaticMixedResidual) funding.spent % LP_WORK_PER_NODE else 0L
        return (work - remainder).coerceAtLeast(0L)
    }

    private fun advanceReceivingOffer(outer: ExecutionControl, allowance: Long): JointMixedResidual.Result? {
        val receipt = receivingReceipt ?: return null
        val cutoff = receivingCutoff ?: return null
        val originalCheck = incumbentCompletionCheck ?: automaticIncumbentCheck ?: return null
        if (allowance == 0L || receipt.sample.exactReals == null || outer() || !receivingWindowOpen()) return null
        val sourceWork = receivingSourceWork(allowance)
        val token = outer or stop
        val ingressWork = funding.spent
        val ingressBytes = funding.allocated
        return try {
            funding.withinWorkAllowance(sourceWork) {
                advanceReceivingOffer(receipt, cutoff, receivingVersion, token, originalCheck)
            }
        } finally {
            val work = "jointRepairLateMixedWork"
            val bytes = "jointRepairLateMixedAllocation"
            stages[work] = combine(work, stages[work] ?: 0L, funding.spent - ingressWork)
            stages[bytes] = combine(bytes, stages[bytes] ?: 0L, funding.allocated - ingressBytes)
        }
    }

    private fun advanceReceivingOffer(receipt: LinearIncumbentCompletion.CheckedOffer, oldCutoff: BigFraction,
        version: Long, token: ExecutionControl,
        originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): JointMixedResidual.Result? {
        val sample = receipt.sample
        val previous = receivingOffer
        val offer = if (previous?.sample === sample) previous else {
            val hint = repairGuidance ?: return null
            if (hint.findCapacity(source)?.hasLinks == true) return null
            if (receivingShape == null) {
                if (funding.availableWork <= 8L) return null
                budget.observe(preparation = 8L)
                receivingShape = JointMixedResidual.hasRequiredShape(source, sample)
            }
            if (receivingShape != true) return null
            val scoreWork = 1L + model.numBoolVars + model.numIntVars + model.numRealVars
            if (funding.availableWork <= scoreWork) return null
            val value = objectiveValue(sample) ?: return null
            val automatic = automaticProjection != null
            val notImproving = if (automatic) value > oldCutoff || version == lastCheckedTargetVersion
            else value >= oldCutoff
            val olderIsBetter = previous?.let { it.value < value || (!automatic && it.value == value) } == true
            if (token() || notImproving || olderIsBetter) return null
            ReceivingOffer(receipt, value, version).also { receivingOffer = it }
        }
        if (offer.windows >= RECEIVING_MIXED_WINDOWS || offer.search?.done == true) return null
        offer.windows++
        observe("jointRepairLateMixedWindows")
        val search = offer.search ?: startReceivingOffer(offer, token, originalCheck).also { offer.search = it }
        if (search != null) {
            if (automaticProjection != null && offer.version != lastCheckedTargetVersion) {
                lastCheckedTargetVersion = offer.version
                observe("jointRepairLateMixedCheckedTargetOpened")
            }
            val result = search.advance(token) { candidate, value, checking ->
                val before = funding.spent
                var accepted = false
                try {
                    accepted = originalCheck(candidate, value, checking)
                    accepted
                } finally {
                    val key = "jointRepairLateMixedOriginalWork"
                    stages[key] = combine(key, stages[key] ?: 0L, funding.spent - before)
                    val stage = if (accepted) "OriginalChecked" else "OriginalDeclined"
                    observe("jointRepairLateMixed$stage")
                }
            }
            stages["jointRepairLateMixedVisited"] = search.visited
            stages["jointRepairLateMixedWorkingAttempts"] = search.workingAttempts
            stages["jointRepairLateMixedWorkingChecked"] = search.workingChecked
            return result
        }
        return null
    }

    private fun startReceivingOffer(offer: ReceivingOffer, token: ExecutionControl,
        originalCheck: (Sample, BigFraction, ExecutionControl) -> Boolean): JointMixedResidual.ReceivingSearch? {
        val hint = repairGuidance?.find(source) ?: return null
        val neighborhood = selection ?: return null
        val work = 1L + 16L * model.numIntVars
        if (token() || funding.availableWork <= work || !funding.reserveAllocation(64L + 48L * model.numIntVars)) {
            return null
        }
        budget.observe(preparation = work)
        val center = List(model.numIntVars) { id -> BigFraction.of(offer.sample.exactIntValue(id), BIG_ONE) }
        val region = neighborhood.binaryNeighborhood(hint, center, model.intBounds, offer.sample.bools, offer.value,
            budget, token, recordSelection = false) ?: return null
        val search = JointMixedResidual.startReceiving(source, region, offer.receipt, offer.value, budget, token,
            originalCheck, automaticProjection)
        if (search != null) {
            observe("jointRepairLateMixedOpened")
            onReceivingOfferUsed?.invoke(offer.version)
        }
        val disposition = if (search == null) "unavailable" else "opened pins=${region.lower.keys.joinToString(",")}"
        compare("mixed-receiver", disposition,
            completed = offer.value, cutoff = offer.value, seedVersion = offer.version)
        return search
    }

    private fun advanceMixedResidual(
        condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl,
    ): JointRepairAttempt? {
        if (!mixedResidualEnabled || mixedResidualAttempted || sourceIntegers != null) return null
        val checked = checkedProposal?.takeIf { it.condition === condition } ?: return null
        val cutoff = condition.cutoff ?: return null
        val originalCheck = incumbentCompletionCheck ?: return null
        val token = stop or cancellation
        if (token()) return null
        val topology = repairGuidance?.findCapacity(source)
        if (topology?.hasLinks == true) return null
        val structural = topology == null
        if (structural) {
            if (mixedStructuralAttempted || condition !== relaxationProposal || funding.availableWork <= 8L) return null
            mixedStructuralAttempted = true
            budget.observe(preparation = 8L)
            stages["jointRepairMixedStructuralScreenWork"] = 8L
            if (!JointMixedResidual.hasRequiredShape(source, checked.sample)) {
                observe("jointRepairMixedStructuralShapeDeclined")
                return null
            }
            compare("mixed-admission", "structural", cutoff = cutoff)
        } else mixedResidualAttempted = true
        val stage = if (structural) "jointRepairMixedStructural" else "jointRepairMixedResidual"
        observe("${stage}Attempts")
        val beforeWork = funding.spent
        val beforeAllocation = funding.allocated
        val result = JointMixedResidual.improve(
            source, condition, checked.sample, cutoff, budget, token,
        ) { sample, value, checking ->
            val work = funding.spent
            val allocation = funding.allocated
            val accepted = originalCheck(sample, value, checking)
            stages["${stage}OriginalWork"] = funding.spent - work
            stages["${stage}OriginalAllocation"] = funding.allocated - allocation
            observe(stage + if (accepted) "OriginalChecked" else "OriginalDeclined")
            accepted
        }
        stages["${stage}Work"] = funding.spent - beforeWork
        stages["${stage}Allocation"] = funding.allocated - beforeAllocation
        stages["${stage}Visited"] = result.visited
        observe(stage + result.status)
        val sample = result.sample ?: return null
        val value = requireNotNull(result.value)
        if (token()) return null
        mixedResidualAttempted = true
        compare("discovery", "checked-mixed-residual", cutoff = cutoff, candidate = value)
        observe("jointRepairCheckedIncumbents")
        retire()
        anchor = sample
        selection?.clearRefutation()
        refutedConditions.clear()
        return JointRepairAttempt(ExactNeighborhoodResult.Witness(sample), feasiblePoint = sample)
    }

    private fun advanceRankedProbe(
        condition: ExactNeighborhoodCondition,
        cancellation: ExecutionControl,
    ): JointRepairAttempt? {
        val checked = checkedProposal?.takeIf { it.condition === condition } ?: return null
        val cutoff = condition.cutoff ?: return null
        val objective = objective ?: return null
        val originalCheck = incumbentCompletionCheck ?: return null
        val token = stop or cancellation
        if (!rankedProbeAttempted && sourceIntegers == null && model.numBoolVars == 0) {
            val topology = repairGuidance?.findCapacity(source) ?: return null
            rankedProbeAttempted = true
            if (!topology.hasLinks) {
                observe("jointRepairRankedPoseEmptyTopology")
                return null
            }
            observe("jointRepairRankedPoseAttempts")
            val beforeWork = funding.spent
            val beforeAllocation = funding.allocated
            val plan = JointCapacityPoseRank.prepare(source, checked.sample, topology, budget, token)
            stages["jointRepairRankedPoseSetupWork"] = funding.spent - beforeWork
            stages["jointRepairRankedPoseSetupAllocation"] = funding.allocated - beforeAllocation
            if (plan != null) {
                rankedProbe = LiveJointCapacityProbe(condition, plan, budget, guidancePolicy)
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
        if (probe.declined) observe("jointRepairRankedPoseFundingDeclined")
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

    private fun closeRankedProbe() {
        val probe = rankedProbe
        rankedProbe = null
        probe?.close()
    }

    private fun retireSupersededMixedQuery(): Boolean {
        val cutoff = retainedMixedCutoff ?: return false
        val standing = externalCutoff?.invoke() ?: return false
        if (standing >= cutoff) return false
        retire()
        observe("jointRepairLateMixedRetainedQuerySuperseded")
        return true
    }

    private fun retainCompatibleMixedQuery(condition: ExactNeighborhoodCondition, candidate: Sample,
        value: BigFraction, cancellation: ExecutionControl, allowance: Long): Boolean {
        val scope = queryRefutationScope?.condition ?: return false
        if (allowance == 0L || stop() || cancellation()) return false
        val before = funding.spent
        val bytes = funding.allocated
        try {
            return funding.withinWorkAllowance(receivingSourceWork(allowance)) {
                val checking = BoundedIncumbentCheck(budget, stop or cancellation)
                val entries = scope.coordinateRestrictionCount + scope.integerRowStorageEntries
                if (checking() || !funding.reserveAllocation(64L + 192L * entries)) {
                    return@withinWorkAllowance false
                }
                if (scope.checkWitness(candidate, checking) != SourceEvidenceCheck.Checked || checking()) {
                    return@withinWorkAllowance false
                }
                retainedProposal = condition
                retainedMixedCutoff = value
                publishedQueryIncumbent = candidate
                true
            }
        } catch (_: IncumbentCheckExhausted) {
            return false
        } finally {
            val workKey = "jointRepairLateMixedRetainedQueryWork"
            val bytesKey = "jointRepairLateMixedRetainedQueryAllocation"
            stages[workKey] = combine(workKey, stages[workKey] ?: 0L, funding.spent - before)
            stages[bytesKey] = combine(bytesKey, stages[bytesKey] ?: 0L, funding.allocated - bytes)
        }
    }

    private fun clearReceivingProgress() {
        automaticOfferedSample = null
        automaticOfferedVersion = 0L
        automaticOfferedRaw = null
        automaticDeclinedVersion = 0L
        receivingOffer = null
        receivingReceipt = null
        receivingCutoff = null
        receivingVersion = 0L
    }

    private fun retire() {
        closeRankedProbe()
        clearReceivingProgress()
        val observations = queryObservations(authority.cutObservations().keys)
        for ((key, value) in observations) stages[key] = combine(key, stages[key] ?: 0, value)
        val active = query
        query = null
        pending = null
        queryRefutationKey = null
        queryRefutationScope = null
        queryOriginalCondition = null
        queryCenterStep = null
        querySawExternal = false
        retainedProposal = null
        retainedMixedCutoff = null
        publishedQueryIncumbent = null
        active?.close()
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
        if (ownsRepairGuidance) repairGuidance?.let(resources::own)
        resources.own(authority)
        completion?.let(resources::own)
        automaticCompletion?.let(resources::own)
        automaticCompletion = null
        automaticProjection = null
        reconstructedOffer = null
        resources.own(AutoCloseable { retire() })
        resources.close()
    }
}

private const val QUERY_SLICE_MILLIS = 10L
private const val QUERY_SLICE_WORK = 64L
private const val RECEIVING_MIXED_WINDOWS = 4
private const val MAX_REFUTED_CONDITIONS = 4
private const val MAX_REFUTATION_ENTRIES = 4096
private const val MAX_REFUTATION_SCALAR_BITS = 4096
private const val MAX_REFUTATION_BYTES = 1_048_576L
