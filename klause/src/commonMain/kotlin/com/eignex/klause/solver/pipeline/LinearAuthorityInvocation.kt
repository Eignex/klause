package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.SOURCE_LP_WORK_QUANTUM
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.engine.LpSolveStep
import com.eignex.klause.lp.optimization.DetachedGroupPoint
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityCapture
import com.eignex.klause.lp.optimization.LinearAuthorityFeedbackRequest
import com.eignex.klause.lp.optimization.LinearCapacitySupports
import com.eignex.klause.lp.optimization.LinearCapacityTopology
import com.eignex.klause.lp.optimization.RetainedProbeState
import com.eignex.klause.lp.optimization.linearCoordinatesSupported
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
import com.eignex.klause.solver.evidence.checkWitness
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.BooleanBranching
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.HeuristicBooleanBranching
import com.eignex.klause.solver.search.SearchAtomRegistry
import com.eignex.klause.solver.search.SearchComponentSet
import com.eignex.klause.solver.search.SearchFrontierRun
import com.eignex.klause.solver.search.SearchRunEvent
import com.eignex.klause.solver.search.SearchSolveParams
import com.eignex.klause.solver.search.Vsids
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

internal data class LinearInvocationResult(
    val terminal: SourceEvidence?,
    val bound: SourceEvidence?,
    val incumbent: Sample?,
    val value: BigFraction?,
    val reason: TerminationReason,
    val stats: SolveStats,
    val gapClosed: Boolean = false,
)

internal class LinearAuthorityInvocation(
    private val context: SourceProofContext,
    private val params: TheoryParams,
    private val external: () -> Sample? = { null },
    private val state: OpenTheorySolveState = OpenTheorySolveState(params),
    borrowedAuthority: LinearAuthority? = null,
    private val boundOrdered: Boolean = false,
    guidance: Boolean = false,
    private val funding: SourceLpFunding = borrowedAuthority?.funding
        ?: SourceLpFunding(params.sourceLpWorkLimit, params.sourceLpAllocationLimit),
    cuts: Boolean = boundOrdered && params.sourceCuts,
    activeRows: Boolean = false,
    supportBranching: Boolean = boundOrdered && params.sourceCutBranching,
    onNumericalFeedback: ((SourceNumericalFeedbackResult) -> Unit)? = null,
    latestFeedback: Boolean = true,
    feedbackRequest: LinearAuthorityFeedbackRequest? = null,
    aggregateBranching: Boolean = false,
    private val onIncumbentImport: (() -> Unit)? = null,
    private val onIncumbentUse: (() -> Unit)? = null,
    private val observeExternalIncumbents: Boolean = false,
    sharedCompletions: LinearIncumbentSharing? = null,
    private val incumbentCompletionCheck: ((Sample, BigFraction, ExecutionControl) -> Boolean)? = null,
    private val repairGuidance: LinearRepairGuidance? = null,
    gap: OptimalityGap? = null,
    useSourceGap: Boolean = true,
    gapTolerance: OptimalityTolerance? = context.semantics?.effective?.optimalityTolerance,
    private val guideIncumbent: Boolean = params.sourceIncumbentCompletion,
    private val capacityBranchGuidance: Boolean = false,
    private val shareCapacityTopology: Boolean = false,
    proofLearning: SourceProofLearning = SourceProofLearning.Disabled,
    frontierBranching: SourceReliabilityBranching = SourceReliabilityBranching.SourceOrder,
    private val automaticCapacityColumns: Int? = null,
    private val clock: TimeSource.WithComparableMarks = TimeSource.Monotonic,
    private val capacityReceipt: ((Sample) -> Pair<Long, BigFraction>?)? = null,
    private val onExactCapacityUse: (Long) -> Unit = {},
) : AutoCloseable {
    init {
        require(borrowedAuthority?.funding == null || borrowedAuthority.funding === funding) {
            "borrowed linear authority has another work allowance"
        }
    }
    private val started = clock.markNow()
    private val automaticCapacity = !params.sourceIncumbentCompletion && automaticCapacityColumns != null &&
        automaticCapacityColumns in 2..96 && context.coordinateCount <= 512 && context.premiseCount <= 4_096 &&
        context.scope.objective?.sense == ObjectiveSense.MINIMIZE
    private var closed = false
    private var lastExactCapacityVersion = 0L
    private var exactCapacityProved = false
    private val groupGuidance = GUIDE_WITH_CHECKED_CAPACITY_GROUP && boundOrdered && capacityReceipt != null
    private val traceGroupBasis = TRACE_PAID_GROUP_BASIS && boundOrdered && capacityReceipt != null
    private var capacityGroup: Pair<Sample, ExactCapacityClosureSearch.Proof>? = null
    private class DetachedRecourse(
        val offered: Sample,
        val version: Long,
        val branch: SourceProofContext,
        val cutoff: BigFraction,
        val checkedGroup: Sample,
        val proof: ExactCapacityClosureSearch,
        val cursor: DetachedGroupPoint,
    )
    private var detachedRecourse: DetachedRecourse? = null
    private var capacitySupportReady = false
    private var capacitySupport: UnloadedCapacityClosures? = null
    private var capacityVerifier: CapacityVerifier? = null
    private var currentStop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    private val stop = object : ExecutionControl() {
        override fun isCancelled(): Boolean = closed || currentStop()
        override fun deadline() = currentStop.deadline()
        override val accounting get() = currentStop.accounting
        override val admission get() = admissionFrom(currentStop)
    }
    private val automaticCheckStop = if (automaticCapacity) stop or ExecutionControl { !canPayReceivingReceipt() }
    else stop
    private var sliceEnd: ComparableTimeMark? = null
    private var endWork = Long.MAX_VALUE
    private var startWork = 0L
    private var callback: (Sample, BigFraction) -> Unit = { _, _ -> }
    private var incumbent: Sample? = null
    private var value: BigFraction? = null
    private var incumbentRevision = 0L
    private var importedIncumbents = 0L
    private var guidedFrontierRanks = 0L
    private val externalOffers = mutableMapOf<String, Long>()
    private var importedIncumbent: Sample? = null
    private var consumedIncumbent: Sample? = null
    private var capacityBranchSeed: Sample? = null
    private var capacityBranchSupports: LinearCapacitySupports? = null
    private var capacityBranchAttempts = 0
    private class CapacityLinks(val topology: LinearCapacityTopology, val costs: Map<Int, BigFraction>)
    private var automaticLinks: CapacityLinks? = null
    private var automaticLinksProbed = false
    private var automaticEvaluatedOffer: Sample? = null
    private var automaticOfferHasSaving = false
    private var automaticCapacitySeed: Sample? = null
    private var rankWithIncumbent = guideIncumbent
    private var automaticCheckedOffer: Pair<Sample, BigFraction>? = null
    private var result: LinearInvocationResult? = null
    private val budget = SourceLpBudget(maxOperations = params.sourceLpOperations,
        onWork = state.smt::observeSourceLp, funding = funding)
    private val completion = if (params.sourceIncumbentCompletion)
        LinearIncumbentCompletion(budget, incumbentCompletionCheck, sharedCompletions,
            observe = ::observeCompletion) else null
    val isDone: Boolean get() = result != null
    val hasIncumbent: Boolean get() = incumbent != null
    val incumbentIsImported: Boolean get() = incumbent != null && incumbent === importedIncumbent
    fun captureTo(journal: LinearAuthorityCapture) = component.captureTo(journal)
    val work: Long get() = state.work.spent.let { it + minOf(funding.spent / LP_WORK_PER_NODE, Long.MAX_VALUE - it) }
    val stats: SolveStats get() = SolveStats(
        run = SolveStats.EMPTY.run.copy(backend = "linear-authority",
            wallMs = started.elapsedNow().inWholeMilliseconds, timedOut = params.timeout()),
        smt = state.smt.snapshot().let { snapshot ->
            snapshot.copy(
                completeSearchStages = snapshot.completeSearchStages.orEmpty() + component.observations() +
                    externalOffers +
                    mapOf("numericalFundedWork" to funding.spent, "numericalFundedAllocation" to funding.allocated,
                        "numericalImportedIncumbents" to importedIncumbents,
                        "numericalIncumbentFrontierRanks" to guidedFrontierRanks) +
                    (frontier?.let {
                        mapOf("numericalFrontierPending" to it.pending.toLong(),
                            "numericalFrontierPeakPending" to it.peakPending.toLong())
                    } ?: emptyMap()))
        },
        openTheory = state.work.snapshot(),
        search = state.progress(if (closed) null else session))
    private val component = LinearAuthorityTraversal(context,
        budget, stop, ::paused, ::offer,
        {
            incumbent?.let { sample ->
                value?.let {
                    consumeImport(sample)
                    sample to it
                }
            }
        }, borrowedAuthority = borrowedAuthority,
        useGuidance = boundOrdered || guidance || supportBranching || onNumericalFeedback != null,
        inheritBounds = boundOrdered, useCuts = cuts,
        useActiveRows = activeRows, useRefutationReuse = params.sourceRefutationReuse,
        propagateRefutations = params.sourceRefutationPropagation, useSupportBranching = supportBranching,
        pointCuts = boundOrdered && params.sourcePointCuts, onNumericalFeedback = onNumericalFeedback,
        aggregateCuts = boundOrdered && params.sourceAggregateCuts, latestFeedback = latestFeedback,
        feedbackRequest = feedbackRequest, aggregateBranching = aggregateBranching, repairGuidance = repairGuidance,
        gap = gap, useSourceGap = useSourceGap, gapTolerance = gapTolerance,
        guideIncumbent = guideIncumbent, proofLearning = proofLearning,
        reliabilityBranching = if (boundOrdered) frontierBranching else SourceReliabilityBranching.SourceOrder,
        probeCutoff = { value },
        preferCapacityClosure = if (automaticCapacity || (capacityBranchGuidance && guideIncumbent))
            ::preferCapacityClosure else null,
        groupPreference = if (groupGuidance) ::capacityGroupPreference else null,
        onGroupWitness = if (groupGuidance) ::offerGroupSuccessor else null,
        onRetainedProbeOpportunity = if (traceGroupBasis) ::inspectLaterGroupBasis else null)
    private val session = SearchComponentSet(listOf(component)).session(params.maxLeaves, stop,
        atoms = if (params.sourceRefutationPropagation) SearchAtomRegistry(
            context.coordinates.filter {
                it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Boolean
            }.maxOfOrNull { it.id + 1 } ?: 0) else null).also {
        it.bindOpenTheoryWork(state.work)
    }
    private var initialized = false
    private val branching = if (params.openBranching != OpenBranching.Activity)
        BooleanBranching.SourceOrder(context.coordinates.count {
            it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Boolean
        }) else HeuristicBooleanBranching(Vsids(), context.coordinates.count {
        it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Boolean
    })
    private val run = if (boundOrdered) null else session.openRun(context.coordinates.count {
        it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Boolean
    }, SearchSolveParams(state.remainingDecisions()), decisionBudget = state.decisionBudget,
        booleanBranching = branching, nodePolicy = component)
    private val frontier = if (!boundOrdered) null else SearchFrontierRun(
        session, SearchSolveParams(state.remainingDecisions()), branching, component, state.decisionBudget,
        ::frontierRank, Comparator { left, right ->
            val depth = left.first.compareTo(right.first)
            when {
                depth != 0 -> depth
                left.second == null && right.second == null -> 0
                left.second == null -> -1
                right.second == null -> 1
                else -> requireNotNull(left.second).compareTo(requireNotNull(right.second))
            }
        }, ::paused, { incumbentRevision },
        preferFirstChild = if (frontierBranching == SourceReliabilityBranching.Automatic || groupGuidance) {
            component::preferCheckedSplitContinuation
        } else null,
        prepareDecisionCommit = if (frontierBranching != SourceReliabilityBranching.SourceOrder) {
            component::prepareReliabilityCommit
        } else null,
    )

    private fun frontierRank(): Pair<Int, BigFraction?> {
        val depth = if (rankWithIncumbent && incumbent != null) session.decisionLevel else 0
        if (depth > 0) guidedFrontierRanks++
        return -depth to component.frontierRank()
    }

    fun run(onIncumbent: (Sample, BigFraction) -> Unit): LinearInvocationResult {
        while (true) {
            runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1, onIncumbent)?.let { return it }
        }
    }

    @Suppress("TooGenericExceptionCaught") // Callback failure retires the invocation and preserves cleanup failures.
    fun runSlice(
        cancellation: ExecutionControl,
        millis: Long,
        work: Long,
        onIncumbent: (Sample, BigFraction) -> Unit,
    ): LinearInvocationResult? {
        result?.let { return it }
        check(!closed)
        currentStop = params.timeout.withAccounting(params.cancellation) or params.cancellation or cancellation
        sliceEnd = if (millis == Long.MAX_VALUE) null else clock.markNow() + millis.milliseconds
        startWork = this.work
        endWork = if (work < 0) Long.MAX_VALUE else this.work + minOf(work, Long.MAX_VALUE - this.work)
        callback = onIncumbent
        try {
            if (!context.affineObjectiveAvailable || !context.linearCoordinatesSupported()) {
                return finish(null, TerminationReason.Unsupported)
            }
            funding.grant(maxOf(SOURCE_LP_WORK_QUANTUM, work.coerceIn(0L, 150_000L) * LP_WORK_PER_NODE))
            val pendingGroup = detachedRecourse
            var automaticTurnSpent = false
            external()?.takeUnless { it === incumbent }?.let { sample ->
                val before = incumbentRevision
                var checked = false
                if (automaticCapacity) {
                    val workBefore = funding.spent
                    val supported = supportsAutomaticCapacity(sample)
                    checked = supported && checkAutomaticOffer(sample)
                    automaticTurnSpent = (supported || funding.spent != workBefore) &&
                        (!canPayReceivingReceipt() || funding.paused)
                }
                if (!checked && !automaticTurnSpent) {
                    val offered = if (params.sourceIncumbentCompletion) completion?.complete(context, sample, stop)
                    else sample
                    if (offered != null && offered !== incumbent) offer(offered, external = true)
                }
                if (incumbentRevision != before) {
                    if (checked) {
                        setAutomaticGuidance(incumbent)
                        observeExternalOffer(true, "AutomaticCapacityImported")
                    }
                    importedIncumbents++
                    importedIncumbent = incumbent
                    onIncumbentImport?.invoke()
                }
                if (!automaticTurnSpent && capacityReceipt != null) {
                    val workBefore = funding.spent
                    probeExactCapacityClosure(sample)
                    automaticTurnSpent = funding.spent != workBefore &&
                        (!canPayReceivingReceipt() || funding.paused)
                }
            }
            if (!automaticTurnSpent && pendingGroup != null && pendingGroup === detachedRecourse) {
                resumeDetachedGroup(pendingGroup)
            }
            if (stop()) return finish(null, if (params.timeout()) TerminationReason.Timeout
            else TerminationReason.Cancelled)
            if (funding.exhausted) return finish(null, TerminationReason.BudgetExhausted)
            if (automaticTurnSpent) return null
            if (!initialized) {
                initialized = true
                if (session.initialize() !is ComponentResult.Consistent) {
                    return finish(null, TerminationReason.Unsupported)
                }
            }
            val event = frontier?.next() ?: checkNotNull(run).next()
            if (boundOrdered) component.updateGlobalBound()
            component.ray?.let { return finish(it, TerminationReason.SearchExhausted) }
            if (component.gapBound() != null) return finish(null, TerminationReason.SearchExhausted, gapClosed = true)
            return when (event) {
                SearchRunEvent.Paused -> {
                    if (stop() || funding.exhausted || component.allocationStop != null) {
                        finish(null, incompleteReason())
                    } else null
                }
                SearchRunEvent.Exhausted -> {
                    val terminal = component.completed()
                    finish(terminal, if (terminal == null) incompleteReason() else TerminationReason.SearchExhausted)
                }
                is SearchRunEvent.Indeterminate -> finish(null,
                    if (event == SearchRunEvent.Indeterminate.Budget) TerminationReason.BudgetExhausted
                    else incompleteReason())
                is SearchRunEvent.Satisfied ->
                    error("linear authority resolves an optimized node before model assembly")
            }
        } catch (failure: Throwable) {
            try {
                close()
            } catch (cleanup: Throwable) {
                failure.addSuppressed(cleanup)
            }
            throw failure
        } finally {
            callback = { _, _ -> }
            currentStop = params.timeout.withAccounting(params.cancellation) or params.cancellation
        }
    }

    private fun incompleteReason(): TerminationReason = when {
        funding.exhausted || component.operationDenied || session.workExhausted() ||
            session.checkBudgetExhausted() || session.decisionBudgetExhausted() -> TerminationReason.BudgetExhausted
        else -> component.allocationStop ?: TerminationReason.Unsupported
    }

    private fun paused(): Boolean = work > startWork && (work >= endWork || sliceEnd?.hasPassedNow() == true)

    fun canPayReceivingReceipt(): Boolean = work < endWork && sliceEnd?.hasPassedNow() != true

    private fun capacityAllowance(): Long {
        val remaining = (endWork - work).coerceIn(0L, Long.MAX_VALUE / LP_WORK_PER_NODE)
        return (remaining * LP_WORK_PER_NODE - funding.spent % LP_WORK_PER_NODE).coerceAtLeast(0L)
    }

    private fun capacityGroupPreference(condition: SourceCondition, coordinate: SourceCoordinate,
        threshold: BigFraction): Pair<Boolean, BigFraction>? {
        val (offered, proof) = capacityGroup ?: return null
        if (capacityReceipt?.invoke(offered)?.first != lastExactCapacityVersion ||
            value?.let { it <= proof.value } == true
        ) {
            capacityGroup = null
            return null
        }
        if (coordinate.kind != SourceCoordinate.Kind.Integer || coordinate.id !in 0 until proof.point.numIntVars ||
            !canPayReceivingReceipt() || stop()
        ) return null
        val allowance = capacityAllowance()
        if (allowance == 0L) return null
        val before = funding.spent
        val bytes = funding.allocated
        return try {
            funding.withinWorkAllowance(allowance) {
                val control = BoundedIncumbentCheck(budget, stop or ExecutionControl { !canPayReceivingReceipt() })
                val storage = 512L + 192L * (condition.coordinateRestrictionCount + condition.integerRowStorageEntries)
                if (control() || !funding.reserveAllocation(storage)) return@withinWorkAllowance null
                if (condition.checkWitness(proof.point, control) != SourceEvidenceCheck.Checked || control()) {
                    return@withinWorkAllowance null
                }
                val splitValue = BigFraction.of(proof.point.exactIntValue(coordinate.id), BIG_ONE)
                (splitValue > threshold) to proof.value
            }
        } catch (_: IncumbentCheckExhausted) {
            null
        } finally {
            observeExactCapacity("GuideWork", funding.spent - before)
            observeExactCapacity("GuideAllocation", funding.allocated - bytes)
        }
    }

    private fun offerGroupSuccessor(sample: Sample, cutoff: BigFraction) {
        val exact = workingValue(sample, external = false, stop) ?: return
        val allowance = capacityAllowance()
        val original = incumbentCompletionCheck
        if (original != null && exact < cutoff && allowance > 0L && canPayReceivingReceipt()) {
            val before = funding.spent
            val accepted = try {
                funding.withinWorkAllowance(allowance) {
                    val control = BoundedIncumbentCheck(budget, stop or ExecutionControl { !canPayReceivingReceipt() })
                    !control() && original(sample, exact, control) && !control()
                }
            } catch (_: IncumbentCheckExhausted) {
                false
            } finally {
                observeExactCapacity("GuidedOriginalWork", funding.spent - before)
            }
            if (accepted) sample.capacityGroupWitness = true
            observeExactCapacity(if (accepted) "GuidedOriginalChecked" else "GuidedOriginalUnavailable", 1L)
        }
        acceptOffer(sample, exact, external = false)
    }

    private fun inspectGroupBasis(phase: String, branch: SourceProofContext?, sample: Sample?,
        checking: ExecutionControl): Boolean {
        if (checking()) return false
        checking.charge(8L)
        val result = branch?.let { component.retainedProbeState(it, checking) } ?: RetainedProbeState.NoQuery
        if (checking()) return false
        observeExactCapacity("Basis${phase}${result.name}", 1L)
        if (result != RetainedProbeState.Ready || branch == null || sample == null) return false
        val condition = branch.scope.condition
        val bytes = 512L + 192L * (condition.coordinateRestrictionCount + condition.integerRowStorageEntries)
        if (!funding.reserveAllocation(bytes)) {
            observeExactCapacity("Basis${phase}ScopeUnfunded", 1L)
            return false
        }
        val check = condition.checkWitness(sample, checking)
        val scope = when (check) {
            SourceEvidenceCheck.Checked -> if (checking()) "ScopeUnfunded" else "ScopeFits"
            is SourceEvidenceCheck.Rejected -> "ScopeConflict"
            is SourceEvidenceCheck.Unavailable -> "ScopeUnfunded"
        }
        observeExactCapacity("Basis$phase$scope", 1L)
        return scope == "ScopeFits"
    }

    private fun inspectLaterGroupBasis(source: SourceProofContext) {
        val (offered, proof) = capacityGroup ?: return
        if (capacityReceipt?.invoke(offered)?.first != lastExactCapacityVersion ||
            value?.let { it <= proof.value } == true
        ) {
            capacityGroup = null
            observeExactCapacity("BasisReceiptSuperseded", 1L)
            return
        }
        val allowance = capacityAllowance()
        if (allowance == 0L || !canPayReceivingReceipt() || stop()) return
        val before = funding.spent
        val bytes = funding.allocated
        try {
            funding.withinWorkAllowance(allowance) {
                val control = BoundedIncumbentCheck(budget, stop or ExecutionControl { !canPayReceivingReceipt() })
                inspectGroupBasis("AfterQuery", source, proof.point, control)
            }
        } catch (_: IncumbentCheckExhausted) {
            observeExactCapacity("BasisAfterQueryUnavailable", 1L)
        } finally {
            observeExactCapacity("BasisAfterQueryWork", funding.spent - before)
            observeExactCapacity("BasisAfterQueryAllocation", funding.allocated - bytes)
        }
    }

    private fun retireDetachedGroup(stage: String) {
        val detached = detachedRecourse ?: return
        detachedRecourse = null
        observeExactCapacity(stage, 1L)
        detached.cursor.close()
    }

    private fun detachedReceiptCurrent(group: DetachedRecourse): Boolean =
        capacityReceipt?.invoke(group.offered)?.first == group.version && value?.let { it <= group.cutoff } != true

    private fun traceDetachedBasisFrame(group: DetachedRecourse, rounded: Sample, control: ExecutionControl,
        label: String = "basis") {
        val pins = group.branch.scope.condition
        val checked = group.checkedGroup
        val width = checked.numIntVars + 2L * checked.numRealVars + pins.coordinateRestrictionCount +
            pins.integerRowStorageEntries
        if (control() || !funding.reserveAllocation(1024L + width * 256L)) return
        control.charge(64L + width * 16L)
        if (control()) return
        val real = (0 until rounded.numRealVars).joinToString(",") { rounded.approximateRealValue(it).toBits().toString() }
        val rows = pins.integerRows.joinToString("|") { "${it.coefficients}:${it.rhs}:${it.strict}" }
        val standing = capacityReceipt?.invoke(group.offered)?.second
        println("c % detached-$label-frame version=${group.version} cutoff=${group.cutoff} " +
            "available=${funding.availableWork} allocation=${funding.remainingAllocation} " +
            "standing=$standing bools=${pins.bools} lower=${pins.lower} upper=${pins.upper} rows=$rows " +
            "ints=${checked.ints.joinToString(",")} center=${checked.exactReals?.joinToString(",")} vector=$real")
    }

    private fun traceDetachedBasis(group: DetachedRecourse, opening: Boolean, control: ExecutionControl) {
        val label = if (opening) "opening" else "basis"
        group.cursor.capture(opening, control, ::observeExactCapacity)?.let { capture ->
            val order = group.cursor.coordinates.joinToString(",") { "${it.kind.name}:${it.id}" }
            println("c % detached-$label-coordinates $order")
            val chunks = capture.toHexString().chunked(4096)
            for ((index, chunk) in chunks.withIndex()) {
                println("c % detached-$label-capture ${index + 1}/${chunks.size} $chunk")
            }
        }
    }

    private fun advanceDetachedGroup(group: DetachedRecourse, quote: Long, control: ExecutionControl) {
        if (!detachedReceiptCurrent(group)) {
            retireDetachedGroup("DetachedSuperseded")
            return
        }
        if (quote <= 0L || control()) return
        val step = group.cursor.advance(minOf(quote, funding.remainingAllocation / 32L), control)
        if (step === LpSolveStep.Paused) {
            observeExactCapacity("DetachedPaused", 1L)
            if (!RETAIN_DETACHED_GROUP_CURSOR) retireDetachedGroup("DetachedRetiredAfterFirstTurn")
            return
        }
        val rounded = (step as LpSolveStep.Completed).value
        if (rounded == null) {
            retireDetachedGroup("DetachedCompleted")
            observeExactCapacity("DetachedNoCandidate", 1L)
            return
        }
        observeExactCapacity("DetachedCandidates", 1L)
        val candidate = try {
            traceDetachedBasisFrame(group, rounded, control)
            if (CAPTURE_DETACHED_COMPLETED_BASIS) {
                traceDetachedBasis(group, opening = false, control)
            }
            if (!CHECK_DETACHED_COMPLETED_BASIS) rounded
            else if (detachedReceiptCurrent(group)) {
                observeExactCapacity("DetachedBasisAttempts", 1L)
                group.cursor.certify(control, ::observeExactCapacity)
            } else null
        } finally {
            retireDetachedGroup("DetachedCompleted")
        } ?: return
        val checked = group.proof.checkDetachedRecourse(candidate, group.cutoff,
            allowRepair = !CHECK_DETACHED_COMPLETED_BASIS)
        if (checked != null && detachedReceiptCurrent(group) &&
            group.branch.scope.condition.checkWitness(checked.point, control) == SourceEvidenceCheck.Checked && !control()
        ) {
            observeExactCapacity("DetachedOriginalChecked", 1L)
            println("c % detached-capacity-recourse version=${group.version} cutoff=${group.cutoff} checked=${checked.value}")
        }
    }

    private fun resumeDetachedGroup(group: DetachedRecourse) {
        if (!detachedReceiptCurrent(group)) {
            retireDetachedGroup("DetachedSuperseded")
            return
        }
        val allowance = capacityAllowance()
        if (allowance == 0L || stop()) return
        val before = funding.spent
        val bytes = funding.allocated
        try {
            funding.withinWorkAllowance(allowance) {
                val control = BoundedIncumbentCheck(budget, stop or ExecutionControl { !canPayReceivingReceipt() })
                observeExactCapacity("DetachedResumedTurns", 1L)
                advanceDetachedGroup(group, funding.availableWork / 2L, control)
            }
        } catch (_: IncumbentCheckExhausted) {
            retireDetachedGroup("DetachedAllowanceSpent")
        } catch (_: CapacityClosureArithmeticUnavailable) {
            retireDetachedGroup("DetachedArithmeticUnavailable")
        } finally {
            observeExactCapacity("DetachedWork", funding.spent - before)
            observeExactCapacity("DetachedAllocation", funding.allocated - bytes)
        }
    }

    private fun probeExactCapacityClosure(sample: Sample) {
        val receipt = capacityReceipt ?: return
        val original = incumbentCompletionCheck ?: return
        val scope = context.scope.condition
        if (exactCapacityProved || sample.exactReals != null || sample.numIntVars == 0 || sample.numRealVars == 0 ||
            context.scope.objective?.sense != ObjectiveSense.MINIMIZE ||
            scope.coordinateRestrictionCount != 0L || scope.hasIntegerRows || !canPayReceivingReceipt()
        ) return
        if (capacitySupportReady && capacitySupport == null) return
        val (version, cutoff) = receipt(sample) ?: return
        if (version <= lastExactCapacityVersion || value?.let { it < cutoff } == true) return
        val allowance = capacityAllowance()
        if (allowance == 0L) return
        lastExactCapacityVersion = version
        val before = funding.spent
        val bytes = funding.allocated
        try {
            funding.withinWorkAllowance(allowance) {
                val control = BoundedIncumbentCheck(budget, stop or ExecutionControl { !canPayReceivingReceipt() })
                val arithmetic = CapacityClosureArithmetic(funding, control)
                if (!capacitySupportReady) {
                    if (!funding.reserveAllocation(384L)) return@withinWorkAllowance
                    val captured = UnloadedCapacityClosures.capture(context, sample, funding, control, arithmetic)
                    if (control()) return@withinWorkAllowance
                    capacitySupport = captured
                    capacitySupportReady = true
                    if (captured == null) observeExactCapacity("UnsupportedSource", 1L)
                }
                val support = capacitySupport ?: return@withinWorkAllowance
                if (!support.hasUnloadedOffer(sample, control)) {
                    observeExactCapacity("OfferDeclined", 1L)
                    return@withinWorkAllowance
                }
                val verifier = capacityVerifier ?: prepareCapacityVerifier(arithmetic, control)?.also {
                    capacityVerifier = it
                } ?: return@withinWorkAllowance
                val copies = if (context.semanticsChecker == null) 1L else 2L
                fun checkWorking(point: Sample, checking: ExecutionControl): BigFraction? {
                    arithmetic.reserve(copies * verifier.witnessBytes)
                    return workingValue(point, false, checking, verifier.checker)
                }
                val trial = ExactCapacityClosureSearch(context, funding, control, arithmetic,
                    ::checkWorking,
                    { anchor, point, checking ->
                        val checkWork = funding.spent
                        val checkBytes = funding.allocated
                        try {
                            val reduced = try {
                                checkExactCapacityMove(context, anchor, point, checking, arithmetic,
                                    verifier.witnessBytes, ::observeExactCapacity)
                            } catch (_: CapacityClosureArithmeticUnavailable) {
                                null
                            }
                            when (reduced) {
                                null -> {
                                    observeExactCapacity("MoveFullChecks", 1L)
                                    checkWorking(point, checking)
                                }
                                SourceEvidenceCheck.Checked -> {
                                    observeExactCapacity("MoveDeltaChecked", 1L)
                                    context.linearValue(point, checking)
                                }
                                else -> {
                                    observeExactCapacity("MoveDeltaDeclined", 1L)
                                    null
                                }
                            }
                        } finally {
                            observeExactCapacity("MoveCheckWork", funding.spent - checkWork)
                            observeExactCapacity("MoveCheckAllocation", funding.allocated - checkBytes)
                        }
                    }, original, ::observeExactCapacity)
                observeExactCapacity("Openings", 1L)
                if (traceGroupBasis) inspectGroupBasis("Opening", component.lastQueryInCurrentNode(), null, control)
                val proof = trial.search(sample, cutoff, support) { onExactCapacityUse(version) }
                    ?: return@withinWorkAllowance
                if (control()) return@withinWorkAllowance
                exactCapacityProved = true
                observeExactCapacity("Proofs", 1L)
                if ((groupGuidance || traceGroupBasis) && funding.availableWork > 1L && funding.reserveAllocation(64L)) {
                    budget.observe(preparation = 1L)
                    capacityGroup = sample to proof
                    observeExactCapacity("GuideRetained", 1L)
                }
                observeExactCapacity("ProofWithheld", 1L)
                if (traceGroupBasis) {
                    val branch = component.lastQueryInCurrentNode()
                    val ready = inspectGroupBasis("Checked", branch, proof.point, control)
                    if (TRY_DETACHED_GROUP_RECOURSE && ready && branch != null && receipt(sample)?.first == version) {
                        val recourseWork = funding.spent
                        val recourseBytes = funding.allocated
                        try {
                            observeExactCapacity("DetachedAttempts", 1L)
                            val opening = funding.availableWork / 2L
                            val cursor = component.openDetachedGroup(branch, proof.point, opening,
                                funding.remainingLifetimeWork / 2L, control, stop)
                            if (cursor == null) {
                                observeExactCapacity("DetachedOpeningDeclined", 1L)
                            } else {
                                val pending = DetachedRecourse(sample, version, branch, proof.value, proof.point,
                                    trial, cursor)
                                detachedRecourse = pending
                                if (CAPTURE_DETACHED_COMPLETED_BASIS) {
                                    traceDetachedBasisFrame(pending, proof.point, control, label = "opening")
                                    traceDetachedBasis(pending, opening = true, control)
                                }
                                advanceDetachedGroup(pending, opening - (funding.spent - recourseWork), control)
                            }
                        } finally {
                            observeExactCapacity("DetachedWork", funding.spent - recourseWork)
                            observeExactCapacity("DetachedAllocation", funding.allocated - recourseBytes)
                        }
                    }
                }
            }
        } catch (_: IncumbentCheckExhausted) {
            retireDetachedGroup("DetachedAllowanceSpent")
            observeExactCapacity("AllowanceSpent", 1L)
        } catch (_: CapacityClosureArithmeticUnavailable) {
            retireDetachedGroup("DetachedArithmeticUnavailable")
            observeExactCapacity("ArithmeticUnavailable", 1L)
        } finally {
            observeExactCapacity("Work", funding.spent - before)
            observeExactCapacity("Allocation", funding.allocated - bytes)
        }
    }

    private fun observeExactCapacity(stage: String, units: Long) {
        val key = "numericalExactCapacity$stage"
        externalOffers[key] = (externalOffers[key] ?: 0L) + units
    }

    private data class CapacityVerifier(val checker: SourceEvidenceVerifier, val witnessBytes: Long)

    private fun prepareCapacityVerifier(
        arithmetic: CapacityClosureArithmetic,
        control: ExecutionControl,
    ): CapacityVerifier? {
        val coordinates = context.coordinateCount.toLong()
        var witnessBytes = 512L + 16L * coordinates
        if (!context.allPremises { _, premise ->
                if (control()) return@allPremises false
                val entries = premise.inequality.supportSize.toLong() + premise.guardCount + premise.integerPinCount
                val rowBytes = 64L + 96L * entries
                if (rowBytes > Long.MAX_VALUE - witnessBytes) return@allPremises false
                witnessBytes += rowBytes
                control.charge(4L + entries)
                true
            }
        ) return null
        val retained = 512L + 256L * (coordinates + context.premiseCount)
        if (witnessBytes > Long.MAX_VALUE - retained) return null
        arithmetic.reserve(retained + witnessBytes)
        control.charge(1L + 64L * coordinates + 16L * context.premiseCount)
        if (control()) return null
        return CapacityVerifier(SourceEvidenceVerifier(context.withLinearAuthority()), witnessBytes)
    }

    private class AutomaticCheckExhausted : RuntimeException()

    private fun checkAutomaticOffer(sample: Sample): Boolean {
        val original = incumbentCompletionCheck ?: return false
        val remaining = (endWork - work).coerceIn(0L, Long.MAX_VALUE / LP_WORK_PER_NODE)
        val allowance = (remaining * LP_WORK_PER_NODE - funding.spent % LP_WORK_PER_NODE).coerceAtLeast(0L)
        if (allowance == 0L || automaticCheckStop()) return false
        val started = TimeSource.Monotonic.markNow()
        val exact = try {
            funding.withinWorkAllowance(allowance) { verifyAutomaticOffer(sample, original) }
        } catch (_: AutomaticCheckExhausted) {
            null
        } finally {
            observeCompletion("Nanos", started.elapsedNow().inWholeNanoseconds)
        } ?: return false
        acceptOffer(sample, exact, external = true)
        return true
    }

    private fun offer(sample: Sample) = offer(sample, external = false)

    private fun verifyAutomaticOffer(
        sample: Sample,
        original: (Sample, BigFraction, ExecutionControl) -> Boolean,
    ): BigFraction? {
        val checking = object : ExecutionControl() {
            override val accounting = WorkMeter { units ->
                val paid = minOf(units, funding.availableWork)
                budget.observe(boundCertification = paid)
                if (paid < units) throw AutomaticCheckExhausted()
            }
            override fun isCancelled(): Boolean {
                if (automaticCheckStop() || funding.paused) return true
                charge(1L)
                return funding.paused
            }
            override fun deadline() = automaticCheckStop.deadline()
        }
        if (checking()) return null
        automaticCheckedOffer?.takeIf { it.first === sample }?.let {
            observeCompletion("ExactCheckedReused", 1L)
            return it.second
        }
        val exact = workingValue(sample, external = true, checking) ?: return null
        if (checking()) return null
        val accepted = original(sample, exact, checking)
        if (checking()) {
            observeCompletion("ExactOriginalUnavailable", 1L)
            return null
        }
        observeCompletion(if (accepted) "ExactOriginalChecked" else "ExactOriginalRejected", 1L)
        if (!accepted) return null
        // The source exchange owns the sample, so retention needs only two references.
        if (funding.remainingAllocation > 64L && funding.reserveAllocation(64L)) {
            automaticCheckedOffer = sample to exact
        }
        return exact
    }

    private fun consumeImport(sample: Sample) {
        if (sample === importedIncumbent && sample !== consumedIncumbent) {
            consumedIncumbent = sample
            onIncumbentUse?.invoke()
        }
    }

    private fun setAutomaticGuidance(seed: Sample?) {
        automaticCapacitySeed = seed
        if (seed != null) rankWithIncumbent = true
        component.setIncumbentGuidance(guideIncumbent || seed != null)
    }

    private fun supportsAutomaticCapacity(sample: Sample): Boolean {
        if (sample.exactReals == null) return false
        if (sample === automaticEvaluatedOffer) return automaticOfferHasSaving
        val columns = sample.numIntVars
        if (columns != automaticCapacityColumns) return false
        val links = automaticLinks ?: run {
            val before = funding.spent
            try {
                if (automaticLinksProbed || !chargeAutomaticCapacityPreparation(
                        1L + 16L * context.premiseCount, 128L * context.premiseCount,
                    )
                ) return false
                automaticLinksProbed = true
                val checking = stop or ExecutionControl { !canPayReceivingReceipt() || funding.paused }
                val costs = JointCapacityPoseRank.activationCosts(context, checking) ?: return false
                if (costs.isEmpty() || !chargeAutomaticCapacityPreparation(64L * columns, 32L * columns)) return false
                val topology = LinearCapacitySupports.captureTopology(context, columns, checking,
                    ::chargeAutomaticCapacityPreparation)?.takeIf { it.hasLinks && !checking() } ?: return false
                CapacityLinks(topology, costs).also { automaticLinks = it }
            } finally {
                val stage = "numericalAutomaticCapacityPreparation"
                externalOffers[stage] = (externalOffers[stage] ?: 0L) + (funding.spent - before)
            }
        }
        val work = 1L + columns.toLong() * columns
        if (!chargeAutomaticCapacityPreparation(work, 0L)) return false
        val stage = "numericalAutomaticCapacityPreparation"
        externalOffers[stage] = (externalOffers[stage] ?: 0L) + work
        val saving = links.costs.keys.any { it in 0 until columns && hasSavingClosure(sample, it, links) }
        automaticEvaluatedOffer = sample
        automaticOfferHasSaving = saving
        return saving
    }

    private fun hasSavingClosure(seed: Sample, closing: Int, links: CapacityLinks): Boolean {
        val cost = links.costs[closing] ?: return false
        if (seed.exactIntValue(closing) != BIG_ONE) return false
        var saving = false
        links.topology.forEachLinked(closing) { opening ->
            val openingCost = links.costs[opening] ?: BigFraction.ZERO
            if (!saving && seed.exactIntValue(opening).signum() == 0 && cost > openingCost) {
                saving = true
            }
        }
        return saving
    }

    private fun preferCapacityClosure(coordinate: SourceCoordinate): Boolean {
        val seed = importedIncumbent?.takeIf { it === incumbent } ?: return false
        if (seed.numIntVars !in 2..96 || coordinate.id !in 0 until seed.numIntVars || context.coordinateCount > 512 ||
            context.premiseCount > 4_096 || stop() || paused()
        ) return false
        if (seed.exactIntValue(coordinate.id) != BIG_ONE) return false
        if (seed === automaticCapacitySeed) {
            val links = automaticLinks ?: return false
            if (!chargeAutomaticCapacityPreparation(1L + seed.numIntVars, 0L)) return false
            var linkedOpening = false
            links.topology.forEachLinked(coordinate.id) {
                if (!linkedOpening && seed.exactIntValue(it).signum() == 0) linkedOpening = true
            }
            if (!linkedOpening) return false
            consumeImport(seed)
            return true
        }
        if (seed !== capacityBranchSeed) {
            if (capacityBranchAttempts == 2) return false
            val before = funding.spent
            val columns = seed.numIntVars
            if (!chargeCapacityPreparation(64L * columns, 32L * columns)) return false
            val checking = stop or ExecutionControl { paused() || funding.paused }
            capacityBranchAttempts++
            capacityBranchSeed = seed
            capacityBranchSupports = null
            val center = BooleanArray(seed.numIntVars) { seed.exactIntValue(it) == BIG_ONE }
            val guidance = repairGuidance
            val graph = LinearCapacitySupports(context, center, checking, ::chargeCapacityPreparation,
                shareTopology = shareCapacityTopology && guidance != null && guidance.findCapacity(context) == null)
            if (graph.captured && !checking()) {
                capacityBranchSupports = graph
                graph.captureTopology()?.let { guidance?.rememberCapacity(context, it) }
            }
            val stage = "numericalCapacityBranchPreparation"
            externalOffers[stage] = (externalOffers[stage] ?: 0L) + (funding.spent - before)
        }
        if (capacityBranchSupports?.connectsOppositeCapacity(coordinate.id) != true) return false
        consumeImport(seed)
        return true
    }

    private fun chargeCapacityPreparation(work: Long, bytes: Long): Boolean {
        if (stop() || paused() || work >= funding.availableWork || bytes >= funding.remainingAllocation) return false
        val additional = (funding.spent + work) / LP_WORK_PER_NODE - funding.spent / LP_WORK_PER_NODE
        if (additional >= endWork - this.work) return false
        budget.observe(preparation = work)
        funding.charge(0L, bytes)
        return true
    }

    private fun chargeAutomaticCapacityPreparation(work: Long, bytes: Long): Boolean =
        canPayReceivingReceipt() && chargeCapacityPreparation(work, bytes)

    private fun observeExternalOffer(external: Boolean, stage: String) {
        if (external && observeExternalIncumbents) {
            val key = "numericalExternal$stage"
            externalOffers[key] = (externalOffers[key] ?: 0L) + 1L
        }
    }

    private fun observeCompletion(stage: String, count: Long) {
        val key = "numericalExternalCompletion$stage"
        externalOffers[key] = (externalOffers[key] ?: 0L) + count
    }

    private fun offer(sample: Sample, external: Boolean) {
        val checking = if (external) completion?.checking(stop) ?: stop else stop
        val exact = workingValue(sample, external, checking) ?: return
        acceptOffer(sample, exact, external)
    }

    private fun workingValue(sample: Sample, external: Boolean, checking: ExecutionControl,
        verifier: SourceEvidenceVerifier? = null,
    ): BigFraction? {
        if (checking()) {
            observeExternalOffer(external, "Stopped")
            return null
        }
        if (sample.exactReals == null && context.objective.keys.any {
                it.kind == com.eignex.klause.solver.evidence.SourceCoordinate.Kind.Real
            }
        ) {
            observeExternalOffer(external, "MissingExactReals")
            return null
        }
        val sourceVerifier = verifier ?: SourceEvidenceVerifier(context.withLinearAuthority())
        val checked = sourceVerifier.verify(
            SourceEvidence(context.scope, SourceClaim.Witness(sample), SourceDerivation.SourceWitness), checking,
        )
        if (checked != SourceEvidenceCheck.Checked) {
            observeExternalOffer(external, if (checked is SourceEvidenceCheck.Rejected) "PointRejected"
            else "PointUnavailable")
            return null
        }
        val exact = context.linearValue(sample, checking)
        if (exact == null) {
            observeExternalOffer(external, "ObjectiveUnavailable")
        }
        return exact
    }

    private fun acceptOffer(sample: Sample, exact: BigFraction, external: Boolean) {
        val standing = value
        val minimizes = context.scope.objective?.sense == ObjectiveSense.MINIMIZE
        if (standing != null && if (minimizes) exact >= standing else exact <= standing) {
            observeExternalOffer(external, "NotImproving")
            return
        }
        incumbent = sample
        if (automaticCapacitySeed != null) setAutomaticGuidance(null)
        importedIncumbent = null
        value = exact
        incumbentRevision++
        observeExternalOffer(external, "Accepted")
        callback(sample, exact)
    }

    val objectiveBound: SourceEvidence? get() = component.rootBound

    fun snapshot(reason: TerminationReason): LinearInvocationResult = result
        ?: LinearInvocationResult(null, component.rootBound, incumbent, value, reason, stats)

    private fun finish(terminal: SourceEvidence?, reason: TerminationReason,
        gapClosed: Boolean = false): LinearInvocationResult {
        retireDetachedGroup("DetachedOwnerRetired")
        val cancelled = stop()
        val accepted = terminal?.takeUnless { cancelled }
        val stopped = if (cancelled) {
            if (params.timeout()) TerminationReason.Timeout else TerminationReason.Cancelled
        } else reason
        result = LinearInvocationResult(accepted, component.rootBound, incumbent, value, stopped, stats,
            gapClosed && !cancelled)
        return requireNotNull(result)
    }

    override fun close() {
        if (closed) return
        closed = true
        state.capture(session)
        try {
            try {
                retireDetachedGroup("DetachedOwnerRetired")
            } finally {
                session.popTo(0)
            }
        } finally {
            try {
                component.close()
            } finally {
                completion?.close()
                callback = { _, _ -> }
            }
        }
    }
}

private const val GUIDE_WITH_CHECKED_CAPACITY_GROUP = false
private const val TRACE_PAID_GROUP_BASIS = true
private const val TRY_DETACHED_GROUP_RECOURSE = true
private const val RETAIN_DETACHED_GROUP_CURSOR = true
private const val CHECK_DETACHED_COMPLETED_BASIS = false
private const val CAPTURE_DETACHED_COMPLETED_BASIS = true
