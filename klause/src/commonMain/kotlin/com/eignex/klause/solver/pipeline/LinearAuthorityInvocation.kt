package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.LP_WORK_PER_NODE
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.SOURCE_LP_WORK_QUANTUM
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityCapture
import com.eignex.klause.lp.optimization.LinearAuthorityFeedbackRequest
import com.eignex.klause.lp.optimization.LinearCapacitySupports
import com.eignex.klause.lp.optimization.LinearCapacityTopology
import com.eignex.klause.lp.optimization.linearCoordinatesSupported
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceProofContext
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
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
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
    private val onZeroLoadCenterUse: (() -> Long)? = null,
    private val publishZeroLoadClosure: Boolean = false,
    private val sparseClosureOffer: (() -> Pair<Long, BigFraction>?)? = null,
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
    private val sparseClosureProbe = !params.sourceIncumbentCompletion && !automaticCapacity &&
        automaticCapacityColumns != null && incumbentCompletionCheck != null &&
        context.scope.objective?.sense == ObjectiveSense.MINIMIZE
    private var closed = false
    private var currentStop = params.timeout.withAccounting(params.cancellation) or params.cancellation
    private val stop = object : ExecutionControl() {
        override fun isCancelled(): Boolean = closed || currentStop()
        override fun deadline() = currentStop.deadline()
        override val accounting get() = currentStop.accounting
        override val admission get() = admissionFrom(currentStop)
    }
    private val automaticCheckStop = if (automaticCapacity || sparseClosureProbe)
        stop or ExecutionControl { !canPayReceivingReceipt() }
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
    private var representedOffer: Sample? = null
    private var exactRepresentation: Sample? = null
    private var zeroLoadProbed = false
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
        preferCapacityClosure = if (capacityBranchGuidance && guideIncumbent) ::preferCapacityClosure else null)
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
        preferFirstChild = if (frontierBranching == SourceReliabilityBranching.Automatic) {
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
            var automaticTurnSpent = false
            external()?.takeUnless { it === incumbent }?.let { sample ->
                val before = incumbentRevision
                var checked = false
                var closure: Pair<Sample, BigFraction>? = null
                if (automaticCapacity) {
                    val workBefore = funding.spent
                    val exact = exactAutomaticOffer(sample)
                    val supported = exact != null && supportsAutomaticCapacity(exact)
                    checked = supported && (exact === incumbent || checkAutomaticOffer(requireNotNull(exact)))
                    if (!supported && exact != null && exact !== sample) closure = probeZeroLoadClosure(exact)
                    automaticTurnSpent = (supported || funding.spent != workBefore) &&
                        (!canPayReceivingReceipt() || funding.paused)
                } else if (sparseClosureProbe && !zeroLoadProbed) {
                    val workBefore = funding.spent
                    exactSparseClosureCenter(sample)?.let(::probeZeroLoadClosure)
                    automaticTurnSpent = funding.spent != workBefore && (!canPayReceivingReceipt() || funding.paused)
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
                if (publishZeroLoadClosure && closure != null && !stop()) {
                    val beforeClosure = incumbentRevision
                    acceptOffer(closure.first, closure.second, external = false)
                    if (incumbentRevision != beforeClosure) {
                        observeExternalOffer(true, "ZeroLoadCandidateEmitted")
                    }
                }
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

    private fun receivingWorkAllowance(): Long {
        val remaining = (endWork - work).coerceIn(0L, Long.MAX_VALUE / LP_WORK_PER_NODE)
        return (remaining * LP_WORK_PER_NODE - funding.spent % LP_WORK_PER_NODE).coerceAtLeast(0L)
    }

    private fun checkAutomaticOffer(sample: Sample): Boolean {
        val original = incumbentCompletionCheck ?: return false
        val allowance = receivingWorkAllowance()
        if (allowance == 0L || automaticCheckStop()) return false
        val started = TimeSource.Monotonic.markNow()
        val exact = try {
            funding.withinWorkAllowance(allowance) { verifyAutomaticOffer(sample, original) }
        } catch (_: IncumbentCheckExhausted) {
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
        onRejected: ((SourceEvidenceCheck.Rejected) -> Unit)? = null,
    ): BigFraction? {
        val checking = BoundedIncumbentCheck(budget, automaticCheckStop, pollWork = true)
        if (checking()) return null
        automaticCheckedOffer?.takeIf { it.first === sample }?.let {
            observeCompletion("ExactCheckedReused", 1L)
            return it.second
        }
        val exact = workingValue(sample, external = true, checking, onRejected) ?: return null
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

    private fun probeZeroLoadClosure(sample: Sample): Pair<Sample, BigFraction>? {
        val original = incumbentCompletionCheck ?: return null
        val allowance = receivingWorkAllowance()
        if (zeroLoadProbed || allowance == 0L || automaticCheckStop()) return null
        val before = funding.spent
        val bytes = funding.allocated
        return try {
            funding.withinWorkAllowance(allowance) {
                val token = BoundedIncumbentCheck(budget, automaticCheckStop, pollWork = true)
                val candidate = zeroLoadCandidate(sample, token) ?: return@withinWorkAllowance null
                observeExternalOffer(true, "ZeroLoadAttempted")
                val initial = verifyAutomaticOffer(sample, original) { rejection ->
                    if (sparseClosureProbe) captureRejectedCenter(sample, candidate, allowance, rejection, token)
                } ?: return@withinWorkAllowance null
                val improved = verifyAutomaticOffer(candidate, original) ?: return@withinWorkAllowance null
                if (improved >= initial) return@withinWorkAllowance null
                observeExternalOffer(true, "ZeroLoadCheckedImprovement")
                recordWholeZeroLoadValue("Center", initial)
                recordWholeZeroLoadValue("Candidate", improved)
                val version = onZeroLoadCenterUse?.invoke()
                if (version != null) externalOffers["numericalZeroLoadProofCenterVersion"] = version
                candidate to improved
            }
        } catch (_: IncumbentCheckExhausted) {
            observeExternalOffer(true, "ZeroLoadGrantStopped")
            null
        } finally {
            val work = funding.spent - before
            val allocation = funding.allocated - bytes
            if (work > 0L) {
                val stage = "numericalZeroLoadProofWork"
                externalOffers[stage] = (externalOffers[stage] ?: 0L) + work
            }
            if (allocation > 0L) {
                val stage = "numericalZeroLoadProofAllocation"
                externalOffers[stage] = (externalOffers[stage] ?: 0L) + allocation
            }
        }
    }

    private fun recordWholeZeroLoadValue(stage: String, value: BigFraction) {
        if (value.den == BIG_ONE && value.num.fitsLong()) {
            externalOffers["numericalZeroLoadProof${stage}Objective"] = value.num.toLongExact()
        }
    }

    private fun captureRejectedCenter(
        center: Sample,
        candidate: Sample,
        allowance: Long,
        rejection: SourceEvidenceCheck.Rejected,
        token: ExecutionControl,
    ) {
        val offer = sparseClosureOffer?.invoke() ?: return
        val workBeforeCapture = funding.spent
        val availableBeforeCapture = funding.availableWork
        val allocationBeforeCapture = funding.remainingAllocation
        val entries = context.premises.values.sumOf { it.inequality.supportSize.toLong() + 1L }
        val dimensions = center.numIntVars.toLong() + center.numRealVars + center.numBoolVars
        val work = 1L + 12L * (dimensions + entries)
        val bytes = 512L + 192L * (dimensions + entries)
        if (token() || !chargeAutomaticCapacityPreparation(work, bytes)) return
        val frame = sparseClosureFrame(context, center, candidate, offer, rejection, allowance, availableBeforeCapture,
            allocationBeforeCapture, workBeforeCapture, value)
        println("c % sparse-closure-frame $frame")
        externalOffers["numericalZeroLoadFrameWork"] = work
        externalOffers["numericalZeroLoadFrameAllocation"] = bytes
    }

    private fun zeroLoadCandidate(sample: Sample, checking: ExecutionControl): Sample? {
        val scanWork = 1L + 24L * context.premiseCount + context.coordinateCount
        if (!chargeAutomaticCapacityPreparation(scanWork, 128L * context.premiseCount)) return null
        zeroLoadProbed = true
        val directCosts = context.objective.filterKeys { it.kind == SourceCoordinate.Kind.Integer }
            .mapKeys { it.key.id }
        val bridge = if (directCosts.isEmpty()) JointCapacityPoseRank.activationObjective(context, checking) else null
        val costs = bridge?.costs ?: directCosts
        val values = requireNotNull(sample.exactReals)
        var best = -1
        for (premise in context.premises.values) {
            if (checking()) return null
            val row = premise.inequality
            if (premise.guardCount != 0 || premise.integerPinCount != 0 || row.strict ||
                !row.rhs.isZero || row.supportSize != 2
            ) continue
            val coefficients = row.coefficients
            val integer = coefficients.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Integer } ?: continue
            val real = coefficients.entries.singleOrNull { it.key.kind == SourceCoordinate.Kind.Real } ?: continue
            val column = integer.key.id
            val cost = costs[column] ?: continue
            if (column in 0 until sample.numIntVars && real.key.id in values.indices &&
                integer.value < BigFraction.ZERO && real.value > BigFraction.ZERO &&
                values[real.key.id].isZero && sample.exactIntValue(column) == BIG_ONE &&
                cost > (costs[best] ?: BigFraction.ZERO)
            ) best = column
        }
        if (best < 0 || !chargeAutomaticCapacityPreparation(64L + sample.numIntVars + sample.numRealVars,
                384L + 96L * (sample.numRealVars + sample.numIntVars))) return null
        val integers = sample.ints.also { it[best] = 0L }
        val reals = values.toMutableList()
        if (bridge != null) {
            if (bridge.column !in reals.indices) return null
            reals[bridge.column] += requireNotNull(costs[best]) * bridge.coefficient.reciprocal()
        }
        var candidate = sample.copy(ints = integers, exactInts = null,
            reals = DoubleArray(reals.size) { reals[it].toDouble() }, exactReals = reals)
        sample.coordinateFrame?.let { candidate = candidate.withCoordinateFrame(it) }
        sample.semantics?.let { candidate = candidate.withSourceSemantics(it) }
        return candidate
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
        val preferClosure = seed != null || (capacityBranchGuidance && guideIncumbent)
        component.setIncumbentGuidance(guideIncumbent || seed != null,
            if (preferClosure) ::preferCapacityClosure else null)
    }

    private fun exactAutomaticOffer(sample: Sample): Sample? {
        if (sample.exactReals != null) return sample
        if (sample === representedOffer) return exactRepresentation
        if (sample.algebraicReals != null || sample.symbolicReals != null ||
            sample.numIntVars != automaticCapacityColumns ||
            sample.numBoolVars.toLong() + sample.numIntVars + sample.numRealVars > context.coordinateCount
        ) return null
        val workBefore = funding.spent
        return try {
            representIntegralReals(sample)
        } finally {
            val work = funding.spent - workBefore
            if (work > 0L) {
                val stage = "numericalAutomaticIntegralRepresentationWork"
                externalOffers[stage] = (externalOffers[stage] ?: 0L) + work
            }
        }
    }

    private fun exactSparseClosureCenter(sample: Sample): Sample? {
        if (sample.exactReals != null) return sample
        if (sample.algebraicReals != null || sample.symbolicReals != null ||
            sample.numIntVars != automaticCapacityColumns ||
            sample.numBoolVars.toLong() + sample.numIntVars + sample.numRealVars > context.coordinateCount
        ) return null
        if (sample === representedOffer) return exactRepresentation
        val reals = sample.numRealVars
        val work = 1L + 48L * reals + 4L * (sample.numIntVars + sample.numBoolVars)
        val bytes = 256L + 512L * reals + 32L * (sample.numIntVars + sample.numBoolVars)
        if (!chargeAutomaticCapacityPreparation(work, bytes)) return null
        externalOffers["numericalZeroLoadSparseRepresentationWork"] = work
        externalOffers["numericalZeroLoadSparseRepresentationAllocation"] = bytes
        val values = ArrayList<BigFraction>(reals)
        for (coordinate in 0 until reals) {
            if (automaticCheckStop()) return null
            values += BigFraction.ofDouble(sample.approximateRealValue(coordinate)) ?: return null
        }
        var exact = sample.copy(exactReals = values)
        sample.coordinateFrame?.let { exact = exact.withCoordinateFrame(it) }
        sample.semantics?.let { exact = exact.withSourceSemantics(it) }
        representedOffer = sample
        exactRepresentation = exact
        observeExternalOffer(true, "ZeroLoadSparseRepresentationBuilt")
        return exact
    }

    private fun representIntegralReals(sample: Sample): Sample? {
        val reals = sample.numRealVars
        if (!chargeAutomaticCapacityPreparation(1L + 4L * reals, 0L)) return null
        for (coordinate in 0 until reals) {
            if (automaticCheckStop()) return null
            val value = sample.approximateRealValue(coordinate)
            val integer = value.toLong()
            if (integer == Long.MAX_VALUE || integer.toDouble() != value) {
                representedOffer = sample
                exactRepresentation = null
                observeExternalOffer(true, "AutomaticIntegralRepresentationDeclined")
                return null
            }
        }
        val work = 1L + 8L * reals + 4L * (sample.numIntVars + sample.numBoolVars)
        val bytes = 256L + 192L * reals + 32L * (sample.numIntVars + sample.numBoolVars)
        if (!chargeAutomaticCapacityPreparation(work, bytes)) return null
        val values = ArrayList<BigFraction>(reals)
        for (coordinate in 0 until reals) {
            if (automaticCheckStop()) return null
            values += BigFraction.ofLong(sample.approximateRealValue(coordinate).toLong())
        }
        // Rational zero canonicalizes either binary64 zero without changing its value.
        var exact = sample.copy(reals = DoubleArray(reals) { values[it].toDouble() }, exactReals = values)
        sample.coordinateFrame?.let { exact = exact.withCoordinateFrame(it) }
        sample.semantics?.let { exact = exact.withSourceSemantics(it) }
        representedOffer = sample
        exactRepresentation = exact
        observeExternalOffer(true, "AutomaticIntegralRepresentationBuilt")
        return exact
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
        onRejected: ((SourceEvidenceCheck.Rejected) -> Unit)? = null): BigFraction? {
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
        val checked = SourceEvidenceVerifier(context.withLinearAuthority()).verify(SourceEvidence(context.scope,
            SourceClaim.Witness(sample), SourceDerivation.SourceWitness), checking)
        if (checked != SourceEvidenceCheck.Checked) {
            if (checked is SourceEvidenceCheck.Rejected) onRejected?.invoke(checked)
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
            session.popTo(0)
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
