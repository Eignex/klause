package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.optimization.LinearActiveRows
import com.eignex.klause.lp.optimization.LinearApproach
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.RetainedProbeState
import com.eignex.klause.lp.optimization.LinearAuthorityCapture
import com.eignex.klause.lp.optimization.LinearAuthorityFeedbackRequest
import com.eignex.klause.lp.optimization.LinearAuthorityResult
import com.eignex.klause.lp.optimization.atScope
import com.eignex.klause.lp.optimization.floorSplit
import com.eignex.klause.lp.optimization.strongerLinearBound
import com.eignex.klause.lp.optimization.withLinearAuthority
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceBoundImport
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceEvidenceVerifier
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceIntegerAggregateSplit
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.evidence.adjacentIntegerAbove
import com.eignex.klause.solver.evidence.integerPinBounds
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.objective.closesDeclaredGap
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.RegisteredTheoryDecision
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchBranchKind
import com.eignex.klause.solver.search.SearchBranchProposal
import com.eignex.klause.solver.search.SearchBrancher
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SearchNodeDisposition
import com.eignex.klause.solver.search.SearchNodePolicy
import com.eignex.klause.solver.search.SearchTheoryAtom
import com.eignex.klause.solver.search.SearchTheoryDecision
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundPredicate
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.klause.solver.search.explainAtoms
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal class LinearAuthorityTraversal(
    private val source: SourceProofContext,
    private val budget: SourceLpBudget,
    private val cancellation: ExecutionControl,
    private val pause: () -> Boolean,
    private val onIncumbent: (Sample) -> Unit,
    private val incumbent: () -> Pair<Sample, BigFraction>?,
    borrowedAuthority: LinearAuthority? = null,
    private val useGuidance: Boolean = false,
    private val inheritBounds: Boolean = false,
    private val useCuts: Boolean = true,
    useActiveRows: Boolean = false,
    useRefutationReuse: Boolean = false,
    private val propagateRefutations: Boolean = false,
    useSupportBranching: Boolean = false,
    private val pointCuts: Boolean = false,
    private val onNumericalFeedback: ((SourceNumericalFeedbackResult) -> Unit)? = null,
    aggregateCuts: Boolean = false,
    latestFeedback: Boolean = true,
    feedbackRequest: LinearAuthorityFeedbackRequest? = null,
    composeBooleanBranches: Boolean = false,
    aggregateBranching: Boolean = false,
    private val repairGuidance: LinearRepairGuidance? = null,
    private val gap: OptimalityGap? = null,
    private val useSourceGap: Boolean = true,
    private val gapTolerance: OptimalityTolerance? = source.semantics?.effective?.optimalityTolerance,
    private var guideIncumbent: Boolean = false,
    private val preferCapacityClosure: ((SourceCoordinate) -> Boolean)? = null,
    private val proofLearning: SourceProofLearning = SourceProofLearning.Disabled,
    private val reliabilityBranching: SourceReliabilityBranching = SourceReliabilityBranching.SourceOrder,
    private val probeCutoff: () -> BigFraction? = { incumbent()?.second },
    private val groupPreference: ((SourceCondition, SourceCoordinate, BigFraction) -> Pair<Boolean, BigFraction>?)? = null,
    private val onGroupWitness: ((Sample, BigFraction) -> Unit)? = null,
    private val coupledCycleChangedColumn: ((Sample, Int) -> Boolean)? = null,
    private val onCoupledCycleUsed: (() -> Unit)? = null,
    private val onRetainedProbeOpportunity: ((SourceProofContext) -> Unit)? = null,
) : SearchBrancher, SearchBranchProposal, SearchNodePolicy, AutoCloseable {
    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic
    private val booleanCoordinates = source.coordinates.asSequence()
        .filter { it.kind == SourceCoordinate.Kind.Boolean }.map { it.id }.toList().toIntArray()
    private val gapEnabled = gap != null ||
        (useSourceGap && gapTolerance?.isExact == false)

    private val aggregateBranches = if (aggregateBranching && !useActiveRows && !composeBooleanBranches &&
        !useRefutationReuse &&
        !propagateRefutations) LinearAggregateBranches(budget) else null

    private val ownsAuthority = borrowedAuthority == null
    private val frontierRefutations = budget.funding?.takeIf {
        val semantics = source.semantics
        val exactFeasibility = semantics?.relaxesFeasibility != true && semantics?.usesFeasibilityEnvelope != true
        proofLearning != SourceProofLearning.Disabled && ownsAuthority && !useRefutationReuse &&
            !propagateRefutations && !source.hasBooleanCoordinates && !source.scope.condition.hasIntegerRows &&
            exactFeasibility &&
            source.coordinates.any { it.kind == SourceCoordinate.Kind.Integer }
    }?.let { CompactFrontierRefutations(source, budget, it, cancellation) }
    private val authority = borrowedAuthority ?: LinearAuthority(budget, { shape ->
        observations["numericalLpInputMaxRows"] =
            maxOf(observations["numericalLpInputMaxRows"] ?: 0L, shape.inputRows.toLong())
        observations["numericalLpMaxRows"] = maxOf(observations["numericalLpMaxRows"] ?: 0L, shape.rows.toLong())
        observations["numericalLpMaxColumns"] =
            maxOf(observations["numericalLpMaxColumns"] ?: 0L, shape.columns.toLong())
        observations["numericalLpExtractedBoundRows"] =
            (observations["numericalLpExtractedBoundRows"] ?: 0L) + shape.inputRows - shape.rows
        if (shape.sparse) {
            shape.phase?.let { observe("numericalSparseLpPhase$it") }
            if (!shape.admitted) observe("numericalSparseLpDeclines")
        } else if (!shape.admitted) observe("numericalLpShapesOutsideDimensionGuard")
    }, retainLp = true, aggregateCuts = aggregateCuts, establishRefutation = frontierRefutations?.let { it::establish })
    private val initialCutObservations = authority.cutObservations()
    private val activeRows = if (useActiveRows || composeBooleanBranches)
        LinearActiveRows(source, budget, composeBranches = composeBooleanBranches) else null
    private val refutations = if (useRefutationReuse || propagateRefutations)
        LinearRefutationReuse(source, budget, cancellation) else null

    // A callback without an explicit request receives the full projection.
    private val feedback = if (useSupportBranching || onNumericalFeedback != null) {
        val callback = feedbackRequest ?: if (onNumericalFeedback != null) LinearAuthorityFeedbackRequest.Full
        else LinearAuthorityFeedbackRequest()
        SourceNumericalFeedback(requireNotNull(budget.funding), cancellation, latestFeedback,
            if (useSupportBranching) callback + LinearSupportBranching.REQUEST else callback)
            .also { it.attach(authority) }
    } else null
    private val supportBranching = feedback?.takeIf { useSupportBranching }?.let {
        LinearSupportBranching(requireNotNull(budget.funding), it)
    }
    private val useHistoricalAdvice = reliabilityBranching != SourceReliabilityBranching.SourceOrder &&
        source.coordinates.count { it.kind == SourceCoordinate.Kind.Integer } >
        source.coordinates.count { it.kind == SourceCoordinate.Kind.Real }
    private val useCutoffProbes = reliabilityBranching != SourceReliabilityBranching.SourceOrder &&
        useGuidance && !pointCuts && source.objective.keys.any { it.kind == SourceCoordinate.Kind.Real }
    private val reliability = budget.funding?.takeIf {
        (useHistoricalAdvice || useCutoffProbes) && ownsAuthority &&
            !useSupportBranching && source.scope.objective != null
    }?.takeIf {
        source.coordinates.count { it.kind == SourceCoordinate.Kind.Integer } >= 2
    }?.let { funding ->
        LinearReliabilityBranching(source.scope, budget, funding, cancellation) { stage, count ->
            val key = "numericalReliability$stage"
            observations[key] = (observations[key] ?: 0L) + count
        }
    }

    fun preferCheckedSplitContinuation(): Boolean {
        val split = current.split as? CoverageSplit.Integer ?: return false
        return split.appliedReliability == true || split.guidedFirst
    }

    fun prepareReliabilityCommit(decision: SearchDecision): (() -> Unit)? {
        if (decision !is SearchDecision.Theory) return null
        val split = current.split as? CoverageSplit.Integer ?: return null
        val applied = split.appliedReliability ?: return null
        return {
            observe(if (applied) "numericalReliabilityCommittedChanges" else "numericalReliabilityCommittedWithheld")
            if (split.paidAdvice) {
                val stage = if (applied) {
                    "numericalReliabilityProbeCommittedChanges"
                } else {
                    "numericalReliabilityProbeCommittedWithheld"
                }
                observe(stage)
            }
            split.appliedReliability = null
        }
    }

    fun captureTo(journal: LinearAuthorityCapture) {
        authority.capture = journal
        feedback?.attach(authority)
    }

    override fun close() {
        activeRows?.close()
        feedback?.detach(authority)
        refutations?.clear()
        frontierRefutations?.clear()
        if (ownsAuthority) authority.close()
    }
    private val root = CoverageNode(source.scope.condition)
    private val path = arrayListOf(0 to root)
    private val current: CoverageNode get() = path.last().second
    private var queriedNode: CoverageNode? = null
    private var queriedSource: SourceProofContext? = null
    fun lastQueryInCurrentNode(): SourceProofContext? = queriedSource.takeIf { queriedNode === current }

    fun retainedProbeState(source: SourceProofContext, checking: ExecutionControl): RetainedProbeState =
        authority.retainedProbeState(source, checking)

    private val proofSource by lazy { source.withLinearAuthority() }
    private val observations = linkedMapOf(
        "numericalIncumbentDominatedSplits" to 0L,
        "numericalIncumbentBoundClosures" to 0L,
        "numericalBoundsWithoutIncumbent" to 0L,
        "numericalBoundsShortOfIncumbent" to 0L,
        "numericalBoundsReachingIncumbent" to 0L,
        "numericalCutBoundsWithoutIncumbent" to 0L,
        "numericalCutBoundsShortOfIncumbent" to 0L,
        "numericalCutBoundsReachingIncumbent" to 0L,
    )
    private var pending = 1L
    private var peakPending = 1L
    private var retained = 1L
    private var retainedCoverageBytes = 0L
    var allocationStop: TerminationReason? = null
        private set
    private val resourceStopped: Boolean get() = budget.funding?.exhausted == true || allocationStop != null
    val operationDenied: Boolean get() = budget.operationDenied || authority.operationDenied

    fun observations(): Map<String, Long> = observations + activeRows?.observations.orEmpty() +
        authority.cutObservations().mapValues { (key, value) ->
            if ("Max" in key || "Peak" in key) value else value - (initialCutObservations[key] ?: 0L)
        } + mapOf(
            "numericalPendingLeaves" to pending,
            "numericalPeakPendingLeaves" to peakPending,
            "numericalRetainedNodes" to retained,
            "numericalLpPreparations" to authority.preparations,
            "numericalLpReuses" to authority.reuses,
        ) + (aggregateBranches?.let {
            mapOf("numericalAggregateBranchWork" to it.work,
                "numericalAggregateBranchAllocation" to it.allocation,
                "numericalAggregateBranchProposals" to it.proposals)
        } ?: emptyMap()) +
        (feedback?.let {
            mapOf("numericalFeedbackCollections" to it.collections,
                "numericalFeedbackLateCollections" to it.lateCollections,
                "numericalFeedbackUnavailable" to it.unavailable,
                "numericalFeedbackCutEvaluations" to it.evaluatedCuts,
                "numericalFeedbackArithmeticTerms" to it.evaluatedTerms)
        } ?: emptyMap()) +
        (supportBranching?.let {
            mapOf("numericalSupportConsultations" to it.consultations,
                "numericalSupportSelections" to it.selections, "numericalSupportFallbacks" to it.fallbacks)
        }
            ?: emptyMap()) + refutations?.observations().orEmpty() + frontierRefutations?.observations().orEmpty()

    private fun observeCoupledCycleUse(stage: String) {
        observe(stage)
        onCoupledCycleUsed?.invoke()
    }

    private fun observe(stage: String, count: Long = 1L) {
        observations[stage] = (observations[stage] ?: 0L) + count
    }

    private fun linkCapture(scope: SourceScope) {
        val capture = authority.capture ?: return
        val parent = path.getOrNull(path.lastIndex - 1)?.second
        val split = parent?.split
        val sibling = split?.let { if (current === it.below) it.above else it.below }
        capture.link(scope, parent?.let { source.scope.copy(condition = it.condition) },
            sibling?.let { it.coveredBound ?: it.result?.bound }, incumbent()?.second)
    }

    private fun reserveSplit(additionalBytes: Long = 0L, required: Boolean = true): Boolean {
        if (resourceStopped) return false
        val condition = current.condition
        val fixedBytes = additionalBytes + 1024L
        val restrictions = condition.coordinateRestrictionCount + condition.integerRowStorageEntries
        val remaining = MAX_RETAINED_COVERAGE_BYTES - retainedCoverageBytes
        if (fixedBytes > remaining || restrictions > (remaining - fixedBytes) / 256L) {
            if (required) allocationStop = TerminationReason.RepresentationDeclined
            return false
        }
        val bytes = fixedBytes + 256L * restrictions
        if (budget.funding?.reserveAllocation(bytes) == false) {
            if (required) allocationStop = TerminationReason.BudgetExhausted
            return false
        }
        retainedCoverageBytes += bytes
        pending++
        retained += 2
        peakPending = maxOf(peakPending, pending)
        return true
    }
    var ray: SourceEvidence? = null
        private set
    var rootBound: SourceEvidence? = null
        private set

    fun setIncumbentGuidance(enabled: Boolean) {
        guideIncumbent = enabled
    }

    fun frontierRank(): BigFraction? {
        val minimizes = source.scope.objective?.sense == com.eignex.klause.ir.ObjectiveSense.MINIMIZE
        var best: BigFraction? = null
        for ((_, node) in path) {
            val claim = (node.coveredBound ?: node.result?.bound ?: node.partialBound)?.claim as? SourceClaim.Bound
            val value = (claim?.value as? SourceValue.Rational)?.value ?: continue
            if (best == null || if (minimizes) value > best else value < best) best = value
        }
        return if (minimizes) best else best?.negated()
    }

    fun updateGlobalBound() {
        val minimizes = source.scope.objective?.sense == com.eignex.klause.ir.ObjectiveSense.MINIMIZE
        val coverage = root.boundCoverage(null, minimizes, cancellation) ?: return
        val value = coverage.value ?: return
        val checkedValue = ((rootBound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
        if (checkedValue != null && if (minimizes) value <= checkedValue else value >= checkedValue) return
        checked(SourceClaim.Bound(value), coverage.proof)?.let { rootBound = it }
    }

    fun gapBound(): SourceEvidence? {
        if (!gapEnabled) return null
        val value = incumbent()?.second ?: return null
        val bound = rootBound ?: return null
        val exact = ((bound.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value ?: return null
        if (exact == value) return null
        val closes = gap?.closes(value, exact) ?: (useSourceGap &&
            gapTolerance.closesDeclaredGap(value, exact,
                requireNotNull(source.scope.objective).sense))
        return bound.takeIf { closes }
    }

    override fun initialize(context: SearchContext): ComponentResult {
        for ((id, value) in source.scope.condition.bools) {
            val result = context.publish(Lit.make(id, value))
            if (result !is ComponentResult.Consistent) return result
        }
        return ComponentResult.Consistent
    }

    override fun assert(decision: SearchDecision, context: SearchContext): ComponentResult {
        val child = when (decision) {
            is SearchDecision.Bool -> {
                val id = Lit.variable(decision.literal)
                if (propagateRefutations) {
                    if (!source.containsCoordinate(SourceCoordinate(SourceCoordinate.Kind.Boolean, id)) ||
                        current.condition.bools[id] == Lit.isPositive(decision.literal)
                    ) return ComponentResult.Consistent
                }
                val split = current.split ?: run {
                    if (!reserveSplit()) return ComponentResult.Indeterminate
                    CoverageSplit.Boolean(id, current.condition).also {
                        current.split = it
                    }
                }
                check(split is CoverageSplit.Boolean && split.id == id)
                if (Lit.isPositive(decision.literal)) split.above else split.below
            }
            is SearchDecision.Theory -> {
                val aggregate = decision.decision as? AggregateAlternative
                if (aggregate != null) {
                    val split = current.split as? CoverageSplit.Aggregate ?: return ComponentResult.Indeterminate
                    if (aggregate.row != split.row) return ComponentResult.Indeterminate
                    val selected = if (aggregate.upper) split.below else split.above
                    selected.assertion = decision
                    selected.capacityClosures = maxOf(selected.capacityClosures, current.capacityClosures)
                    path += context.decisionLevel to selected
                    return ComponentResult.Consistent
                }
                val registered = decision.decision as? RegisteredTheoryDecision
                val atom = (registered?.payload as? SourceBoundPredicate)?.sourceBound
                val bound = if (atom != null) {
                    if (context.atomLiteral(decision) == null || atom.strict) return ComponentResult.Indeterminate
                    val term = atom.terms.singleOrNull() ?: return ComponentResult.Indeterminate
                    val integer = term.source as? SearchIntValue ?: return ComponentResult.Indeterminate
                    if (term.coefficient != BigFraction.ONE) return ComponentResult.Indeterminate
                    val coordinate = SourceCoordinate(SourceCoordinate.Kind.Integer, integer.variable)
                    if (!source.containsCoordinate(coordinate)) return ComponentResult.Indeterminate
                    if (current.condition.implies(SourceCondition().bound(coordinate, atom.threshold, atom.upper))) {
                        return ComponentResult.Consistent
                    }
                    IntegerAlternative(coordinate,
                        if (atom.upper) atom.threshold else atom.threshold - BigFraction.ONE, atom.upper)
                } else decision.decision as? IntegerAlternative ?: return ComponentResult.Indeterminate
                val split = current.split as? CoverageSplit.Integer ?: return ComponentResult.Indeterminate
                check(split.coordinate == bound.coordinate && split.threshold == bound.threshold)
                if (bound.upper) split.below else split.above
            }
            else -> return ComponentResult.Indeterminate
        }
        child.assertion = decision
        child.capacityClosures = maxOf(child.capacityClosures, current.capacityClosures)
        path += context.decisionLevel to child
        return ComponentResult.Consistent
    }

    override fun propagate(context: SearchContext): ComponentResult {
        if (!propagateRefutations) return ComponentResult.Consistent
        while (!cancellation() && !pause()) {
            val node = current
            val replay = node.unit
            if (replay != null) {
                if (!applyUnit(context, replay)) {
                    if (cancellation() || budget.funding?.paused == true) break
                    return ComponentResult.Indeterminate
                }
                observe("numericalRefutationUnitReplays")
                continue
            }
            if (node.pending || node.result != null || node.split != null ||
                booleanCoordinates.any { context.boolValue(it) == null }) break
            val exclusion = refutations?.unit(node.condition) ?: break
            val atom = integerAtom(context, exclusion.coordinate, exclusion.threshold)
            if (atom == null) {
                observe("numericalRefutationUnitNameDeclines")
                break
            }
            val survivor = if (exclusion.upper) atom.negative else atom.positive
            if (context.boolValue(survivor.literal ushr 1) != null) break
            val explanation = unitExplanation(context, survivor)
            if (explanation == null) {
                observe("numericalRefutationUnitExplanationDeclines")
                break
            }
            if (!reserveSplit()) return ComponentResult.Indeterminate
            val split = CoverageSplit.Integer(exclusion.coordinate, exclusion.threshold, node.condition)
            val rejected = if (exclusion.upper) split.below else split.above
            rejected.result = LinearAuthorityResult(evidence = exclusion.evidence)
            node.split = split
            node.unit = survivor
            pending--
            observe("numericalClosedLeaves")
            observe("numericalRefutationUnitDeductions")
            val child = if (exclusion.upper) split.above else split.below
            child.assertion = SearchDecision.Theory(survivor)
            child.capacityClosures = maxOf(child.capacityClosures, node.capacityClosures)
            path += context.decisionLevel to child
            val result = context.imply(survivor.literal, explanation)
            if (result !is ComponentResult.Indeterminate) refutations.consumed(exclusion.id)
            if (result !is ComponentResult.Consistent) return result
        }
        return ComponentResult.Consistent
    }

    private fun unitExplanation(
        context: SearchContext, conclusion: RegisteredTheoryDecision,
    ): SearchExplanation? {
        if (path.size > 4096 || cancellation() || budget.funding?.paused == true) return null
        budget.observe(conflictCertification = 1L + path.size)
        budget.funding?.charge(0L, 256L + 64L * path.size)
        if (cancellation() || budget.funding?.paused == true) return null
        val premises = path.drop(1).map { SearchAtomPremise.Asserted(it.second.assertion ?: return null) }
        return context.explainAtoms(SearchAtomPremise.All(premises), SearchDecision.Theory(conclusion))
    }

    private fun integerAtom(
        context: SearchContext, coordinate: SourceCoordinate, threshold: BigFraction,
    ): SearchTheoryAtom? {
        if (cancellation() || budget.funding?.paused == true) return null
        // Registration is atomic; a spent grant pauses before the next node can query the source.
        budget.observe(conflictCertification = 1L)
        budget.funding?.charge(0L, 384L)
        if (cancellation()) return null
        return SourceBoundAtom.integerSplit(context,
            listOf(SourceBoundTerm(SearchIntValue(coordinate.id), BigFraction.ONE)), threshold)
    }

    private fun applyUnit(context: SearchContext, survivor: RegisteredTheoryDecision): Boolean {
        val explanation = unitExplanation(context, survivor) ?: return false
        val split = current.split as? CoverageSplit.Integer ?: return false
        val atom = (survivor.payload as? SourceBoundPredicate)?.sourceBound ?: return false
        val child = if (atom.upper) split.below else split.above
        child.assertion = SearchDecision.Theory(survivor)
        child.capacityClosures = maxOf(child.capacityClosures, current.capacityClosures)
        path += context.decisionLevel to child
        return context.imply(survivor.literal, explanation) is ComponentResult.Consistent
    }

    override fun retract(decisionLevel: Int) {
        activeRows?.retract()
        while (path.last().first > decisionLevel) path.removeAt(path.lastIndex)
    }

    override fun beforeBranch(context: SearchContext): SearchNodeDisposition {
        if (cancellation()) return SearchNodeDisposition.Indeterminate
        if (resourceStopped) return SearchNodeDisposition.Pause
        if (gapEnabled) {
            updateGlobalBound()
            if (gapBound() != null && !cancellation()) return SearchNodeDisposition.Pause
        }
        if (pause() || (propagateRefutations && budget.funding?.paused == true)) return SearchNodeDisposition.Pause
        if (current.unit != null) {
            if (propagate(context) !is ComponentResult.Consistent) return SearchNodeDisposition.Indeterminate
            if (cancellation()) return SearchNodeDisposition.Indeterminate
            if (pause() || budget.funding?.paused == true) return SearchNodeDisposition.Pause
        }
        if (current.result?.evidence?.claim == SourceClaim.Refutation) return SearchNodeDisposition.Prune
        if (booleanCoordinates.any { context.boolValue(it) == null }) {
            authority.capture?.record(source.atScope(source.scope.copy(condition = current.condition)),
                null, null, null, LinearAuthorityResult())
            val partial = activeRows?.check(current.condition, cancellation, context::consumeCheck, authority.capture)
            if (partial == null) {
                feedback?.consume(source.atScope(source.scope.copy(condition = current.condition)))?.let {
                    onNumericalFeedback?.invoke(it)
                }
                return SearchNodeDisposition.Expand
            }
            feedback?.consume(source.atScope(source.scope.copy(condition = current.condition)),
                paused = partial.paused)?.let { onNumericalFeedback?.invoke(it) }
            if (partial.attempted) observe("numericalPartialChecks")
            if (partial.captureDeclined) observe("numericalPartialIncompleteCaptures")
            if (partial.unchanged) observe("numericalPartialUnchangedStates")
            if (partial.paused) {
                observe("numericalPartialPauses")
                return SearchNodeDisposition.Pause
            }
            linkCapture(source.scope.copy(condition = current.condition))
            partial.evidence?.let {
                current.result = LinearAuthorityResult(evidence = it)
                pending--
                observe("numericalPartialConflicts")
                observe("numericalClosedLeaves")
                return SearchNodeDisposition.Prune
            }
            return SearchNodeDisposition.Expand
        }
        activeRows?.release()
        current.paidBound?.let { paid ->
            current.paidBound = null
            if (paid.scope.condition == current.condition) {
                current.partialBound = strongerLinearBound(current.partialBound, paid)
                if (current.partialBound === paid) {
                    current.enteredPaidBound = paid
                    observe("numericalReliabilityProbeBoundsEntered")
                }
            }
        }
        if (closeCurrentBound()) return SearchNodeDisposition.Prune
        if (inheritBounds && current.result == null && current.split == null && closeInheritedBound()) {
            return SearchNodeDisposition.Prune
        }
        current.result?.let {
            return when {
                it.evidence != null || current.coveredBound != null -> SearchNodeDisposition.Prune
                current.split != null -> SearchNodeDisposition.Expand
                else -> SearchNodeDisposition.Indeterminate
            }
        }
        if (frontierRefutations != null && !current.pending && current.split == null) {
            val parent = path.getOrNull(path.lastIndex - 1)?.second
            val split = parent?.split as? CoverageSplit.Integer
            val changedSide = if (split == null) -1L else when (current) {
                split.below -> CompactRefutation.Side.key(split.coordinate, upper = true)
                split.above -> CompactRefutation.Side.key(split.coordinate, upper = false)
                else -> -1L
            }
            val learned = frontierRefutations.find(current.condition, parent?.frontierRefutationMiss ?: -1L,
                changedSide)
            current.frontierRefutationMiss = frontierRefutations.completeMiss
            if (cancellation()) return SearchNodeDisposition.Indeterminate
            if (learned != null) {
                if (proofLearning == SourceProofLearning.Withheld) {
                    observe("numericalProofLearningWithheld")
                } else {
                    current.result = LinearAuthorityResult(evidence = learned)
                    pending--
                    frontierRefutations.consumed()
                    observe("numericalProofLearningInfeasibleClosure")
                    observe("numericalClosedLeaves")
                    observe("numericalAvoidedQueries")
                    return SearchNodeDisposition.Prune
                }
            }
        }
        if (refutations != null && !current.pending && current.split == null) {
            refutations.find(current.condition, consume = true)?.let { evidence ->
                current.result = LinearAuthorityResult(evidence = evidence)
                pending--
                observe("numericalClosedLeaves")
                observe("numericalAvoidedQueries")
                return SearchNodeDisposition.Prune
            }
            if (cancellation()) return SearchNodeDisposition.Indeterminate
            if (pause()) return SearchNodeDisposition.Pause
        }
        if (!current.pending && !context.consumeCheck()) return SearchNodeDisposition.Indeterminate
        val branch = if (queriedNode === current) checkNotNull(queriedSource) else
            source.atScope(source.scope.copy(condition = current.condition)).also {
                queriedNode = current
                queriedSource = it
            }
        val parent = if (reliability == null) null else path.getOrNull(path.lastIndex - 1)?.second
        val parentSplit = parent?.split as? CoverageSplit.Integer
        val reliabilityParent = parentSplit?.reliabilityParent
        val childFunding = budget.funding.takeIf { reliabilityParent != null }
        val workBefore = childFunding?.spent ?: 0L
        val queried = if (useGuidance && useCuts && pointCuts) authority.advanceWithPointCuts(branch, cancellation)
        else if (useGuidance) authority.advance(branch, cancellation, cuts = useCuts,
            checkedChild = current.enteredPaidBound)
        else authority.check(branch, cancellation)
        if (childFunding != null) current.childQueryWork += childFunding.spent - workBefore
        if (queried.callerAllocationDeclined) {
            allocationStop = TerminationReason.BudgetExhausted
            return SearchNodeDisposition.Pause
        }
        onRetainedProbeOpportunity?.invoke(branch)
        val strongestBound = strongerLinearBound(current.partialBound, queried.bound)
        val result = queried.copy(bound = strongestBound,
            cutBoundFamilies = if (strongestBound != null && strongestBound === current.partialBound) {
                current.partialCutFamilies
            } else queried.cutBoundFamilies)
        for ((stage, count) in result.primalStages) {
            val key = "numerical$stage"
            val previous = observations[key] ?: 0L
            observations[key] = if ("Max" in stage) maxOf(previous, count) else previous + count
        }
        if (result.paused) {
            current.partialBound = result.bound
            current.partialCutFamilies = result.cutBoundFamilies
            if (current === root) rootBound = result.bound
            result.incumbent?.let(::offerWitness)
            feedback?.consume(branch, paused = true)?.let { onNumericalFeedback?.invoke(it) }
            current.pending = true
            observe("numericalLpPauses")
            return SearchNodeDisposition.Pause
        }
        current.pending = false
        current.result = LinearAuthorityResult(evidence = result.evidence, bound = result.bound,
            cutBoundFamilies = result.cutBoundFamilies)
        recordPaidBoundUse(result.bound)
        if (current === root) rootBound = result.bound
        result.incumbent?.let(::offerWitness)
        if (current === root && repairGuidance?.remember(source, result.relaxedPoint, budget, cancellation) == true) {
            observe("numericalRepairGuidancePublished")
        }
        linkCapture(branch.scope)
        val lateBefore = feedback?.lateCollections
        val numericalFeedback = feedback?.consume(branch)?.also { onNumericalFeedback?.invoke(it) }
        val lateFeedback = feedback != null && feedback.lateCollections != lateBefore
        observe("numericalChecks")
        reliability?.let { policy ->
            policy.beginObservation()
            if (parentSplit != null && reliabilityParent != null) {
                policy.observeChild(reliabilityParent, current === parentSplit.below, queried.bound, current.condition,
                    current.childQueryWork)
            }
        }
        result.evidence?.takeIf { it.claim == SourceClaim.Refutation }?.let { refutations?.retain(it) }
        if (result.evidence?.claim == SourceClaim.Refutation) {
            authority.observeCutConsumption(result.cutConflictFamilies, "CONFLICT_PRUNE")
        }
        if (result.evidence?.claim is SourceClaim.Optimal) {
            authority.observeCutConsumption(queried.cutTerminalBoundFamilies, "ATTAINED_OPTIMUM")
        }
        if (result.evidence?.claim is SourceClaim.Limit) {
            authority.observeCutConsumption(queried.cutTerminalBoundFamilies, "LIMIT_CLOSURE")
        }
        if (result.coordinateConflict) observe("numericalCoordinateConflicts")
        if (result.lpConflict) observe("numericalLpConflicts")
        if (result.bound != null) {
            observe("numericalCertifiedBounds")
            val parent = path.getOrNull(path.lastIndex - 1)?.second?.result?.bound?.claim as? SourceClaim.Bound
            val bound = result.bound.claim as SourceClaim.Bound
            val after = (bound.value as SourceValue.Rational).value
            val minimizes = source.scope.objective?.sense == com.eignex.klause.ir.ObjectiveSense.MINIMIZE
            val incumbentPoint = incumbent()
            val standing = incumbentPoint?.second
            if (result.evidence == null) {
                val reachesIncumbent = standing != null &&
                    if (minimizes) after >= standing else after <= standing
                val comparison = when {
                    standing == null -> "WithoutIncumbent"
                    reachesIncumbent -> "ReachingIncumbent"
                    else -> "ShortOfIncumbent"
                }
                observe("numericalBounds$comparison")
                if (result.cutBoundFamilies.isNotEmpty()) observe("numericalCutBounds$comparison")
                if (reachesIncumbent) {
                    if (incumbentPoint?.first?.coupledCapacityWitness == true) {
                        observeCoupledCycleUse("numericalCoupledCycleBoundUses")
                    }
                    if (result.split != null) observe("numericalIncumbentDominatedSplits")
                    current.coveredBound = result.bound
                    current.coveredCutFamilies = result.cutBoundFamilies
                    authority.observeCutConsumption(result.cutBoundFamilies, "BOUND_PRUNE")
                    observe("numericalIncumbentBoundClosures")
                }
            }
            if (parent != null) {
                val before = (parent.value as SourceValue.Rational).value
                if (if (minimizes) after > before else after < before) observe("numericalChildBoundGains")
            }
        }
        if (result.evidence != null || current.coveredBound != null) {
            observe("numericalClosedLeaves")
            pending--
        } else if (result.split == null) {
            observe("numericalUnavailableGuidance")
        }
        if (gapBound() != null && !cancellation()) return SearchNodeDisposition.Pause
        if (result.evidence?.claim is SourceClaim.Ray) {
            ray = checked(result.evidence.claim, SourceDerivation.SourceRay)
            return SearchNodeDisposition.Indeterminate
        }
        if (resourceStopped && pending > 0L) return SearchNodeDisposition.Pause
        if (current.coveredBound != null) return SearchNodeDisposition.Prune
        result.split?.let { (coordinate, threshold) ->
            val row = aggregateBranches?.propose(branch, cancellation)
            if (row != null && reserveSplit(256L + 128L * row.supportSize, required = false)) {
                current.split = CoverageSplit.Aggregate(row, current.condition)
                observe("numericalAggregateSplits")
                return if (resourceStopped) SearchNodeDisposition.Pause else SearchNodeDisposition.Expand
            }
            val historical = if (useHistoricalAdvice && result.objectiveRelaxationSplit && queried.bound != null) {
                reliability?.recommend(result.fractional)
            } else null
            val paid = if (useCutoffProbes && reliability != null && historical == null &&
                result.objectiveRelaxationSplit && queried.bound != null && !pause()
            ) {
                reliability.probe(
                    result.fractional, queried.bound, current.condition, probeCutoff,
                ) { candidate, allowance, minimumGain, report ->
                    authority.checkDirectionalBounds(
                        branch, useCuts, candidate, allowance, cancellation,
                        minimumGain = minimumGain,
                        onProjection = { stage, count -> observe("numericalReliabilityProbe" + stage, count) },
                        observe = report,
                    )
                }
            } else null
            val recommended = historical ?: paid?.candidate
            if (reliability != null && cancellation()) return SearchNodeDisposition.Indeterminate
            val applyReliability = recommended != null && reliabilityBranching == SourceReliabilityBranching.Automatic
            val candidate = if (applyReliability) recommended
            else if (supportBranching != null && numericalFeedback != null)
                supportBranching.select(numericalFeedback, result.fractional, cancellation)
            else result.fractional.firstOrNull()
            val selected = candidate?.floorSplit() ?: (coordinate to threshold)
            if (supportBranching != null && lateFeedback && candidate != result.fractional.firstOrNull()) {
                observe("numericalSupportLateSelections")
            }
            if (!reserveSplit()) return SearchNodeDisposition.Pause
            current.split = CoverageSplit.Integer(selected.first, selected.second, current.condition).also { split ->
                if (candidate != null && result.objectiveRelaxationSplit) {
                    split.reliabilityParent = reliability?.parent(candidate, queried.bound, current.condition)
                }
                if (recommended != null) split.appliedReliability = applyReliability
                if (paid != null) {
                    split.paidAdvice = true
                    if (applyReliability) {
                        split.below.paidBound = paid.split.below
                        split.above.paidBound = paid.split.above
                    }
                }
            }
            if (preferCapacityClosure != null && selected.second.isZero && current.capacityClosures < 2) {
                val value = result.fractional.firstOrNull { it.first == selected.first }?.second
                current.canPreferCapacityClosure = value != null && value + value <= BigFraction.ONE
            }
            observe("numericalFractionalSplits")
            return if (resourceStopped || (propagateRefutations && budget.funding?.paused == true))
                SearchNodeDisposition.Pause
            else SearchNodeDisposition.Expand
        }
        if (result.evidence != null) return SearchNodeDisposition.Prune
        val guarded = branch.premises.values.filter { it.integerPins.isNotEmpty() }
        if (guarded.isEmpty()) return SearchNodeDisposition.Indeterminate
        val integerBounds = branch.integerPinBounds(current.condition, cancellation)
            ?: return SearchNodeDisposition.Indeterminate
        for (premise in guarded) {
            if (cancellation()) return SearchNodeDisposition.Indeterminate
            if (premise.guards.any { (id, value) -> current.condition.bools[id] != value }) continue
            integerBounds.split(premise.integerPins)?.let { (coordinate, threshold) ->
                if (!reserveSplit()) return SearchNodeDisposition.Pause
                current.split = CoverageSplit.Integer(coordinate, threshold, current.condition)
                observe("numericalIndicatorSplits")
                return if (resourceStopped || (propagateRefutations && budget.funding?.paused == true))
                    SearchNodeDisposition.Pause
                else SearchNodeDisposition.Expand
            }
        }
        return SearchNodeDisposition.Indeterminate
    }

    private fun offerWitness(sample: Sample) {
        if (current.capacityClosures > 0) sample.capacityBranchWitness = true
        val guideCutoff = if (onGroupWitness != null) path.asReversed().firstNotNullOfOrNull { it.second.guideCutoff }
        else null
        if (guideCutoff != null) onGroupWitness?.invoke(sample, guideCutoff) else onIncumbent(sample)
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        (current.split as? CoverageSplit.Aggregate)?.let { split ->
            return listOf(true, false).map { SearchDecision.Theory(AggregateAlternative(split.row, it)) }
        }
        val split = current.split as? CoverageSplit.Integer ?: return null
        val ordinaryUpper = if (guideIncumbent && !cancellation() &&
            (budget.funding?.availableWork ?: Long.MAX_VALUE) > 1L) {
            budget.observe(preparation = 1L)
            incumbent()?.first?.let { sample ->
                val column = split.coordinate.id
                if (column !in 0 until sample.numIntVars) return@let false
                if (sample.coupledCapacityWitness) {
                    if (split.appliedReliability == true ||
                        coupledCycleChangedColumn?.invoke(sample, column) == false
                    ) return@let false
                    observe("numericalCoupledCycleGuideUses")
                }
                val upper = BigFraction.of(sample.exactIntValue(column), BIG_ONE) > split.threshold
                if (upper && sample.coupledCapacityWitness) observeCoupledCycleUse("numericalCoupledCycleGuideUpper")
                upper
            } ?: false
        } else false
        if (ordinaryUpper) observe("numericalIncumbentBranchPreferences")
        // Fund the exact split before the optional branch-order setup.
        val atom = if (propagateRefutations) {
            integerAtom(context, split.coordinate, split.threshold) ?: return null
        } else null
        val preferClosure = ordinaryUpper && current.canPreferCapacityClosure && current.capacityClosures < 2 &&
            preferCapacityClosure?.invoke(split.coordinate) == true
        if (preferClosure) {
            val guided = split.below
            if (guided.capacityClosures <= current.capacityClosures) observe("numericalCapacityGuidedBranches")
            guided.capacityClosures = maxOf(guided.capacityClosures, current.capacityClosures + 1)
        }
        val group = if (preferClosure || split.appliedReliability == true) null
        else groupPreference?.invoke(current.condition, split.coordinate, split.threshold)
        if (group != null) {
            val child = if (group.first) split.above else split.below
            child.guideCutoff = group.second
            split.guidedFirst = true
            observe("numericalPrivateGroupPreferredBranches")
        }
        val preferUpper = group?.first ?: (ordinaryUpper && !preferClosure)
        atom?.alternatives()?.let { return if (preferUpper) it.asReversed() else it }
        return (if (preferUpper) listOf(false, true) else listOf(true, false)).map {
            SearchDecision.Theory(IntegerAlternative(split.coordinate, split.threshold, it))
        }
    }

    private fun closeCurrentBound(): Boolean {
        if (current.split != null || current.coveredBound != null || current.result?.evidence != null) return false
        val retained = current.result
        val bound = retained?.bound ?: current.partialBound ?: return false
        val value = ((bound.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value ?: return false
        val (sample, standing) = incumbent() ?: return false
        val minimizes = source.scope.objective?.sense == com.eignex.klause.ir.ObjectiveSense.MINIMIZE
        if (if (minimizes) value < standing else value > standing) return false
        val families = current.cutFamilies(bound)
        if (retained == null) {
            authority.invalidateGuidance()
            current.result = LinearAuthorityResult(bound = bound, cutBoundFamilies = families)
            observe("numericalPartialBoundClosures")
        }
        current.pending = false
        current.coveredBound = bound
        current.coveredCutFamilies = families
        if (retained == null && current.enteredPaidBound === bound) {
            observe("numericalReliabilityProbeCutoffClosures")
        }
        recordPaidBoundUse(bound)
        authority.observeCutConsumption(families, "BOUND_PRUNE")
        pending--
        if (sample.coupledCapacityWitness) observeCoupledCycleUse("numericalCoupledCycleBoundUses")
        observe("numericalIncumbentBoundClosures")
        observe("numericalClosedLeaves")
        return true
    }

    private fun recordPaidBoundUse(bound: SourceEvidence?) {
        val paid = current.enteredPaidBound ?: return
        if (paid === bound) observe("numericalReliabilityProbeBoundsConsumed")
        current.enteredPaidBound = null
    }

    private fun closeInheritedBound(): Boolean {
        val (sample, standing) = incumbent() ?: return false
        val minimizes = source.scope.objective?.sense == com.eignex.klause.ir.ObjectiveSense.MINIMIZE
        for (index in path.lastIndex - 1 downTo 0) {
            if (cancellation()) return false
            val ancestor = path[index].second
            val inherited = ancestor.coveredBound ?: ancestor.result?.bound ?: ancestor.partialBound ?: continue
            val claim = inherited.claim as? SourceClaim.Bound ?: continue
            val value = (claim.value as? SourceValue.Rational)?.value ?: continue
            if (if (minimizes) value < standing else value > standing) continue
            val scope = source.scope.copy(condition = current.condition)
            val retainedCutoff = ancestor.checkedCutoff
            val evidence = inheritedCutoff(ancestor, inherited, scope) ?: continue
            if (cancellation()) return false
            authority.invalidateGuidance()
            current.pending = false
            current.result = LinearAuthorityResult(bound = evidence)
            current.coveredBound = evidence
            current.coveredCutFamilies = ancestor.cutFamilies(inherited)
            authority.observeCutConsumption(current.coveredCutFamilies, "INHERITED_BOUND_PRUNE")
            pending--
            if (sample.coupledCapacityWitness) observeCoupledCycleUse("numericalCoupledCycleBoundUses")
            observe("numericalInheritedBoundClosures")
            if (evidence.derivation === retainedCutoff) observe("numericalInheritedCutoffProofReuses")
            observe("numericalClosedLeaves")
            return true
        }
        return false
    }

    private fun inheritedCutoff(owner: CoverageNode, bound: SourceEvidence, scope: SourceScope): SourceEvidence? {
        val original = bound.scope
        if (scope.revision != original.revision || scope.objective != original.objective ||
            !scope.condition.implies(original.condition)
        ) return null
        val checked = owner.checkedCutoff
        if (checked?.evidence === bound) return SourceEvidence(scope, bound.claim, checked)
        if (SourceEvidenceVerifier(proofSource.atScope(original)).verify(bound, cancellation) ==
            SourceEvidenceCheck.Checked
        ) {
            val imported = SourceBoundImport(bound)
            owner.checkedCutoff = imported
            return SourceEvidence(scope, bound.claim, imported)
        }
        if (cancellation()) return null
        val evidence = SourceEvidence(scope, bound.claim, bound.derivation)
        return evidence.takeIf {
            SourceEvidenceVerifier(proofSource.atScope(scope)).verify(it, cancellation) == SourceEvidenceCheck.Checked
        }
    }

    fun completed(): SourceEvidence? {
        ray?.let { return it }
        val leaves = root.completedLeaves() ?: return null
        val bound = root.proof(strict = false) ?: return null
        incumbent()?.let { (sample, value) ->
            val optimum = checked(SourceClaim.Optimal(sample, SourceValue.Rational(value)),
                SourceDerivation.Optimum(SourceDerivation.SourceWitness, bound))
            if (optimum != null) {
                rootBound = checked(SourceClaim.Bound(value), bound)
                return optimum
            }
        }
        val feasible = leaves.mapNotNull { it.evidence }.filter { it.claim != SourceClaim.Refutation }
        if (feasible.isEmpty()) return if (leaves.all { it.evidence?.claim == SourceClaim.Refutation }) {
            checked(SourceClaim.Refutation, bound)
        } else null
        fun value(evidence: SourceEvidence): BigFraction = when (val claim = evidence.claim) {
            is SourceClaim.Optimal -> (claim.value as SourceValue.Rational).value
            is SourceClaim.Limit -> (claim.value as SourceValue.Rational).value
            else -> error("a covered linear branch must have an optimum or limit")
        }
        val minimizes = source.scope.objective?.sense == com.eignex.klause.ir.ObjectiveSense.MINIMIZE
        val best = feasible.reduce { left, right ->
            if (if (minimizes) value(left) <= value(right) else value(left) >= value(right)) left else right
        }
        checked(SourceClaim.Bound(value(best)), bound)?.let { rootBound = it }
        val optimum = feasible.firstOrNull { it.claim is SourceClaim.Optimal && value(it) == value(best) }
        return if (optimum != null) {
            val claim = optimum.claim as SourceClaim.Optimal
            checked(claim, SourceDerivation.Optimum(SourceDerivation.SourceWitness, bound))
        } else {
            val claim = best.claim as SourceClaim.Limit
            val approach = best.derivation as LinearApproach
            checked(claim, LinearApproach(approach.endpoint, root.proof(strict = true) ?: return null))
        }
    }

    private fun checked(claim: SourceClaim, proof: SourceDerivation): SourceEvidence? {
        val evidence = SourceEvidence(source.scope, claim, proof)
        val verification = if (aggregateBranches == null) cancellation else ExecutionControl {
            budget.funding?.charge(1L)
            observe("numericalAggregateCoverageWork")
            cancellation() || budget.funding?.exhausted == true
        }
        return evidence.takeIf {
            SourceEvidenceVerifier(proofSource).verify(it, verification) == SourceEvidenceCheck.Checked
        }
    }
}

private const val MAX_RETAINED_COVERAGE_BYTES = 512L * 1024L * 1024L

private data class IntegerAlternative(
    val coordinate: SourceCoordinate, val threshold: BigFraction, val upper: Boolean,
) : SearchTheoryDecision

private data class AggregateAlternative(val row: SourceInequality, val upper: Boolean) : SearchTheoryDecision

private class CoverageNode(val condition: SourceCondition) {
    var frontierRefutationMiss = -1L
    var assertion: SearchDecision? = null
    var unit: RegisteredTheoryDecision? = null
    var split: CoverageSplit? = null
    var result: LinearAuthorityResult? = null
    var coveredBound: SourceEvidence? = null
    var checkedCutoff: SourceBoundImport? = null
    var pending: Boolean = false
    var canPreferCapacityClosure = false
    var capacityClosures = 0
    var guideCutoff: BigFraction? = null
    var partialBound: SourceEvidence? = null
    var paidBound: SourceEvidence? = null
    var enteredPaidBound: SourceEvidence? = null
    var childQueryWork = 0L
    var partialCutFamilies: Set<CutFamily> = emptySet()
    var coveredCutFamilies: Set<CutFamily> = emptySet()

    fun cutFamilies(bound: SourceEvidence): Set<CutFamily> = when {
        bound === coveredBound -> coveredCutFamilies
        bound === result?.bound -> result?.cutBoundFamilies.orEmpty()
        bound === partialBound -> partialCutFamilies
        else -> emptySet()
    }

    fun boundCoverage(inherited: SourceEvidence?, minimizes: Boolean, cancellation: ExecutionControl): BoundCoverage? {
        if (cancellation()) return null
        fun value(evidence: SourceEvidence): BigFraction =
            ((evidence.claim as SourceClaim.Bound).value as SourceValue.Rational).value
        val bound = listOfNotNull(inherited, coveredBound, result?.bound, partialBound).reduceOrNull { left, right ->
            if (if (minimizes) value(left) >= value(right) else value(left) <= value(right)) left else right
        }
        val children = split
        if (children != null) {
            val below = children.below.boundCoverage(bound, minimizes, cancellation) ?: return null
            val above = children.above.boundCoverage(bound, minimizes, cancellation) ?: return null
            val selected = listOfNotNull(below.value, above.value).reduceOrNull { left, right ->
                if (if (minimizes) left <= right else left >= right) left else right
            }
            val proof = when (children) {
                is CoverageSplit.Boolean -> SourceDerivation.BooleanSplit(children.id, below.proof, above.proof)
                is CoverageSplit.Integer -> SourceDerivation.IntegerSplit(children.coordinate,
                    children.threshold, below.proof, above.proof)
                is CoverageSplit.Aggregate -> SourceIntegerAggregateSplit(children.row, below.proof, above.proof)
            }
            return BoundCoverage(selected, proof)
        }
        val terminal = result?.evidence
        if (terminal?.claim == SourceClaim.Refutation) return BoundCoverage(null, terminal.derivation)
        return bound?.let { BoundCoverage(value(it), it.derivation) }
    }

    fun completedLeaves(): List<LinearAuthorityResult>? {
        val children = split
        if (children != null) {
            val below = children.below.completedLeaves() ?: return null
            val above = children.above.completedLeaves() ?: return null
            return below + above
        }
        return result?.takeIf { it.evidence != null || coveredBound != null }?.let(::listOf)
    }

    fun proof(strict: Boolean): SourceDerivation? {
        coveredBound?.let { return it.derivation }
        val children = split
        if (children != null) {
            val below = children.below.proof(strict) ?: return null
            val above = children.above.proof(strict) ?: return null
            return when (children) {
                is CoverageSplit.Boolean -> SourceDerivation.BooleanSplit(children.id, below, above)
                is CoverageSplit.Integer -> SourceDerivation.IntegerSplit(children.coordinate,
                    children.threshold, below, above)
                is CoverageSplit.Aggregate -> SourceIntegerAggregateSplit(children.row, below, above)
            }
        }
        val evidence = result?.evidence ?: return null
        return when (val claim = evidence.claim) {
            SourceClaim.Refutation -> evidence.derivation
            is SourceClaim.Optimal -> (evidence.derivation as SourceDerivation.Optimum).bound
            is SourceClaim.Limit -> if (strict) (evidence.derivation as LinearApproach).strictBound
            else result?.bound?.derivation
            else -> null
        }
    }
}

private class BoundCoverage(val value: BigFraction?, val proof: SourceDerivation)

private sealed class CoverageSplit(below: SourceCondition, above: SourceCondition) {
    val below = CoverageNode(below)
    val above = CoverageNode(above)
    class Boolean(val id: Int, condition: SourceCondition) : CoverageSplit(
        condition.pin(id, false), condition.pin(id, true))
    class Aggregate(val row: SourceInequality, condition: SourceCondition) :
        CoverageSplit(condition.integerBound(row), condition.integerBound(row.adjacentIntegerAbove()))
    class Integer(val coordinate: SourceCoordinate, val threshold: BigFraction, condition: SourceCondition) :
        CoverageSplit(condition.bound(coordinate, threshold, true),
            condition.bound(coordinate, threshold + BigFraction.ONE, false)) {
        var reliabilityParent: LinearReliabilityBranching.Parent? = null
        var appliedReliability: kotlin.Boolean? = null
        var paidAdvice = false
        var guidedFirst = false
    }
}
