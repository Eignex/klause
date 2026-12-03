package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.optimization.LinearActiveRows
import com.eignex.klause.lp.optimization.LinearApproach
import com.eignex.klause.lp.optimization.LinearAuthority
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
import com.eignex.klause.solver.search.explainFlatAtoms
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.MutableLongObjectMap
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
    private val guideIncumbent: Boolean = false,
    private val proofLearning: SourceProofLearning = SourceProofLearning.Disabled,
    nameLearnedBranches: Boolean = false,
    private val trailLearnedUnits: Boolean = false,
    wholeLearnedRegionsOnly: Boolean = false,
    private val preferCapacityClosure: ((SourceCoordinate) -> Boolean)? = null,
) : SearchBrancher, SearchBranchProposal, SearchNodePolicy, AutoCloseable {
    private val learnedBranchNames =
        if (nameLearnedBranches && !propagateRefutations) {
            MutableIntObjectMap<MutableMap<BigFraction, SearchTheoryAtom>>()
        } else null
    private var branchNameContext: SearchContext? = null

    override val branchKind: SearchBranchKind get() = SearchBranchKind.Arithmetic
    private val nameIntegerBranches = propagateRefutations || nameLearnedBranches
    private val booleanCoordinates = source.coordinates.asSequence()
        .filter { it.kind == SourceCoordinate.Kind.Boolean }.map { it.id }.toList().toIntArray()
    private val gapEnabled = gap != null ||
        (useSourceGap && gapTolerance?.isExact == false)

    private val aggregateBranches = if (aggregateBranching && !useActiveRows && !composeBooleanBranches &&
        !useRefutationReuse &&
        !propagateRefutations) LinearAggregateBranches(budget) else null

    private val ownsAuthority = borrowedAuthority == null
    private val guidancePolicy = SparseSourceLpPolicy().let {
        if (inheritBounds && !useActiveRows && !pointCuts) {
            it.copy(certificate = it.certificate.copy(reuseAdmittedMatrix = true))
        } else it
    }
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
    }, retainLp = true, guidancePolicy = guidancePolicy, aggregateCuts = aggregateCuts)
    private val initialCutObservations = authority.cutObservations()
    private val activeRows = if (useActiveRows || composeBooleanBranches)
        LinearActiveRows(source, budget, composeBranches = composeBooleanBranches) else null
    private val refutations = if (useRefutationReuse || propagateRefutations)
        LinearRefutationReuse(source, budget, cancellation) else null
    private val learning = budget.funding?.takeIf {
        proofLearning != SourceProofLearning.Disabled && borrowedAuthority == null && refutations == null &&
            source.coordinates.any { it.kind == SourceCoordinate.Kind.Integer }
    }?.let {
        LinearProofLearning(source, budget, it, cancellation, wholeLearnedRegionsOnly,
            twoBoundsOnly = wholeLearnedRegionsOnly,
            traceRetained = if (wholeLearnedRegionsOnly) ::traceProofRetention else null, observe = ::observe)
    }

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

    fun captureTo(journal: LinearAuthorityCapture) {
        authority.capture = journal
        feedback?.attach(authority)
    }

    override fun close() {
        learnedBranchNames?.clear()
        branchNameContext = null
        activeRows?.close()
        feedback?.detach(authority)
        refutations?.clear()
        learning?.clear()
        if (ownsAuthority) authority.close()
    }
    private val root = CoverageNode(source.scope.condition)
    private val path = arrayListOf(0 to root)
    private val current: CoverageNode get() = path.last().second
    private var proofTraceNode = 0L
    private var proofTraceUse = 0L

    fun inheritLearnedOrder(decision: SearchDecision): Boolean {
        val alternative = (decision as? SearchDecision.Theory)?.decision
        val upper = when (alternative) {
            is IntegerAlternative -> alternative.upper
            is RegisteredTheoryDecision -> (alternative.payload as? SourceBoundPredicate)?.sourceBound?.upper
            else -> null
        } ?: return false
        val split = current.split as? CoverageSplit.Integer ?: return false
        val child = if (upper) split.below else split.above
        return child.learnedUnitSurvivor.also {
            if (it) observe("numericalProofPriorityReused")
        }
    }
    private var queriedNode: CoverageNode? = null
    private var queriedSource: SourceProofContext? = null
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
    var resourceStop: TerminationReason? = null
        private set
    private val resourceStopped: Boolean get() = budget.funding?.exhausted == true || resourceStop != null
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
            ?: emptyMap()) + refutations?.observations().orEmpty() + learning?.observations().orEmpty()

    private fun observe(stage: String) {
        observations[stage] = (observations[stage] ?: 0L) + 1L
    }

    private fun proofTracePath(): String = buildString {
        for (index in path.indices) {
            val node = path[index].second
            if (node.proofTraceNode == 0L) node.proofTraceNode = ++proofTraceNode
            if (index > 0) append('.')
            append(node.proofTraceNode)
        }
    }

    private fun traceProofRetention(entry: Long, work: Long) {
        if (entry > MAX_PROOF_TRACE_EVENTS) {
            observe("numericalProofTraceDropped")
            return
        }
        observations["numericalProofTraceRetained@$entry@${proofTracePath()}"] = work
    }

    private fun traceProofUse(match: LinearProofLearning.Match, withheld: Boolean) {
        if (match.traceEntry == 0L) return
        val use = ++proofTraceUse
        if (use > MAX_PROOF_TRACE_EVENTS || match.traceEntry > MAX_PROOF_TRACE_EVENTS) {
            observe("numericalProofTraceDropped")
            return
        }
        val mode = if (withheld) "Withheld" else "Consumed"
        val validation = if (match.traceCached) "Cached" else "Checked"
        observations["numericalProofTraceUse@$use@${match.traceEntry}@${proofTracePath()}@$mode@$validation"] =
            match.traceCheckWork
        if (withheld) current.proofTraceQuery = use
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
            if (required) resourceStop = TerminationReason.RepresentationDeclined
            return false
        }
        val bytes = fixedBytes + 256L * restrictions
        if (budget.funding?.reserveAllocation(bytes) == false) {
            if (required) resourceStop = TerminationReason.BudgetExhausted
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
                if (nameIntegerBranches) {
                    if (!source.containsCoordinate(SourceCoordinate(SourceCoordinate.Kind.Boolean, id)) ||
                        current.condition.booleanValue(id) == Lit.isPositive(decision.literal)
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
        if (!propagateRefutations && !trailLearnedUnits) return ComponentResult.Consistent
        while (!cancellation()) {
            val node = current
            val replay = node.unit
            if (pause() && (replay == null || !trailLearnedUnits)) break
            if (replay != null) {
                val cached = replay.explanation?.takeIf { activeUnitExplanation(context, replay.decision, it) }
                val explanation = cached ?: unitExplanation(context, replay.decision, replay = true)
                if (explanation == null || !applyUnit(context, replay.decision, explanation)) {
                    if (cancellation() || budget.funding?.paused == true) break
                    return ComponentResult.Indeterminate
                }
                if (cached != null) {
                    observe("numericalProofCachedExplanationReplays")
                    if (replay.scoped) observe("numericalProofScopedTrailReplays")
                }
                observe(if (trailLearnedUnits) "numericalProofTrailReplays" else "numericalRefutationUnitReplays")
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
            node.unit = CoverageUnit(survivor, null)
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
        context: SearchContext, conclusion: RegisteredTheoryDecision, replay: Boolean = false,
    ): SearchExplanation? {
        val funding = budget.funding
        val completingReplay = replay && trailLearnedUnits
        if (path.size > 4096 || cancellation() || (!completingReplay && funding?.paused == true)) return null
        val work = 1L + path.size
        val bytes = 144L + 32L * path.size
        if (trailLearnedUnits && funding != null) {
            // A replay must restore the frontier path atomically within the cumulative allowance.
            val availableWork = if (completingReplay) funding.remainingWork else funding.availableWork
            if (work >= availableWork || bytes >= funding.remainingAllocation) {
                if (completingReplay) resourceStop = TerminationReason.BudgetExhausted
                return null
            }
        }
        budget.observe(conflictCertification = work)
        funding?.charge(0L, bytes)
        if (cancellation() || (!completingReplay && funding?.paused == true)) return null
        val explanation = context.explainFlatAtoms(SearchDecision.Theory(conclusion), path.lastIndex) { index ->
            if (index and 255 == 0 && cancellation()) null
            else path[path.lastIndex - index].second.assertion
        }
        return explanation.takeUnless { cancellation() }
    }

    private fun scopedUnitExplanation(
        context: SearchContext, conclusion: RegisteredTheoryDecision, required: SourceCondition,
        missing: LinearProofLearning.Restriction,
    ): SearchExplanation? {
        val funding = budget.funding ?: return null
        val opening = source.scope.condition
        val work = 1L + required.coordinateRestrictionCount + required.integerRowStorageEntries
        val bytes = 144L + 64L * required.coordinateRestrictionCount
        // Leave the full-prefix reason affordable if no smaller named reason can be completed.
        val attemptAndFallbackWork = work + required.coordinateRestrictionCount + 2L * path.size
        val attemptAndFallbackBytes = bytes + 144L + 32L * path.size
        if (path.lastIndex == 0 || cancellation() || attemptAndFallbackWork >= funding.availableWork ||
            attemptAndFallbackBytes >= funding.remainingAllocation) return null
        budget.observe(conflictCertification = work)
        if (!opening.impliesBooleanAndRows(required)) return null
        funding.charge(0L, bytes)
        val needed = MutableLongObjectMap<BigFraction>()
        fun side(coordinate: SourceCoordinate, upper: Boolean): Long =
            2L * coordinate.id + if (upper) 1L else 0L
        fun entails(actual: BigFraction, endpoint: BigFraction, upper: Boolean): Boolean =
            if (upper) actual <= endpoint else actual >= endpoint
        required.forEachNumericBound { coordinate, endpoint, upper ->
            val root = opening.boundValue(coordinate, upper)
            if (root != null && entails(root, endpoint, upper)) return@forEachNumericBound
            if (coordinate.kind != SourceCoordinate.Kind.Integer) return null
            // The conclusion negates the excluded integer side, so it supplies that side in the refutation.
            if (coordinate == missing.coordinate && upper == missing.upper &&
                entails(missing.endpoint, endpoint, upper)) return@forEachNumericBound
            needed.put(side(coordinate, upper), endpoint)
        }
        val premises = ArrayList<SearchDecision>(needed.size)
        for (index in path.lastIndex downTo 1) {
            if (needed.size == 0) break
            if (cancellation() || funding.availableWork <= 1L) return null
            budget.observe(conflictCertification = 1L)
            val split = path[index - 1].second.split as? CoverageSplit.Integer ?: continue
            val child = path[index].second
            val upper = child === split.below
            if (!upper && child !== split.above) continue
            val key = side(split.coordinate, upper)
            val endpoint = needed[key] ?: continue
            val actual = if (upper) split.threshold else split.threshold + BigFraction.ONE
            if (!entails(actual, endpoint, upper)) continue
            premises += child.assertion ?: continue
            needed.remove(key)
        }
        if (needed.size != 0 || premises.size >= path.lastIndex || cancellation() ||
            premises.size.toLong() >= funding.availableWork) return null
        budget.observe(conflictCertification = premises.size.toLong())
        return context.explainFlatAtoms(SearchDecision.Theory(conclusion), premises.size, premises::get)
            ?.takeUnless { cancellation() }
    }

    private fun activeUnitExplanation(
        context: SearchContext, conclusion: RegisteredTheoryDecision, explanation: SearchExplanation,
    ): Boolean {
        val literals = explanation.literals
        if (literals.firstOrNull() != conclusion.literal || cancellation() || resourceStopped) {
            return false
        }
        val work = 1L + literals.size
        if (budget.funding?.let { work >= it.remainingWork } == true) return false
        budget.observe(conflictCertification = work)
        for (index in 1 until literals.size) {
            if (index and 255 == 0 && cancellation()) return false
            val literal = literals[index]
            if (context.boolValue(Lit.variable(literal)) != !Lit.isPositive(literal)) return false
        }
        return !cancellation()
    }

    private fun integerAtom(
        context: SearchContext, coordinate: SourceCoordinate, threshold: BigFraction,
    ): SearchTheoryAtom? {
        val funding = budget.funding
        val names = learnedBranchNames
        if (cancellation() || funding?.paused == true || (names != null && funding?.availableWork == 1L)) return null
        // Registration is atomic; a spent grant pauses before the next node can query the source.
        budget.observe(conflictCertification = 1L)
        if (names != null && branchNameContext !== context) {
            names.clear()
            branchNameContext = context
        }
        val thresholds = names?.get(coordinate.id)
        thresholds?.get(threshold)?.let {
            if (cancellation()) return null
            observe("numericalProofReusedBranchNames")
            return it
        }
        if (names != null && funding != null && funding.remainingAllocation <= 384L) return null
        funding?.charge(0L, 384L)
        if (cancellation()) return null
        val atom = SourceBoundAtom.integerSplit(context,
            listOf(SourceBoundTerm(SearchIntValue(coordinate.id), BigFraction.ONE)), threshold) ?: return null
        if (names != null) {
            val bytes = if (thresholds == null) 192L else 64L
            if (funding == null || (bytes < funding.remainingAllocation && funding.reserveAllocation(bytes))) {
                val stored = thresholds ?: HashMap<BigFraction, SearchTheoryAtom>().also {
                    names.put(coordinate.id, it)
                }
                stored[threshold] = atom
            }
        }
        return atom
    }

    private fun applyUnit(
        context: SearchContext, survivor: RegisteredTheoryDecision, explanation: SearchExplanation,
    ): Boolean {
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
        if (pause() || (nameIntegerBranches && budget.funding?.paused == true)) return SearchNodeDisposition.Pause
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
        if (closeCurrentBound()) return SearchNodeDisposition.Prune
        if (inheritBounds && current.result == null && current.split == null && closeInheritedBound()) {
            return SearchNodeDisposition.Prune
        }
        current.result?.let {
            return when {
                it.evidence != null || current.coveredBound != null -> SearchNodeDisposition.Prune
                current.split != null -> splitDisposition()
                else -> SearchNodeDisposition.Indeterminate
            }
        }
        val deferredUnit = if (learning != null && !current.pending && current.split == null) {
            val learned = learning.offer(current.condition, allowUnit = !current.learnedUnitSurvivor,
                deferUnits = !trailLearnedUnits) {
                incumbent()?.second
            }
            if (cancellation()) return SearchNodeDisposition.Indeterminate
            if (learned is LinearProofLearning.Match) {
                applyLearned(learned, context)?.let { return it }
                null
            } else learned as? LinearProofLearning.DeferredUnit
        } else null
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
        val traceQuery = current.proofTraceQuery
        val traceFunding = budget.funding.takeIf { traceQuery != 0L }
        val traceStart = traceFunding?.spent ?: 0L
        val queried = if (useGuidance && useCuts && pointCuts) authority.advanceWithPointCuts(branch, cancellation)
        else if (useGuidance) authority.advance(branch, cancellation, cuts = useCuts)
        else authority.check(branch, cancellation)
        if (traceFunding != null) {
            val key = "numericalProofTraceQuery@$traceQuery"
            observations[key] = (observations[key] ?: 0L) + (traceFunding.spent - traceStart)
            if (!queried.paused && !queried.callerAllocationDeclined) {
                observations["numericalProofTraceQueryCompleted@$traceQuery"] = 1L
                current.proofTraceQuery = 0L
            }
        }
        if (queried.callerAllocationDeclined) {
            resourceStop = TerminationReason.BudgetExhausted
            return SearchNodeDisposition.Pause
        }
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
        result.evidence?.takeIf { it.claim == SourceClaim.Refutation }?.let {
            refutations?.retain(it)
            learning?.retain(it)
        }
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
            val standing = incumbent()?.second
            val reachesIncumbent = standing != null &&
                if (minimizes) after >= standing else after <= standing
            if (result.evidence == null) {
                val comparison = when {
                    standing == null -> "WithoutIncumbent"
                    reachesIncumbent -> "ReachingIncumbent"
                    else -> "ShortOfIncumbent"
                }
                observe("numericalBounds$comparison")
                if (result.cutBoundFamilies.isNotEmpty()) observe("numericalCutBounds$comparison")
                if (reachesIncumbent) {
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
                return splitDisposition()
            }
            val candidate = if (supportBranching != null && numericalFeedback != null)
                supportBranching.select(numericalFeedback, result.fractional, cancellation)
            else result.fractional.firstOrNull()
            val selected = candidate?.floorSplit() ?: (coordinate to threshold)
            if (supportBranching != null && lateFeedback && candidate != result.fractional.firstOrNull()) {
                observe("numericalSupportLateSelections")
            }
            if (!reserveSplit()) return SearchNodeDisposition.Pause
            val split = CoverageSplit.Integer(selected.first, selected.second, current.condition)
            current.split = split
            if (preferCapacityClosure != null && selected.second.isZero && current.capacityClosures < 2) {
                val value = result.fractional.firstOrNull { it.first == selected.first }?.second
                current.canPreferCapacityClosure = value != null && value + value <= BigFraction.ONE
            }
            observe("numericalFractionalSplits")
            if (deferredUnit != null && result.evidence == null) {
                val restriction = deferredUnit.restriction
                if (restriction.coordinate == split.coordinate && restriction.splitThreshold == split.threshold) {
                    observe("numericalProofUnitMatchesOrdinarySplit")
                    deferredUnit.check()?.let { applyLearned(it, context, split) }?.let { return it }
                } else observe("numericalProofUnitOutsideOrdinarySplit")
            }
            return splitDisposition()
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
                return splitDisposition()
            }
        }
        return SearchNodeDisposition.Indeterminate
    }

    private fun splitDisposition(): SearchNodeDisposition {
        if (resourceStopped) return SearchNodeDisposition.Pause
        if (nameIntegerBranches && current.split is CoverageSplit.Integer && budget.funding?.paused == true) {
            observe("numericalNamedSplitGrantPauses")
            return SearchNodeDisposition.Pause
        }
        return SearchNodeDisposition.Expand
    }

    private fun applyLearned(
        match: LinearProofLearning.Match, context: SearchContext, ordinarySplit: CoverageSplit.Integer? = null,
    ): SearchNodeDisposition? {
        if (cancellation()) return null
        if (proofLearning == SourceProofLearning.Withheld) {
            traceProofUse(match, withheld = true)
            observe("numericalProofLearningWithheld")
            return null
        }
        val missing = match.missing
        val closed = if (missing == null) current else {
            check(match.evidence.claim == SourceClaim.Refutation)
            val split = ordinarySplit ?: run {
                if (!reserveSplit(required = false)) return null
                CoverageSplit.Integer(missing.coordinate, missing.splitThreshold, current.condition).also {
                    current.result = LinearAuthorityResult()
                    current.split = it
                }
            }
            val survivor = if (missing.upper) split.above else split.below
            survivor.learnedUnitSurvivor = true
            if (missing.upper) split.below else split.above
        }
        val evidence = match.evidence
        if (evidence.claim is SourceClaim.Bound) {
            closed.result = LinearAuthorityResult(bound = evidence)
            closed.coveredBound = evidence
            if (closed === root) rootBound = evidence
            observe("numericalIncumbentBoundClosures")
        } else closed.result = LinearAuthorityResult(evidence = evidence)
        pending--
        checkNotNull(learning).consumed(match)
        traceProofUse(match, withheld = false)
        observe("numericalClosedLeaves")
        if (missing == null) {
            observe("numericalAvoidedQueries")
            return SearchNodeDisposition.Prune
        }
        if (trailLearnedUnits && implyLearnedUnit(context, missing, evidence)) return beforeBranch(context)
        return splitDisposition()
    }

    private fun implyLearnedUnit(
        context: SearchContext, missing: LinearProofLearning.Restriction, evidence: SourceEvidence,
    ): Boolean {
        val origin = current
        val split = origin.split as? CoverageSplit.Integer ?: return false
        val atom = integerAtom(context, missing.coordinate, split.threshold) ?: return false
        val survivor = if (missing.upper) atom.negative else atom.positive
        if (context.boolValue(survivor.literal ushr 1) != null) return false
        val required = if (evidence.claim == SourceClaim.Refutation) {
            (evidence.derivation as? SourceDerivation.Import)?.evidence?.scope?.condition
        } else null
        val scoped = required?.let { scopedUnitExplanation(context, survivor, it, missing) }
        val explanation = scoped ?: unitExplanation(context, survivor) ?: return false
        if (!applyUnit(context, survivor, explanation)) {
            if (current !== origin) path.removeAt(path.lastIndex)
            return false
        }
        val bytes = 64L + 4L * explanation.literals.size
        val retainedExplanation = explanation.takeIf { bytes <= MAX_RETAINED_COVERAGE_BYTES - retainedCoverageBytes }
        if (retainedExplanation != null) retainedCoverageBytes += bytes
        origin.unit = CoverageUnit(survivor, retainedExplanation, scoped != null)
        if (scoped != null) observe("numericalProofScopedTrailExplanations")
        observe("numericalProofTrailDeductions")
        return true
    }

    private fun offerWitness(sample: Sample) {
        if (current.capacityClosures > 0) sample.capacityBranchWitness = true
        onIncumbent(sample)
    }

    override fun nextBranch(context: SearchContext): List<SearchDecision>? {
        (current.split as? CoverageSplit.Aggregate)?.let { split ->
            return listOf(true, false).map { SearchDecision.Theory(AggregateAlternative(split.row, it)) }
        }
        val split = current.split as? CoverageSplit.Integer ?: return null
        if (inheritBounds) {
            val upper = when {
                split.below.learnedUnitSurvivor &&
                    split.above.result?.evidence?.claim == SourceClaim.Refutation -> true
                split.above.learnedUnitSurvivor &&
                    split.below.result?.evidence?.claim == SourceClaim.Refutation -> false
                else -> null
            }
            if (upper != null) {
                // The opposite child still contributes its refutation to global proof coverage.
                observe("numericalProofRefutedSiblingSkipped")
                val atom = if (nameIntegerBranches) integerAtom(context, split.coordinate, split.threshold) else null
                val decision = atom?.let { if (upper) it.positive else it.negative }
                    ?: IntegerAlternative(split.coordinate, split.threshold, upper)
                return listOf(SearchDecision.Theory(decision))
            }
        }
        val ordinaryUpper = if (guideIncumbent && !cancellation() &&
            (budget.funding?.availableWork ?: Long.MAX_VALUE) > 1L) {
            budget.observe(preparation = 1L)
            incumbent()?.first?.let { sample ->
                if (split.coordinate.id !in 0 until sample.numIntVars) false
                else BigFraction.of(sample.exactIntValue(split.coordinate.id), BIG_ONE) >
                    split.threshold
            } ?: false
        } else false
        if (ordinaryUpper) observe("numericalIncumbentBranchPreferences")
        // Fund the exact split before the optional branch-order setup.
        val atom = if (nameIntegerBranches) integerAtom(context, split.coordinate, split.threshold) else null
        if (atom == null && propagateRefutations) return null
        val preferClosure = ordinaryUpper && current.canPreferCapacityClosure && current.capacityClosures < 2 &&
            preferCapacityClosure?.invoke(split.coordinate) == true
        if (preferClosure) {
            val guided = split.below
            if (guided.capacityClosures <= current.capacityClosures) observe("numericalCapacityGuidedBranches")
            guided.capacityClosures = maxOf(guided.capacityClosures, current.capacityClosures + 1)
        }
        val preferUpper = ordinaryUpper && !preferClosure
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
        val standing = incumbent()?.second ?: return false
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
        authority.observeCutConsumption(families, "BOUND_PRUNE")
        pending--
        observe("numericalIncumbentBoundClosures")
        observe("numericalClosedLeaves")
        return true
    }

    private fun closeInheritedBound(): Boolean {
        val standing = incumbent()?.second ?: return false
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
private const val MAX_PROOF_TRACE_EVENTS = 512L

private data class IntegerAlternative(
    val coordinate: SourceCoordinate, val threshold: BigFraction, val upper: Boolean,
) : SearchTheoryDecision

private data class AggregateAlternative(val row: SourceInequality, val upper: Boolean) : SearchTheoryDecision

private class CoverageUnit(
    val decision: RegisteredTheoryDecision, val explanation: SearchExplanation?, val scoped: Boolean = false,
)

private class CoverageNode(val condition: SourceCondition) {
    var proofTraceNode = 0L
    var proofTraceQuery = 0L
    var assertion: SearchDecision? = null
    var unit: CoverageUnit? = null
    var learnedUnitSurvivor = false
    var split: CoverageSplit? = null
    var result: LinearAuthorityResult? = null
    var coveredBound: SourceEvidence? = null
    var checkedCutoff: SourceBoundImport? = null
    var pending: Boolean = false
    var canPreferCapacityClosure = false
    var capacityClosures = 0
    var partialBound: SourceEvidence? = null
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
            condition.bound(coordinate, threshold + BigFraction.ONE, false))
}
