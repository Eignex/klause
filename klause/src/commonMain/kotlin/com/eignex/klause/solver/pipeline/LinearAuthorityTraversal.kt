package com.eignex.klause.solver.pipeline

import com.eignex.klause.bnb.BnbBoundChange
import com.eignex.klause.bnb.BnbBranch
import com.eignex.klause.bnb.BnbBranchChild
import com.eignex.klause.bnb.BnbBranchSource
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbIncumbentCheck
import com.eignex.klause.bnb.BnbNode
import com.eignex.klause.bnb.BnbNodeAdapter
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.BnbProbeResult
import com.eignex.klause.bnb.BnbPropagationOutcome
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CutFamily
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.lowerBoundDouble
import com.eignex.klause.lp.optimization.LinearActiveRows
import com.eignex.klause.lp.optimization.LinearApproach
import com.eignex.klause.lp.optimization.LinearAuthority
import com.eignex.klause.lp.optimization.LinearAuthorityCapture
import com.eignex.klause.lp.optimization.LinearAuthorityFeedbackRequest
import com.eignex.klause.lp.optimization.LinearAuthorityResult
import com.eignex.klause.lp.optimization.atScope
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
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.floor

// `BnbNodeAdapter` bridging both positive-tolerance numerical MIP (`NumericalLinearSearch`) and
// exact linear authority (`LinearAuthority`) onto `com.eignex.klause.bnb.BnbEngine`.
//
// Owns no open-node tree or branching heuristics of its own; `BnbEngine` owns the open-node tree,
// persistent global dual bound, warm-started LP progression, and reliability pseudocost branching.
// In exact mode (`numerical == null`), passively records split/leaf certificates in `ProofNode`s
// solely to assemble verified `SourceDerivation` proofs at completion.
@Suppress("TooManyFunctions", "LargeClass")
internal class LinearAuthorityTraversal(
    private val source: SourceProofContext,
    private val budget: SourceLpBudget,
    private val cancellation: ExecutionControl,
    private val onIncumbent: (Sample) -> Unit,
    private val incumbent: () -> Pair<Sample, BigFraction>?,
    borrowedAuthority: LinearAuthority? = null,
    private val useGuidance: Boolean = false,
    private val inheritBounds: Boolean = false,
    private val useCuts: Boolean = true,
    useActiveRows: Boolean = false,
    private val onNumericalFeedback: ((SourceNumericalFeedbackResult) -> Unit)? = null,
    latestFeedback: Boolean = true,
    feedbackRequest: LinearAuthorityFeedbackRequest? = null,
    aggregateBranching: Boolean = false,
    private val repairGuidance: LinearRepairGuidance? = null,
    private val gap: OptimalityGap? = null,
    private val useSourceGap: Boolean = true,
    private val gapTolerance: OptimalityTolerance? = source.semantics?.effective?.optimalityTolerance,
    private val proofLearning: Boolean = false,
    private val numerical: NumericalLinearSearch? = null,
    private val onNodeCheck: () -> Boolean = { true },
) : BnbNodeAdapter, AutoCloseable {

    private val booleanCoordinates = source.coordinates.asSequence()
        .filter { it.kind == SourceCoordinate.Kind.Boolean }.map { it.id }.sorted().toList().toIntArray()
    private val integerCoordinates = source.coordinates.asSequence()
        .filter { it.kind == SourceCoordinate.Kind.Integer }.sortedBy { it.id }.toList()
    private val intCoordIndex = HashMap<SourceCoordinate, Int>(integerCoordinates.size * 2).apply {
        for ((idx, coord) in integerCoordinates.withIndex()) put(coord, idx)
    }
    private val minimizes = source.scope.objective?.sense != ObjectiveSense.MAXIMIZE
    private val gapEnabled = gap != null || (useSourceGap && gapTolerance?.isExact == false)

    private val aggregateBranches = if (aggregateBranching && !useActiveRows && numerical == null) {
        LinearAggregateBranches(budget)
    } else null

    private val ownsAuthority = borrowedAuthority == null
    private val frontierRefutations = budget.funding?.takeIf {
        val semantics = source.semantics
        val exactFeasibility = semantics?.relaxesFeasibility != true && semantics?.usesFeasibilityEnvelope != true
        numerical == null && proofLearning && ownsAuthority &&
            !source.hasBooleanCoordinates && !source.scope.condition.hasIntegerRows &&
            exactFeasibility && integerCoordinates.isNotEmpty()
    }?.let { CompactFrontierRefutations(source, budget, it, cancellation) }

    internal val authority = borrowedAuthority ?: LinearAuthority(budget, { shape ->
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
    }, retainLp = true, establishRefutation = frontierRefutations?.let { it::establish })

    private val initialCutObservations = authority.cutObservations()
    private val activeRows = if (useActiveRows && numerical == null) LinearActiveRows(source, budget) else null
    private val feedback = if (onNumericalFeedback != null && numerical == null) {
        val callback = feedbackRequest ?: LinearAuthorityFeedbackRequest.Full
        SourceNumericalFeedback(requireNotNull(budget.funding), cancellation, latestFeedback, callback)
            .also { it.attach(authority) }
    } else null

    internal val root = ProofNode(source.scope.condition)
    private var activeNode: BnbNode? = null
    private var activeCondition: SourceCondition = source.scope.condition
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
    var ray: SourceEvidence? = null
        private set
    var rootBound: SourceEvidence? = null
        private set

    private val resourceStopped: Boolean get() = budget.funding?.exhausted == true || allocationStop != null
    val operationDenied: Boolean get() = budget.operationDenied || authority.operationDenied

    override val numColumns: Int
        get() = numerical?.numColumns ?: integerCoordinates.size

    override val integralObjective: Boolean
        get() = false

    override val numericalMode: Boolean
        get() = numerical != null

    override fun columnKind(column: Int): BnbColumnKind =
        numerical?.columnKind(column) ?: BnbColumnKind.INTEGER

    override fun columnLower(column: Int): Double {
        numerical?.let { return it.columnLower(activeCondition, column) }
        val coord = integerCoordinates.getOrNull(column) ?: return Double.NEGATIVE_INFINITY
        return activeCondition.lower[coord]?.toDouble() ?: Double.NEGATIVE_INFINITY
    }

    override fun columnUpper(column: Int): Double {
        numerical?.let { return it.columnUpper(activeCondition, column) }
        val coord = integerCoordinates.getOrNull(column) ?: return Double.POSITIVE_INFINITY
        return activeCondition.upper[coord]?.toDouble() ?: Double.POSITIVE_INFINITY
    }

    fun captureTo(journal: LinearAuthorityCapture) {
        authority.capture = journal
        feedback?.attach(authority)
    }

    fun observations(): Map<String, Long> = observations + activeRows?.observations.orEmpty() +
        authority.cutObservations().mapValues { (key, value) ->
            if ("Max" in key || "Peak" in key) value else value - (initialCutObservations[key] ?: 0L)
        } + mapOf(
            "numericalPendingLeaves" to pending,
            "numericalPeakPendingLeaves" to peakPending,
            "numericalRetainedNodes" to retained,
            "numericalLpPreparations" to (numerical?.preparations ?: authority.preparations),
            "numericalLpReuses" to (numerical?.reuses ?: authority.reuses),
        ) + (aggregateBranches?.let {
            mapOf(
                "numericalAggregateBranchWork" to it.work,
                "numericalAggregateBranchAllocation" to it.allocation,
                "numericalAggregateBranchProposals" to it.proposals,
            )
        } ?: emptyMap()) + (feedback?.let {
            mapOf(
                "numericalFeedbackCollections" to it.collections,
                "numericalFeedbackLateCollections" to it.lateCollections,
                "numericalFeedbackUnavailable" to it.unavailable,
                "numericalFeedbackCutEvaluations" to it.evaluatedCuts,
                "numericalFeedbackArithmeticTerms" to it.evaluatedTerms,
            )
        } ?: emptyMap()) + frontierRefutations?.observations().orEmpty()

    private fun observe(stage: String, count: Long = 1L) {
        observations[stage] = (observations[stage] ?: 0L) + count
    }

    private fun conditionOf(node: BnbNode): SourceCondition = when (val state = node.adapterState) {
        is ProofNode -> state.condition
        is SourceCondition -> state
        else -> source.scope.condition
    }

    private fun proofNodeOf(node: BnbNode): ProofNode =
        (node.adapterState as? ProofNode) ?: root

    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (stop() || cancellation()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (resourceStopped) return BnbPropagationOutcome.Paused
        activeNode = node
        val condition = conditionOf(node)
        activeCondition = condition

        numerical?.let { search ->
            when (search.rejectsBooleanPrefix(condition, stop)) {
                null -> return BnbPropagationOutcome.Indeterminate(
                    if (stop()) TerminationReason.Cancelled else TerminationReason.RepresentationDeclined,
                )
                true -> {
                    pending--
                    observe("numericalClosedLeaves")
                    return BnbPropagationOutcome.Infeasible()
                }
                false -> Unit
            }
            if (booleanCoordinates.all { condition.bools.containsKey(it) }) {
                when (search.isBoxEmpty(condition, stop)) {
                    null -> return BnbPropagationOutcome.Indeterminate(
                        if (stop()) TerminationReason.Cancelled else TerminationReason.RepresentationDeclined,
                    )
                    true -> {
                        pending--
                        observe("numericalClosedLeaves")
                        return BnbPropagationOutcome.Infeasible()
                    }
                    false -> Unit
                }
            }
            return BnbPropagationOutcome.Consistent()
        }

        // Exact mode pre-LP checks: partial active rows, inherited cutoff, learned refutations.
        val pNode = proofNodeOf(node)
        if (pNode.result?.evidence?.claim == SourceClaim.Refutation) {
            return BnbPropagationOutcome.Infeasible(pNode.result?.evidence)
        }
        if (booleanCoordinates.any { !condition.bools.containsKey(it) }) {
            val branch = source.atScope(source.scope.copy(condition = condition))
            authority.capture?.record(branch, null, null, null, LinearAuthorityResult())
            val partial = activeRows?.check(condition, stop, onNodeCheck, authority.capture)
            if (partial == null) {
                feedback?.consume(branch)?.let { onNumericalFeedback?.invoke(it) }
                return BnbPropagationOutcome.Consistent()
            }
            feedback?.consume(branch, paused = partial.paused)?.let { onNumericalFeedback?.invoke(it) }
            if (partial.attempted) observe("numericalPartialChecks")
            if (partial.captureDeclined) observe("numericalPartialIncompleteCaptures")
            if (partial.unchanged) observe("numericalPartialUnchangedStates")
            if (partial.paused) {
                observe("numericalPartialPauses")
                return BnbPropagationOutcome.Paused
            }
            linkCapture(node, branch.scope)
            partial.evidence?.let {
                pNode.result = LinearAuthorityResult(evidence = it)
                pending--
                observe("numericalPartialConflicts")
                observe("numericalClosedLeaves")
                return BnbPropagationOutcome.Infeasible(it)
            }
            return BnbPropagationOutcome.Consistent()
        }
        activeRows?.release()

        if (closeCurrentBound(pNode)) return BnbPropagationOutcome.Infeasible(pNode.coveredBound)
        if (inheritBounds && pNode.result == null && pNode.split == null && closeInheritedBound(node, pNode)) {
            return BnbPropagationOutcome.Infeasible(pNode.coveredBound)
        }
        if (frontierRefutations != null && !pNode.pending && pNode.split == null) {
            val parentProof = node.parent?.let(::proofNodeOf)
            val parentSplit = parentProof?.split as? ProofSplit.Integer
            val changedSide = if (parentSplit == null) -1L else when (pNode) {
                parentSplit.below -> CompactRefutation.Side.key(parentSplit.coordinate, upper = true)
                parentSplit.above -> CompactRefutation.Side.key(parentSplit.coordinate, upper = false)
                else -> -1L
            }
            val learned = frontierRefutations.find(condition, parentProof?.frontierRefutationMiss ?: -1L, changedSide)
            pNode.frontierRefutationMiss = frontierRefutations.completeMiss
            if (stop() || cancellation()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
            if (learned != null) {
                pNode.result = LinearAuthorityResult(evidence = learned)
                pending--
                frontierRefutations.consumed()
                observe("numericalProofLearningInfeasibleClosure")
                observe("numericalClosedLeaves")
                observe("numericalAvoidedQueries")
                return BnbPropagationOutcome.Infeasible(learned)
            }
        }
        return BnbPropagationOutcome.Consistent()
    }

    override fun preLpBranch(node: BnbNode, stop: ExecutionControl): BnbBranch? {
        val condition = conditionOf(node)
        for (id in booleanCoordinates) {
            if (!condition.bools.containsKey(id)) {
                if (numerical == null && !reserveSplit(condition)) {
                    return BnbBranch(emptyList(), BnbBranchSource.ADAPTER, id)
                }
                val falseCond = condition.pin(id, false)
                val trueCond = condition.pin(id, true)
                val c0 = BnbBranchChild(
                    adapterState = if (numerical != null) falseCond else ProofNode(falseCond),
                    preferred = true,
                    branchColumn = id,
                    branchUpper = true,
                )
                val c1 = BnbBranchChild(
                    adapterState = if (numerical != null) trueCond else ProofNode(trueCond),
                    preferred = false,
                    branchColumn = id,
                    branchUpper = false,
                )
                return BnbBranch(listOf(c0, c1), BnbBranchSource.ADAPTER, id)
            }
        }
        return null
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult {
        val condition = conditionOf(node)
        numerical?.let { search ->
            if (!onNodeCheck()) return BnbNodeLpResult.Indeterminate(reason = TerminationReason.BudgetExhausted)
            observe("numericalChecks")
            return search.solveNodeForBnb(condition, warm, stop)
        }

        // Exact LinearAuthority node evaluation.
        val pNode = proofNodeOf(node)
        if (!pNode.pending && !onNodeCheck()) {
            return BnbNodeLpResult.Indeterminate(reason = TerminationReason.BudgetExhausted)
        }
        val branch = source.atScope(source.scope.copy(condition = condition))
        val queried = if (useGuidance) authority.advance(branch, stop, cuts = useCuts)
        else authority.check(branch, stop)
        if (queried.callerAllocationDeclined) {
            allocationStop = TerminationReason.BudgetExhausted
            return BnbNodeLpResult.Indeterminate(paused = true, reason = TerminationReason.BudgetExhausted)
        }
        val strongestBound = strongerLinearBound(pNode.partialBound, queried.bound)
        val result = queried.copy(
            bound = strongestBound,
            cutBoundFamilies = if (strongestBound != null && strongestBound === pNode.partialBound) {
                pNode.partialCutFamilies
            } else queried.cutBoundFamilies,
        )
        for ((stage, count) in result.primalStages) {
            val key = "numerical$stage"
            val previous = observations[key] ?: 0L
            observations[key] = if ("Max" in stage) maxOf(previous, count) else previous + count
        }
        if (result.paused) {
            pNode.partialBound = result.bound
            pNode.partialCutFamilies = result.cutBoundFamilies
            if (pNode === root) rootBound = result.bound
            result.incumbent?.let(onIncumbent)
            feedback?.consume(branch, paused = true)?.let { onNumericalFeedback?.invoke(it) }
            pNode.pending = true
            observe("numericalLpPauses")
            return BnbNodeLpResult.Indeterminate(paused = true)
        }
        pNode.pending = false
        pNode.result = LinearAuthorityResult(
            evidence = result.evidence,
            bound = result.bound,
            cutBoundFamilies = result.cutBoundFamilies,
        )
        if (pNode === root) rootBound = result.bound
        result.incumbent?.let(onIncumbent)
        if (pNode === root && repairGuidance?.remember(source, result.relaxedPoint, budget, stop) == true) {
            observe("numericalRepairGuidancePublished")
        }
        linkCapture(node, branch.scope)
        feedback?.consume(branch)?.let { onNumericalFeedback?.invoke(it) }
        observe("numericalChecks")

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

        var exactMinBound: BigFraction? = null
        if (result.bound != null) {
            observe("numericalCertifiedBounds")
            val boundClaim = result.bound.claim as SourceClaim.Bound
            val after = (boundClaim.value as SourceValue.Rational).value
            exactMinBound = if (minimizes) after else after.negated()
            val standing = incumbent()?.second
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
                    if (result.split != null) observe("numericalIncumbentDominatedSplits")
                    pNode.coveredBound = result.bound
                    pNode.coveredCutFamilies = result.cutBoundFamilies
                    authority.observeCutConsumption(result.cutBoundFamilies, "BOUND_PRUNE")
                    observe("numericalIncumbentBoundClosures")
                }
            }
            val parentBound = node.parent?.let(::proofNodeOf)?.result?.bound?.claim as? SourceClaim.Bound
            if (parentBound != null) {
                val before = (parentBound.value as SourceValue.Rational).value
                if (if (minimizes) after > before else after < before) observe("numericalChildBoundGains")
            }
        }

        if (result.evidence?.claim == SourceClaim.Refutation) {
            observe("numericalClosedLeaves")
            pending--
            return BnbNodeLpResult.Infeasible(exactCertified = true, evidence = result.evidence, iterations = 1)
        }
        if (result.evidence?.claim is SourceClaim.Ray) {
            ray = checked(result.evidence.claim, SourceDerivation.SourceRay)
            return BnbNodeLpResult.Unbounded(DoubleArray(0), DoubleArray(0), iterations = 1)
        }
        if (pNode.coveredBound != null) {
            observe("numericalClosedLeaves")
            pending--
            val boundVal = exactMinBound?.lowerBoundDouble() ?: Double.POSITIVE_INFINITY
            return BnbNodeLpResult.Optimal(
                objective = boundVal,
                certifiedBound = boundVal,
                exactBound = exactMinBound,
                primal = DoubleArray(integerCoordinates.size),
                duals = DoubleArray(0),
                basis = null,
                iterations = 1,
                exactEvidence = ExactNodePayload(branch, result, closed = true),
            )
        }
        if (result.evidence != null) {
            observe("numericalClosedLeaves")
            pending--
            val claimObj = when (val c = result.evidence.claim) {
                is SourceClaim.Optimal -> (c.value as SourceValue.Rational).value
                is SourceClaim.Limit -> (c.value as SourceValue.Rational).value
                else -> null
            }
            val minExact = claimObj?.let { if (minimizes) it else it.negated() } ?: exactMinBound
            val boundVal = minExact?.lowerBoundDouble() ?: 0.0
            return BnbNodeLpResult.Optimal(
                objective = boundVal,
                certifiedBound = boundVal,
                exactBound = minExact,
                primal = DoubleArray(integerCoordinates.size),
                duals = DoubleArray(0),
                basis = null,
                iterations = 1,
                exactEvidence = ExactNodePayload(branch, result, closed = true),
            )
        }

        val primal = DoubleArray(integerCoordinates.size) { idx ->
            val coord = integerCoordinates[idx]
            result.relaxedPoint[coord] ?: 0.0
        }
        for ((coord, value) in result.fractional) {
            intCoordIndex[coord]?.let { idx -> primal[idx] = value.toDouble() }
        }
        val objVal = exactMinBound?.lowerBoundDouble() ?: Double.NEGATIVE_INFINITY
        return BnbNodeLpResult.Optimal(
            objective = objVal,
            certifiedBound = objVal,
            exactBound = exactMinBound,
            primal = primal,
            duals = DoubleArray(0),
            basis = null,
            iterations = 1,
            exactEvidence = ExactNodePayload(branch, result, closed = false),
        )
    }

    override fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        numerical?.let { search ->
            if (!useCuts) return initial
            return search.separateRootCutsForBnb(initial, stop)
        }
        return initial
    }

    override fun probeColumn(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        column: Int,
        floorValue: Long,
        iterationLimit: Int,
        stop: ExecutionControl,
    ): BnbProbeResult? {
        numerical?.let { search ->
            return search.probeColumnForBnb(result, column, floorValue, iterationLimit, stop)
        }
        val payload = result.exactEvidence as? ExactNodePayload ?: return null
        val coord = integerCoordinates.getOrNull(column) ?: return null
        return authority.probeFloatDirectional(payload.branch, useCuts, coord, floorValue, iterationLimit, stop)
    }

    override fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        numerical?.let { search ->
            return search.checkPrimalForBnb(conditionOf(node), result, stop)
        }
        val payload = result.exactEvidence as? ExactNodePayload
            ?: return BnbIncumbentCheck.Indeterminate(TerminationReason.Unsupported)
        val authRes = payload.result
        if (payload.closed) {
            val optClaim = authRes.evidence?.claim as? SourceClaim.Optimal
            if (optClaim != null) {
                val raw = (optClaim.value as SourceValue.Rational).value
                val minExact = if (minimizes) raw else raw.negated()
                return BnbIncumbentCheck.Feasible(minExact.toDouble(), minExact, optClaim.sample)
            }
            // Node already closed by exact bound domination or an unattained limit proof.
            return BnbIncumbentCheck.Infeasible
        }
        val incSample = authRes.incumbent
        if (incSample != null && authRes.split == null) {
            val raw = source.linearValue(incSample, stop)
            if (raw != null) {
                val minExact = if (minimizes) raw else raw.negated()
                return BnbIncumbentCheck.Feasible(minExact.toDouble(), minExact, incSample)
            }
        }

        val condition = conditionOf(node)
        if (authRes.split != null) {
            val row = aggregateBranches?.propose(payload.branch, stop)
            if (row != null && reserveSplit(condition, 256L + 128L * row.supportSize, required = false)) {
                observe("numericalAggregateSplits")
                val belowCond = condition.integerBound(row)
                val aboveCond = condition.integerBound(row.adjacentIntegerAbove())
                return BnbIncumbentCheck.NeedsBranching(
                    BnbBranch(
                        children = listOf(
                            BnbBranchChild(
                                adapterState = ProofNode(belowCond, aggregateRow = row),
                                preferred = true,
                                branchUpper = true,
                            ),
                            BnbBranchChild(
                                adapterState = ProofNode(aboveCond, aggregateRow = row),
                                preferred = false,
                                branchUpper = false,
                            ),
                        ),
                        source = BnbBranchSource.ADAPTER,
                        column = -1,
                    ),
                )
            }
            // Let BnbEngine's ReliabilityBrancher pick when a genuinely fractional integer column exists.
            val hasFractional = authRes.fractional.any { (coord, value) ->
                if (!intCoordIndex.containsKey(coord)) return@any false
                val d = value.toDouble()
                val f = d - floor(d)
                d.isFinite() && f > 1e-6 && f < 1.0 - 1e-6
            }
            if (hasFractional) {
                return BnbIncumbentCheck.NeedsBranching(null)
            }
            // Fallback for coordinates outside Long range: use authority's exact split directly.
            val (coord, threshold) = authRes.split
            if (!reserveSplit(condition)) {
                return BnbIncumbentCheck.Indeterminate(allocationStop ?: TerminationReason.BudgetExhausted)
            }
            observe("numericalFractionalSplits")
            val below = ProofNode(
                condition.bound(coord, threshold, upper = true),
                splitCoord = coord,
                splitThreshold = threshold,
            )
            val above = ProofNode(
                condition.bound(coord, threshold + BigFraction.ONE, upper = false),
                splitCoord = coord,
                splitThreshold = threshold,
            )
            return BnbIncumbentCheck.NeedsBranching(
                BnbBranch(
                    children = listOf(
                        BnbBranchChild(adapterState = below, preferred = true, branchUpper = true),
                        BnbBranchChild(adapterState = above, preferred = false, branchUpper = false),
                    ),
                    source = BnbBranchSource.ADAPTER,
                    column = intCoordIndex[coord] ?: -1,
                ),
            )
        }

        // No relaxation split: check indicator integer pins.
        val guarded = payload.branch.premises.values.filter { it.integerPins.isNotEmpty() }
        if (guarded.isEmpty()) {
            observe("numericalUnavailableGuidance")
            return BnbIncumbentCheck.Indeterminate(TerminationReason.Unsupported)
        }
        val integerBounds = payload.branch.integerPinBounds(condition, stop)
            ?: return BnbIncumbentCheck.Indeterminate(TerminationReason.Unsupported)
        for (premise in guarded) {
            if (stop()) return BnbIncumbentCheck.Indeterminate(TerminationReason.Cancelled)
            if (premise.guards.any { (id, value) -> condition.bools[id] != value }) continue
            integerBounds.split(premise.integerPins)?.let { (coord, threshold) ->
                if (!reserveSplit(condition)) {
                    return BnbIncumbentCheck.Indeterminate(allocationStop ?: TerminationReason.BudgetExhausted)
                }
                observe("numericalIndicatorSplits")
                val below = ProofNode(
                    condition.bound(coord, threshold, upper = true),
                    splitCoord = coord,
                    splitThreshold = threshold,
                )
                val above = ProofNode(
                    condition.bound(coord, threshold + BigFraction.ONE, upper = false),
                    splitCoord = coord,
                    splitThreshold = threshold,
                )
                return BnbIncumbentCheck.NeedsBranching(
                    BnbBranch(
                        children = listOf(
                            BnbBranchChild(adapterState = below, preferred = true, branchUpper = true),
                            BnbBranchChild(adapterState = above, preferred = false, branchUpper = false),
                        ),
                        source = BnbBranchSource.ADAPTER,
                        column = intCoordIndex[coord] ?: -1,
                    ),
                )
            }
        }
        observe("numericalUnavailableGuidance")
        return BnbIncumbentCheck.Indeterminate(TerminationReason.Unsupported)
    }

    override fun checkUnbounded(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): Any? {
        numerical?.let { search ->
            return search.confirmUnboundedForBnb(conditionOf(node), result, stop)
        }
        return ray
    }

    override fun onUnboundedRelaxation(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? {
        val branch = numerical?.splitUnboundedForBnb(conditionOf(node), result, stop) ?: return null
        observe("numericalFractionalSplits")
        pending++
        retained += 2
        peakPending = maxOf(peakPending, pending)
        return branch
    }

    override fun createIntegerChildren(
        node: BnbNode,
        column: Int,
        value: Double,
        floorValue: Long,
        result: BnbNodeLpResult.Optimal,
        downEstimate: Double,
        upEstimate: Double,
        preferUpper: Boolean,
    ): List<BnbBranchChild> {
        val condition = conditionOf(node)
        val frac = value - floor(value)
        val threshold = BigFraction.ofLong(floorValue)
        val next = BigFraction.ofLong(floorValue + 1L)

        numerical?.let { search ->
            val coord = search.coordinateForColumn(column)
            observe("numericalFractionalSplits")
            pending++
            retained += 2
            peakPending = maxOf(peakPending, pending)
            return listOf(
                BnbBranchChild(
                    boundChanges = listOf(BnbBoundChange(column, upper = true, ExactLpNumber.of(floorValue))),
                    adapterState = condition.bound(coord, threshold, upper = true),
                    preferred = !preferUpper,
                    branchColumn = column,
                    branchUpper = true,
                    branchFraction = frac,
                    estimatedBound = downEstimate,
                ),
                BnbBranchChild(
                    boundChanges = listOf(BnbBoundChange(column, upper = false, ExactLpNumber.of(floorValue + 1L))),
                    adapterState = condition.bound(coord, next, upper = false),
                    preferred = preferUpper,
                    branchColumn = column,
                    branchUpper = false,
                    branchFraction = frac,
                    estimatedBound = upEstimate,
                ),
            )
        }

        val coord = integerCoordinates[column]
        if (!reserveSplit(condition)) return emptyList()
        observe("numericalFractionalSplits")
        val belowProof =
            ProofNode(condition.bound(coord, threshold, upper = true), splitCoord = coord, splitThreshold = threshold)
        val aboveProof =
            ProofNode(condition.bound(coord, next, upper = false), splitCoord = coord, splitThreshold = threshold)
        return listOf(
            BnbBranchChild(
                boundChanges = listOf(BnbBoundChange(column, upper = true, ExactLpNumber.of(floorValue))),
                adapterState = belowProof,
                preferred = !preferUpper,
                branchColumn = column,
                branchUpper = true,
                branchFraction = frac,
                estimatedBound = downEstimate,
            ),
            BnbBranchChild(
                boundChanges = listOf(BnbBoundChange(column, upper = false, ExactLpNumber.of(floorValue + 1L))),
                adapterState = aboveProof,
                preferred = preferUpper,
                branchColumn = column,
                branchUpper = false,
                branchFraction = frac,
                estimatedBound = upEstimate,
            ),
        )
    }

    override fun onNodeSplit(node: BnbNode, branch: BnbBranch, children: List<BnbNode>) {
        if (numerical != null) return
        if (children.size != 2) return
        val parentProof = proofNodeOf(node)
        val belowChild = children.firstOrNull { it.branchUpper } ?: children[0]
        val aboveChild = children.firstOrNull { !it.branchUpper } ?: children[1]
        val belowProof = proofNodeOf(belowChild)
        val aboveProof = proofNodeOf(aboveChild)

        parentProof.split = when {
            belowProof.aggregateRow != null ->
                ProofSplit.Aggregate(belowProof.aggregateRow, belowProof, aboveProof)
            belowProof.splitCoord != null && belowProof.splitThreshold != null ->
                ProofSplit.Integer(belowProof.splitCoord, belowProof.splitThreshold, belowProof, aboveProof)
            branch.source == BnbBranchSource.ADAPTER && branch.column >= 0 ->
                ProofSplit.Boolean(branch.column, belowProof, aboveProof)
            branch.column in integerCoordinates.indices -> {
                val coord = integerCoordinates[branch.column]
                val thr = belowProof.condition.upper[coord] ?: BigFraction.ZERO
                ProofSplit.Integer(coord, thr, belowProof, aboveProof)
            }
            else -> return
        }
    }

    override fun onNodeClosed(node: BnbNode, prunedByBound: Boolean, exactEvidence: Any?) {
        numerical?.let { search ->
            if (prunedByBound) {
                val ctx = exactEvidence as? NumericalLinearSearch.NodeLpContext
                val b = ctx?.exactBound ?: node.exactDualBound ?: BigFraction.ofDouble(node.dualBound)
                search.recordBoundClosure(b)
            }
            if (pending > 0L) pending--
            observe("numericalClosedLeaves")
            return
        }
        val pNode = proofNodeOf(node)
        if (pNode.coveredBound != null || pNode.result?.evidence != null) return
        if (prunedByBound) {
            if (!closeCurrentBound(pNode)) {
                closeInheritedBound(node, pNode)
            }
        }
    }

    override fun applyDomainTightenings(node: BnbNode, boundChanges: List<BnbBoundChange>): BnbBranchChild? {
        val search = numerical ?: return null
        var condition = conditionOf(node)
        for (change in boundChanges) {
            val coord = search.coordinateForColumn(change.column)
            condition = condition.bound(coord, change.bound.value, upper = change.upper)
        }
        return BnbBranchChild(
            boundChanges = boundChanges,
            adapterState = condition,
            preferred = true,
            dualBoundCap = node.dualBoundCap,
        )
    }

    override fun onIncumbentFound(objective: Double, exactObjective: BigFraction?, witness: Any) {
        if (numerical == null && witness is Sample && incumbent()?.first !== witness) {
            onIncumbent(witness)
        }
    }

    override fun externalIncumbentCutoff(): Double {
        val standing = incumbent()?.second ?: return Double.POSITIVE_INFINITY
        return (if (minimizes) standing else standing.negated()).toDouble()
    }

    override fun externalIncumbentExactCutoff(): BigFraction? {
        val standing = incumbent()?.second ?: return null
        return if (minimizes) standing else standing.negated()
    }

    override fun isSatisfactionComplete(): Boolean = numerical?.satisfactionComplete == true

    override fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean {
        numerical?.let { search ->
            val inc = exactIncumbent ?: BigFraction.ofDouble(incumbent) ?: return false
            val bnd = exactBound ?: BigFraction.ofDouble(bound) ?: return false
            return search.closesGap(inc, bnd)
        }
        if (!gapEnabled) return false
        updateGlobalBound()
        return gapBound() != null
    }

    fun updateGlobalBound() {
        if (numerical != null) return
        val coverage = root.boundCoverage(null, minimizes, cancellation) ?: return
        val value = coverage.value ?: return
        val checkedValue = ((rootBound?.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value
        if (checkedValue != null && if (minimizes) value <= checkedValue else value >= checkedValue) return
        checked(SourceClaim.Bound(value), coverage.proof)?.let { rootBound = it }
    }

    fun gapBound(): SourceEvidence? {
        if (!gapEnabled || numerical != null) return null
        val value = incumbent()?.second ?: return null
        val bound = rootBound ?: return null
        val exact = ((bound.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value ?: return null
        if (exact == value) return null
        val closes = gap?.closes(value, exact) ?: (useSourceGap &&
            gapTolerance.closesDeclaredGap(value, exact, requireNotNull(source.scope.objective).sense))
        return bound.takeIf { closes }
    }

    fun completed(): SourceEvidence? {
        if (numerical != null) return null
        ray?.let { return it }
        val leaves = root.completedLeaves() ?: return null
        val bound = root.proof(strict = false) ?: return null
        incumbent()?.let { (sample, value) ->
            val optimum = checked(
                SourceClaim.Optimal(sample, SourceValue.Rational(value)),
                SourceDerivation.Optimum(SourceDerivation.SourceWitness, bound),
            )
            if (optimum != null) {
                rootBound = checked(SourceClaim.Bound(value), bound)
                return optimum
            }
        }
        val feasible = leaves.mapNotNull { it.evidence }.filter { it.claim != SourceClaim.Refutation }
        if (feasible.isEmpty()) {
            return if (leaves.all { it.evidence?.claim == SourceClaim.Refutation }) {
                checked(SourceClaim.Refutation, bound)
            } else null
        }
        fun value(evidence: SourceEvidence): BigFraction = when (val claim = evidence.claim) {
            is SourceClaim.Optimal -> (claim.value as SourceValue.Rational).value
            is SourceClaim.Limit -> (claim.value as SourceValue.Rational).value
            else -> error("a covered linear branch must have an optimum or limit")
        }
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

    private fun closeCurrentBound(pNode: ProofNode): Boolean {
        if (pNode.split != null || pNode.coveredBound != null || pNode.result?.evidence != null) return false
        val retainedResult = pNode.result
        val bound = retainedResult?.bound ?: pNode.partialBound ?: return false
        val value = ((bound.claim as? SourceClaim.Bound)?.value as? SourceValue.Rational)?.value ?: return false
        val standing = incumbent()?.second ?: return false
        if (if (minimizes) value < standing else value > standing) return false
        val families = pNode.cutFamilies(bound)
        if (retainedResult == null) {
            authority.invalidateGuidance()
            pNode.result = LinearAuthorityResult(bound = bound, cutBoundFamilies = families)
            observe("numericalPartialBoundClosures")
        }
        pNode.pending = false
        pNode.coveredBound = bound
        pNode.coveredCutFamilies = families
        authority.observeCutConsumption(families, "BOUND_PRUNE")
        pending--
        observe("numericalIncumbentBoundClosures")
        observe("numericalClosedLeaves")
        return true
    }

    private fun closeInheritedBound(node: BnbNode, pNode: ProofNode): Boolean {
        val standing = incumbent()?.second ?: return false
        var cursor = node.parent
        while (cursor != null) {
            if (cancellation()) return false
            val ancestor = proofNodeOf(cursor)
            val inherited = ancestor.coveredBound ?: ancestor.result?.bound ?: ancestor.partialBound
            if (inherited != null) {
                val claim = inherited.claim as? SourceClaim.Bound
                val value = (claim?.value as? SourceValue.Rational)?.value
                if (value != null && if (minimizes) value >= standing else value <= standing) {
                    val scope = source.scope.copy(condition = pNode.condition)
                    val retainedCutoff = ancestor.checkedCutoff
                    val evidence = inheritedCutoff(ancestor, inherited, scope)
                    if (evidence != null && !cancellation()) {
                        authority.invalidateGuidance()
                        pNode.pending = false
                        pNode.result = LinearAuthorityResult(bound = evidence)
                        pNode.coveredBound = evidence
                        pNode.coveredCutFamilies = ancestor.cutFamilies(inherited)
                        authority.observeCutConsumption(pNode.coveredCutFamilies, "INHERITED_BOUND_PRUNE")
                        pending--
                        observe("numericalInheritedBoundClosures")
                        if (evidence.derivation === retainedCutoff) observe("numericalInheritedCutoffProofReuses")
                        observe("numericalClosedLeaves")
                        return true
                    }
                }
            }
            cursor = cursor.parent
        }
        return false
    }

    private fun inheritedCutoff(owner: ProofNode, bound: SourceEvidence, scope: SourceScope): SourceEvidence? {
        val original = bound.scope
        if (scope.revision != original.revision || scope.objective != original.objective ||
            !scope.condition.implies(original.condition)
        ) return null
        val checkedImport = owner.checkedCutoff
        if (checkedImport?.evidence === bound) return SourceEvidence(scope, bound.claim, checkedImport)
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

    private fun linkCapture(node: BnbNode, scope: SourceScope) {
        val capture = authority.capture ?: return
        val parentProof = node.parent?.let(::proofNodeOf)
        val split = parentProof?.split
        val pNode = proofNodeOf(node)
        val sibling = split?.let { if (pNode === it.below) it.above else it.below }
        capture.link(
            scope,
            parentProof?.let { source.scope.copy(condition = it.condition) },
            sibling?.let { it.coveredBound ?: it.result?.bound },
            incumbent()?.second,
        )
    }

    private fun reserveSplit(
        condition: SourceCondition,
        additionalBytes: Long = 0L,
        required: Boolean = true,
    ): Boolean {
        if (resourceStopped) return false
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

    override fun close() {
        activeRows?.close()
        feedback?.detach(authority)
        frontierRefutations?.clear()
        if (ownsAuthority) authority.close()
        numerical?.close()
    }

    private class ExactNodePayload(
        val branch: SourceProofContext,
        val result: LinearAuthorityResult,
        val closed: Boolean,
    )

    internal class ProofNode(
        val condition: SourceCondition,
        val splitCoord: SourceCoordinate? = null,
        val splitThreshold: BigFraction? = null,
        val aggregateRow: SourceInequality? = null,
    ) {
        var frontierRefutationMiss = -1L
        var split: ProofSplit? = null
        var result: LinearAuthorityResult? = null
        var coveredBound: SourceEvidence? = null
        var checkedCutoff: SourceBoundImport? = null
        var pending: Boolean = false
        var partialBound: SourceEvidence? = null
        var partialCutFamilies: Set<CutFamily> = emptySet()
        var coveredCutFamilies: Set<CutFamily> = emptySet()

        fun cutFamilies(bound: SourceEvidence): Set<CutFamily> = when {
            bound === coveredBound -> coveredCutFamilies
            bound === result?.bound -> result?.cutBoundFamilies.orEmpty()
            bound === partialBound -> partialCutFamilies
            else -> emptySet()
        }

        fun boundCoverage(
            inherited: SourceEvidence?,
            minimizes: Boolean,
            cancellation: ExecutionControl,
        ): BoundCoverage? {
            if (cancellation()) return null
            fun value(evidence: SourceEvidence): BigFraction =
                ((evidence.claim as SourceClaim.Bound).value as SourceValue.Rational).value
            val bound = listOfNotNull(inherited, coveredBound, result?.bound, partialBound).reduceOrNull {
                    left,
                    right
                ->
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
                    is ProofSplit.Boolean -> SourceDerivation.BooleanSplit(children.id, below.proof, above.proof)
                    is ProofSplit.Integer -> SourceDerivation.IntegerSplit(
                        children.coordinate, children.threshold, below.proof, above.proof,
                    )
                    is ProofSplit.Aggregate -> SourceIntegerAggregateSplit(children.row, below.proof, above.proof)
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
                    is ProofSplit.Boolean -> SourceDerivation.BooleanSplit(children.id, below, above)
                    is ProofSplit.Integer -> SourceDerivation.IntegerSplit(
                        children.coordinate, children.threshold, below, above,
                    )
                    is ProofSplit.Aggregate -> SourceIntegerAggregateSplit(children.row, below, above)
                }
            }
            val evidence = result?.evidence ?: return null
            return when (evidence.claim) {
                SourceClaim.Refutation -> evidence.derivation
                is SourceClaim.Optimal -> (evidence.derivation as SourceDerivation.Optimum).bound
                is SourceClaim.Limit -> if (strict) (evidence.derivation as LinearApproach).strictBound
                else result?.bound?.derivation
                else -> null
            }
        }
    }

    internal class BoundCoverage(val value: BigFraction?, val proof: SourceDerivation)

    internal sealed class ProofSplit(val below: ProofNode, val above: ProofNode) {
        class Boolean(val id: Int, below: ProofNode, above: ProofNode) : ProofSplit(below, above)
        class Aggregate(val row: SourceInequality, below: ProofNode, above: ProofNode) : ProofSplit(below, above)
        class Integer(
            val coordinate: SourceCoordinate,
            val threshold: BigFraction,
            below: ProofNode,
            above: ProofNode,
        ) : ProofSplit(below, above)
    }
}
