package com.eignex.klause.solver.pipeline.integer

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.arithmetic.polynomial.ceilInteger
import com.eignex.klause.arithmetic.polynomial.exactInteger
import com.eignex.klause.backtrack.SliceBudget
import com.eignex.klause.bnb.BnbBranch
import com.eignex.klause.bnb.BnbBranchChild
import com.eignex.klause.bnb.BnbBranchColumns
import com.eignex.klause.bnb.BnbBranchSource
import com.eignex.klause.bnb.BnbColumnKind
import com.eignex.klause.bnb.BnbConfig
import com.eignex.klause.bnb.BnbIncumbentCheck
import com.eignex.klause.bnb.BnbNode
import com.eignex.klause.bnb.BnbNodeEvaluation
import com.eignex.klause.bnb.BnbNodePoint
import com.eignex.klause.bnb.BnbPropagationOutcome
import com.eignex.klause.bnb.BnbStats
import com.eignex.klause.bnb.BnbTerminal
import com.eignex.klause.bnb.BnbTheoryAdapter
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.bnb.BnbWorkers
import com.eignex.klause.bnb.BranchSelection
import com.eignex.klause.bnb.integerBranchChildren
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.ir.NonlinearIntegerProblem
import com.eignex.klause.ir.requireVariableCounts
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryResource
import com.eignex.klause.solver.pipeline.polynomial.QuadraticNativeScope
import com.eignex.klause.solver.pipeline.polynomial.theoryResource
import com.eignex.klause.solver.resources.NodeAllowance
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.qfnia.CONGRUENCE_INITIAL_QUANTUM
import com.eignex.klause.theory.qfnia.CONGRUENCE_WORK_SHARE_DIVISOR
import com.eignex.klause.theory.qfnia.INTEGER_INTERVAL_INITIAL_QUANTUM
import com.eignex.klause.theory.qfnia.INTEGER_INTERVAL_WORK_SHARE_DIVISOR
import com.eignex.klause.theory.qfnia.NonlinearIntegerRefutation
import com.eignex.klause.theory.qfnia.NonlinearIntegerRefuter
import com.eignex.klause.theory.qfnia.checkNonlinearSource
import com.eignex.klause.theory.qfnia.integerBounds
import com.eignex.klause.theory.qfnia.prepareFormulaCongruenceSimplification
import com.eignex.klause.theory.qfnia.prepareIntegerCongruenceRefutation
import com.eignex.klause.theory.qfnia.refuteFastNonlinearIntegerRegion
import com.eignex.klause.theory.qfnra.ExactPolynomialTighteningCursor
import com.eignex.klause.theory.qfnra.MAX_SHARED_SUBRESULTANT_ENTRIES
import com.eignex.klause.theory.qfnra.PolynomialAtom
import com.eignex.klause.theory.qfnra.PolynomialCondition
import com.eignex.klause.theory.qfnra.PolynomialFormula
import com.eignex.klause.theory.qfnra.PreparedPolynomialRoot
import com.eignex.klause.theory.qfnra.ProjectionSubresultantCache
import com.eignex.klause.theory.qfnra.QfNraAssignment
import com.eignex.klause.theory.qfnra.QfNraParams
import com.eignex.klause.theory.qfnra.QfNraQuery
import com.eignex.klause.theory.qfnra.QfNraReason
import com.eignex.klause.theory.qfnra.QfNraResult
import com.eignex.klause.theory.qfnra.QfNraStats
import com.eignex.klause.theory.qfnra.QfNraWork
import com.eignex.klause.theory.qfnra.followedBy
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.INTEGRAL_DOUBLE_LIMIT
import com.eignex.kumulant.stat.summary.MaxResult
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntIntMap
import com.eignex.util.collections.MutableLongObjectMap
import com.eignex.util.concurrent.ExecutionScope
import com.eignex.util.concurrent.Mutex
import com.eignex.util.concurrent.guarded
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_TWO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul
import com.eignex.util.numbers.signum
import com.eignex.util.numbers.toLongExact

internal data class VerifiedNonlinearWitness(
    val assignment: QfNraAssignment,
    val exactIntegers: List<BigInt>,
)

@Suppress("LongParameterList")
internal class NonlinearIntegerBnbSearch(
    private val source: NonlinearIntegerProblem,
    private val pins: PolynomialCondition,
    private val polynomial: PolynomialTheoryParams,
    private val maxNodes: Long,
    private val external: ExecutionControl,
    private val nodeAllowance: NodeAllowance?,
    private val buildSample: (QfNraAssignment, List<BigInt>) -> Sample,
    private val onProgress: (QfNraStats, PolynomialTheoryResource?, SolveStats) -> Unit,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    private val initialCadWorkBudget: Long = NONLINEAR_NODE_CAD_INITIAL_WORK,
    private val initialCadProjectionBudget: Long = NONLINEAR_NODE_CAD_INITIAL_PROJECTIONS,
    private val scope: ExecutionScope? = null,
) : ResumableSolve {
    private var activeGlobal: ExecutionControl = ExecutionControl.Never
    private val funding = if (scope != null && polynomial.maximumWork != null) {
        QuadraticNativeScope(polynomial).polynomial
    } else external
    private val lifetime: ExecutionControl = object : ExecutionControl() {
        override fun isCancelled(): Boolean = funding() || activeGlobal() || frontier.stopped
        override fun deadline() = external.deadline() ?: activeGlobal.deadline()
        override val accounting get() = funding.accounting
        override val admission get() = admissionFrom(funding)
    }

    private val config = BnbConfig(
        keepPlungeOnPause = scope != null,
        rootCutRounds = false,
        boundPruningTolerance = 0.0,
        preemptOnSliceDeadline = false,
        tuning = bnbTuning,
    )
    private val admission = Mutex(scope != null)
    private var startedNodes = 0L

    private fun startNode(): Boolean = admission.guarded {
        if (startedNodes >= maxNodes || nodeAllowance?.exhausted() == true) return false
        startedNodes++
        nodeAllowance?.spend()
        true
    }

    private val frontier: BnbWorkers<NonlinearIntegerBnbAdapter> = BnbWorkers(config, scope) { _, root ->
        NonlinearIntegerBnbAdapter(
            source, pins, lifetime, if (scope == null) polynomial.maximumWork else null,
            PolynomialLimits(polynomial.maximumDenseCoefficients, polynomial.maximumMatrixCells),
            ::startNode, ::stopReason, bnbTuning, lpEngineTuning, initialCadWorkBudget, initialCadProjectionBudget,
            root?.rootForPeer(),
        )
    }
    private val lanes get() = frontier.lanes

    // Let a cheap first plunge finish before paying for speculative siblings. A costly
    // relaxation consumes the same allowance sooner. Both counters survive slice resumes.
    private val plungeWork = saturatedMul(initialCadWorkBudget, config.preIncumbentPlungeLimit.toLong())

    private fun searchWidth(): Long {
        val first = lanes.singleOrNull()?.adapter ?: return Long.MAX_VALUE
        return if (first.completedNodes < config.preIncumbentPlungeLimit && first.workSpent < plungeWork) 1L
        else Long.MAX_VALUE
    }

    private var retainedNodes = 0L
    private var retainedWork = 0L
    private var retainedNative = QfNraStats(0, 0, 0)
    private var retainedResource: PolynomialTheoryResource? = null
    private var closed = false
    private var result: SolveResult? = null
    private var searchStats: SolveStats = SolveStats.EMPTY

    private val slice = SliceBudget(
        nodeCount = { retainedNodes + lanes.sumOf { it.adapter.completedNodes } },
        lpWork = { lanes.fold(retainedWork) { total, lane -> saturatedAdd(total, lane.adapter.workSpent) } },
        propagationWork = { 0L },
    )

    override val isDone: Boolean get() = result != null
    override val stats: SolveStats get() = searchStats
    override val work: Long get() = slice.spent()
    val nativeStats: QfNraStats get() = lanes.fold(retainedNative) { total, lane ->
        total.followedBy(lane.adapter.snapshotStats())
    }
    val declinedResource: PolynomialTheoryResource? get() =
        lanes.firstNotNullOfOrNull { it.adapter.resource } ?: retainedResource

    @Suppress("ReturnCount")
    override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long): SolveResult? {
        result?.let { return it }
        check(!closed) { "nonlinear integer branch-and-bound search is closed" }
        activeGlobal = global
        try {
            if (external() || global()) {
                return finish(SolveResult.Unknown(stopReason(), buildStats()))
            }
            if (maxNodes == 0L || polynomial.maximumWork == 0L ||
                (lanes.isEmpty() && nodeAllowance?.exhausted() == true)
            ) {
                return finish(SolveResult.Unknown(TerminationReason.BudgetExhausted, buildStats()))
            }
            if (!slice.begin(sliceMillis, sliceNodes)) return null

            val terminal = if (scope == null) {
                val lane = lanes.singleOrNull() ?: frontier.openLane()
                lane.adapter.sliceExpired = slice::expired
                lane.engine.runSlice(lifetime, sliceMillis, slice.remainingNodes(), workExpired = slice::expired)
            } else {
                frontier.advance(lifetime, slice::expired, ::searchWidth) { adapter, index, width ->
                    val start = adapter.workSpent
                    val allowance = slice.remainingLpWork()?.let { it / width + if (index < it % width) 1 else 0 }
                    adapter.sliceExpired = {
                        slice.deadline?.hasPassedNow() == true ||
                            (allowance != null && adapter.workSpent - start >= allowance)
                    }
                }
            }
            slice.noteOverspend()
            publishProgress()

            if (terminal == null) {
                if (lifetime()) return finish(SolveResult.Unknown(stopReason(), buildStats()))
                return null
            }

            return finish(convertTerminal(terminal))
        } finally {
            for (lane in lanes) lane.adapter.sliceExpired = { false }
            activeGlobal = ExecutionControl.Never
        }
    }

    private fun convertTerminal(terminal: BnbTerminal): SolveResult {
        val snapshot = buildStats()
        return when (terminal) {
            is BnbTerminal.Optimal -> {
                val verified = terminal.witness as VerifiedNonlinearWitness
                SolveResult.Sat(buildSample(verified.assignment, verified.exactIntegers), snapshot)
            }
            BnbTerminal.Infeasible -> SolveResult.Unsat(stats = snapshot)
            is BnbTerminal.Stopped -> {
                val reason = when (terminal.reason) {
                    TerminationReason.Cancelled -> stopReason()
                    else -> terminal.reason
                }
                SolveResult.Unknown(reason, snapshot)
            }
            is BnbTerminal.ExhaustedByCutoff, is BnbTerminal.Unbounded ->
                SolveResult.Unknown(TerminationReason.Unsupported, snapshot)
        }
    }

    private fun finish(verdict: SolveResult): SolveResult {
        result = verdict
        publishProgress()
        closeResources()
        return verdict
    }

    private fun publishProgress() {
        searchStats = buildStats()
        onProgress(nativeStats, declinedResource, searchStats)
    }

    private fun buildStats(): SolveStats {
        if (lanes.isEmpty()) return searchStats
        val s = BnbStats()
        for (lane in lanes) s.addFrom(lane.engine.stats)
        val bnbTelemetry = linkedMapOf(
            "bnbNodes" to s.nodesProcessed,
            "bnbNodeLpSolves" to s.nodeLpSolves,
            "bnbBranchPseudocost" to s.pseudocostDecisions,
            "bnbBranchFallback" to s.fallbackDecisions,
            "bnbBranchAdapter" to s.adapterDecisions,
            "bnbPrunedInfeasible" to s.prunedByInfeasibility,
            "bnbPrunedPropagation" to s.prunedByPropagation,
            "bnbPeakOpenNodes" to s.peakOpenNodes,
        )
        return SolveStats(
            search = SearchStats(
                nodes = SumResult(s.nodesProcessed.toDouble()),
                fails = SumResult((s.prunedByInfeasibility + s.prunedByPropagation).toDouble()),
                peakDepth = MaxResult(s.maxDepth.toDouble()),
                learning = bnbTelemetry,
            ),
        )
    }

    private fun stopReason(): TerminationReason = when {
        polynomial.timeout() -> TerminationReason.Timeout
        polynomial.cancellation() || activeGlobal() -> TerminationReason.Cancelled
        scope == null && declinedResource != null -> TerminationReason.RepresentationDeclined
        else -> TerminationReason.BudgetExhausted
    }

    private fun closeResources() {
        if (lanes.isEmpty()) return
        retainedNodes = lanes.sumOf { it.adapter.completedNodes }
        retainedNative = nativeStats
        retainedWork = retainedNative.workSpent
        retainedResource = declinedResource
        frontier.close()
    }

    override fun close() {
        if (closed) return
        closed = true
        closeResources()
        onProgress(retainedNative, retainedResource, searchStats)
    }
}

private class NonlinearBnbNode(
    var condition: PolynomialCondition,
    val cadWorkBudget: Long = NONLINEAR_NODE_CAD_INITIAL_WORK,
    val cadProjectionBudget: Long = NONLINEAR_NODE_CAD_INITIAL_PROJECTIONS,
    val cadCutoffCount: Int = 0,
) {
    var started: Boolean = false
    var integerBoundsDone: Boolean = false
    var cheapRefuter: NonlinearIntegerRefuter? = null
    var cheapPreStartWork: Long = -1L
    var cheapPreYielded: Boolean = false
    var cheapInterleavedSpent: Long = 0L
    var cheapRefutationDone: Boolean = false
    var congruenceRefuter: Iterator<Boolean?>? = null
    var congruencePreStartWork: Long = -1L
    var congruencePreYielded: Boolean = false
    var congruenceInterleavedSpent: Long = 0L
    var congruenceDone: Boolean = false
    var pendingEnvelope: ExactPolynomialTighteningCursor? = null
    var envelopeDone: Boolean = false
    var postEnvelopeCongruencePending: Boolean = false
    var pendingQuery: QfNraQuery? = null
    var cadWorkSpent: Long = 0L
    var cadCutoffDisabled: Boolean = false
}

private class CadCutoffPoint(private val branch: BnbBranch) : BnbNodePoint {
    override val objective get() = 0.0
    override val certifiedBound get() = 0.0
    override fun check(node: BnbNode, stop: ExecutionControl): BnbIncumbentCheck =
        BnbIncumbentCheck.NeedsBranching(branch)
    override fun fallback(node: BnbNode, stop: ExecutionControl): BnbBranch = branch
}

@Suppress("LongParameterList", "TooManyFunctions")
private class NonlinearIntegerBnbAdapter(
    private val source: NonlinearIntegerProblem,
    private val pins: PolynomialCondition,
    private val lifetime: ExecutionControl,
    private val maximumWork: Long?,
    private val limits: PolynomialLimits,
    private val startNode: () -> Boolean,
    private val stopReason: () -> TerminationReason,
    private val bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    private val initialCadWorkBudget: Long = NONLINEAR_NODE_CAD_INITIAL_WORK,
    private val initialCadProjectionBudget: Long = NONLINEAR_NODE_CAD_INITIAL_PROJECTIONS,
    root: PreparedPolynomialRoot? = null,
) : BnbTheoryAdapter, BnbBranchColumns, AutoCloseable {
    private val work = ArithmeticBudget(lifetime, maximumWork)
    private val arithmetic = PolynomialArithmetic(work, limits).also { work.execution = it.execution }
    private val algebraic = AlgebraicArithmetic(arithmetic)
    private val integerSet = source.integerCoordinates.toSet()
    private val sharedSubresultantCache = ProjectionSubresultantCache(MAX_SHARED_SUBRESULTANT_ENTRIES)

    private var rootState: NonlinearBnbNode? = null
    private var rootSimplifying: Iterator<PolynomialFormula?>? = null
    private var rootNormalized: PolynomialFormula? = root?.normalized
    private var rootCondition: PolynomialCondition = root?.rootCondition ?: pins
    private var preparedRoot: PreparedPolynomialRoot? = root

    // A worker records new reductions privately. Only copy the root between joined batches.
    fun rootForPeer(): PreparedPolynomialRoot = checkNotNull(preparedRoot).let {
        PreparedPolynomialRoot(it.normalized, it.reduction, it.rootCondition)
    }

    private var activeCondition: PolynomialCondition = pins
    private var completedStats = QfNraStats(0, 0, 0)
    private val activeQueries = MutableLongObjectMap<QfNraQuery>()
    private val activeEnvelopes = MutableLongObjectMap<ExactPolynomialTighteningCursor>()
    private var closed = false

    var sliceExpired: () -> Boolean = { false }
    var resource: PolynomialTheoryResource? = null
        private set
    var completedNodes: Long = 0L
        private set

    val workSpent: Long get() = work.spent

    override val numColumns: Int get() = source.integerCoordinates.size
    override val integralObjective: Boolean get() = false
    override fun isSatisfactionComplete(): Boolean = true
    override fun columnKind(column: Int): BnbColumnKind = BnbColumnKind.INTEGER

    override fun columnLower(column: Int): Double {
        val coord = source.integerCoordinates[column]
        return activeCondition.lower[coord]?.toDouble() ?: Double.NEGATIVE_INFINITY
    }

    override fun columnUpper(column: Int): Double {
        val coord = source.integerCoordinates[column]
        return activeCondition.upper[coord]?.toDouble() ?: Double.POSITIVE_INFINITY
    }

    fun snapshotStats(): QfNraStats {
        var total = completedStats
        activeEnvelopes.forEach { _, cursor ->
            total = total.followedBy(cursor.stats)
        }
        activeQueries.forEach { _, query ->
            total = total.followedBy(query.stats)
        }
        return total.copy(workSpent = work.spent)
    }

    private fun stateOf(node: BnbNode): NonlinearBnbNode {
        (node.adapterState as? NonlinearBnbNode)?.let { return it }
        return rootState ?: NonlinearBnbNode(
            pins,
            cadWorkBudget = initialCadWorkBudget,
            cadProjectionBudget = initialCadProjectionBudget,
        ).also { rootState = it }
    }

    @Suppress("ReturnCount")
    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (work()) return BnbPropagationOutcome.Indeterminate(workStopReason())
        val state = stateOf(node)
        if (!state.started) {
            if (!startNode()) {
                return BnbPropagationOutcome.Indeterminate(TerminationReason.BudgetExhausted)
            }
            state.started = true
        }

        val tightenOutcome = tightenNode(node, state)
        if (tightenOutcome != null) return tightenOutcome

        activeCondition = state.condition
        if (state.condition.hasEmptyIntegerWindow(source.integerCoordinates)) {
            return BnbPropagationOutcome.Infeasible()
        }
        return BnbPropagationOutcome.Consistent()
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun tightenNode(node: BnbNode, state: NonlinearBnbNode): BnbPropagationOutcome? {
        try {
            if (!state.integerBoundsDone) {
                arithmetic.step()
                state.condition = if (node.depth == 0) {
                    source.integerBounds(state.condition, arithmetic)
                } else {
                    state.condition.roundIntegerBounds(source.integerCoordinates, arithmetic::step)
                }
                state.integerBoundsDone = true
                if (state.condition.hasEmptyIntegerWindow(source.integerCoordinates)) {
                    state.congruenceDone = true
                    state.envelopeDone = true
                    return BnbPropagationOutcome.Infeasible()
                }
                if (sliceExpired() && !work()) return BnbPropagationOutcome.Paused
            }
            if (rootNormalized == null) {
                prepareRootNormalized(state)?.let { return it }
            }
            if (!state.cheapRefutationDone && !state.cheapPreYielded) {
                advanceCheapIntegerRefutation(node, state)?.let { return it }
            }
            if (!state.congruenceDone && !state.congruencePreYielded) {
                advanceCongruenceBeforeCad(state)?.let { return it }
            }
            if (!state.envelopeDone) {
                advanceEnvelope(node, state)?.let { return it }
            }
            if (!state.cheapRefutationDone && !state.cheapPreYielded) {
                advanceCheapIntegerRefutation(node, state)?.let { return it }
            }
            if (state.postEnvelopeCongruencePending && !state.congruenceDone && !state.congruencePreYielded) {
                advanceCongruenceBeforeCad(state)?.let { return it }
                state.postEnvelopeCongruencePending = false
            }
            if (node.depth == 0 && preparedRoot == null) {
                preparedRoot = PreparedPolynomialRoot(
                    normalized = checkNotNull(rootNormalized),
                    reduction = null,
                    rootCondition = rootCondition,
                )
            }
            return null
        } catch (_: PolynomialInterrupted) {
            finishEnvelope(node, state)
            return if (work()) BnbPropagationOutcome.Indeterminate(workStopReason())
            else BnbPropagationOutcome.Paused
        } catch (limit: PolynomialResourceLimit) {
            finishEnvelope(node, state)
            recordResource(limit.resource)
            return BnbPropagationOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
        }
    }

    @Suppress("ReturnCount")
    private fun prepareRootNormalized(state: NonlinearBnbNode): BnbPropagationOutcome? {
        val simplifying = rootSimplifying ?: run {
            arithmetic.step()
            val fixed = fixedVariables(state.condition)
            val conditioned = state.condition.apply(
                source.formula, source.boolCount, source.numericCount, arithmetic::step,
            )
            conditioned.requireVariableCounts(source.boolCount, source.numericCount, arithmetic::step)
            val normalized = PolynomialFormula.normalize(conditioned, arithmetic, fixed)
            // Root-valid single-atom modular simplifications hold across every descendant node.
            prepareFormulaCongruenceSimplification(
                normalized, integerSet, state.condition, arithmetic,
            ).also { rootSimplifying = it }
        }
        while (true) {
            val simplified = simplifying.next()
            if (simplified != null) {
                rootSimplifying = null
                rootNormalized = simplified
                rootCondition = state.condition
                if (simplified.isConstantFalse) {
                    state.congruenceDone = true
                    state.envelopeDone = true
                    return BnbPropagationOutcome.Infeasible()
                }
                return null
            }
            if (sliceExpired() && !work()) return BnbPropagationOutcome.Paused
        }
    }

    private fun fixedVariables(condition: PolynomialCondition): Map<Int, BigFraction> =
        condition.lower.filter { (id, value) ->
            arithmetic.step()
            condition.upper[id] == value
        }

    private fun unfixedIntegerCoords(condition: PolynomialCondition): Set<Int> {
        val unfixed = LinkedHashSet<Int>(source.integerCoordinates.size)
        for (id in source.integerCoordinates) {
            arithmetic.step()
            val lo = condition.lower[id]
            if (lo == null || condition.upper[id] != lo) unfixed.add(id)
        }
        return unfixed
    }

    @Suppress("ReturnCount")
    private fun collectNodeForcedAtoms(state: NonlinearBnbNode): List<PolynomialAtom>? {
        val baseNormalized = rootNormalized ?: return emptyList()
        val delta = state.condition.deltaFrom(rootCondition, arithmetic::step)
        val fixed = fixedVariables(state.condition)
        val nodeNormalized = if (delta.isEmpty) {
            baseNormalized
        } else {
            baseNormalized.conjoinCondition(delta, source.boolCount, source.numericCount, arithmetic, fixed)
        }
        val forcedNormalized = nodeNormalized.forcedAtoms(arithmetic) ?: return null
        val combined = ArrayList<PolynomialAtom>(forcedNormalized.size)
        combined.addAll(forcedNormalized)
        val rootReduction = preparedRoot?.reduction
        if (rootReduction != null && rootReduction.eliminatedCount > 0) {
            val eliminated = rootReduction.eliminatedVariables
            val filteredFixed = fixed.filterKeys { it !in eliminated }
            val nodeReduced = if (delta.isEmpty) {
                rootReduction.formula
            } else {
                try {
                    rootReduction.formula.conjoinCondition(
                        delta, source.boolCount, source.numericCount, arithmetic, filteredFixed,
                        rootReduction.booleanDefinitions,
                    ) { rootReduction.substituteForward(it, arithmetic) }
                } catch (_: PolynomialResourceLimit) {
                    null
                }
            }
            if (nodeReduced != null) {
                val forcedReduced = nodeReduced.forcedAtoms(arithmetic) ?: return null
                combined.addAll(forcedReduced)
            }
        }
        return combined
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun advanceCheapIntegerRefutation(node: BnbNode, state: NonlinearBnbNode): BnbPropagationOutcome? {
        if (rootNormalized == null) {
            state.cheapRefutationDone = true
            return null
        }
        val refuter = state.cheapRefuter ?: run {
            val forced = collectNodeForcedAtoms(state)
            if (forced == null) {
                state.cheapRefutationDone = true
                state.congruenceDone = true
                state.envelopeDone = true
                return BnbPropagationOutcome.Infeasible()
            }
            NonlinearIntegerRefuter.prepare(forced, integerSet, state.condition, arithmetic).also {
                state.cheapRefuter = it
                state.cheapPreStartWork = work.spent
            }
        }
        if (state.cheapPreStartWork < 0L) state.cheapPreStartWork = work.spent
        while (true) {
            val verdict = refuter.step()
            if (verdict != null) {
                state.cheapRefuter = null
                state.cheapRefutationDone = true
                if (verdict) {
                    state.congruenceDone = true
                    state.envelopeDone = true
                    return BnbPropagationOutcome.Infeasible()
                }
                applyCheapBounds(node, state, refuter.drainTightened())?.let { return it }
                return null
            }
            if (sliceExpired() && !work()) {
                applyCheapBounds(node, state, refuter.drainTightened())?.let { return it }
                return BnbPropagationOutcome.Paused
            }
            if (work.spent - state.cheapPreStartWork >= INTEGER_INTERVAL_INITIAL_QUANTUM) {
                // Retain the unfinished interval worklist to interleave alongside CAD funded from solve work.
                applyCheapBounds(node, state, refuter.drainTightened())?.let { return it }
                state.cheapPreYielded = true
                return null
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth", "ReturnCount")
    private fun applyCheapBounds(
        node: BnbNode,
        state: NonlinearBnbNode,
        cheap: NonlinearIntegerRefutation,
    ): BnbPropagationOutcome? {
        if (cheap.infeasible) {
            state.cheapRefuter = null
            state.cheapRefutationDone = true
            state.congruenceDone = true
            state.envelopeDone = true
            return BnbPropagationOutcome.Infeasible()
        }
        if (cheap.lower.isEmpty() && cheap.upper.isEmpty()) return null
        val lower = state.condition.lower.toMutableMap()
        val upper = state.condition.upper.toMutableMap()
        var tightened = false
        for ((coord, bound) in cheap.lower) {
            arithmetic.step()
            val frac = BigFraction.of(bound, BIG_ONE)
            if (lower[coord]?.let { prev -> frac > prev } != false) {
                lower[coord] = frac
                tightened = true
            }
        }
        for ((coord, bound) in cheap.upper) {
            arithmetic.step()
            val frac = BigFraction.of(bound, BIG_ONE)
            if (upper[coord]?.let { prev -> frac < prev } != false) {
                upper[coord] = frac
                tightened = true
            }
        }
        if (!tightened) return null
        state.condition = PolynomialCondition(state.condition.bools, lower, upper)
        if (state.condition.hasEmptyIntegerWindow(source.integerCoordinates)) {
            state.cheapRefuter = null
            state.cheapRefutationDone = true
            state.congruenceDone = true
            state.envelopeDone = true
            return BnbPropagationOutcome.Infeasible()
        }
        if (node.depth == 0) {
            val delta = state.condition.deltaFrom(rootCondition, arithmetic::step)
            val updated = checkNotNull(rootNormalized).conjoinCondition(
                delta, source.boolCount, source.numericCount, arithmetic, fixedVariables(state.condition),
            )
            rootNormalized = updated
            rootCondition = state.condition
            if (updated.isConstantFalse) {
                state.cheapRefuter = null
                state.cheapRefutationDone = true
                state.congruenceDone = true
                state.envelopeDone = true
                return BnbPropagationOutcome.Infeasible()
            }
        }
        state.congruenceRefuter = null
        state.congruenceDone = false
        state.congruencePreYielded = false
        state.congruencePreStartWork = -1L
        state.congruenceInterleavedSpent = 0L
        return null
    }

    @Suppress("ReturnCount")
    private fun openNodeCongruenceRefuter(state: NonlinearBnbNode): Iterator<Boolean?>? {
        if (rootNormalized == null) return null
        val combined = collectNodeForcedAtoms(state) ?: return null
        return prepareIntegerCongruenceRefutation(combined, integerSet, state.condition, arithmetic)
    }

    @Suppress("ReturnCount")
    private fun advanceCongruenceBeforeCad(state: NonlinearBnbNode): BnbPropagationOutcome? {
        if (rootNormalized == null) return null
        val refuter = state.congruenceRefuter ?: run {
            val opened = openNodeCongruenceRefuter(state)
            if (opened == null) {
                state.congruenceDone = true
                state.envelopeDone = true
                return BnbPropagationOutcome.Infeasible()
            }
            state.congruenceRefuter = opened
            state.congruencePreStartWork = work.spent
            opened
        }
        if (state.congruencePreStartWork < 0L) state.congruencePreStartWork = work.spent
        while (true) {
            val verdict = refuter.next()
            if (verdict != null) {
                state.congruenceRefuter = null
                state.congruenceDone = true
                if (verdict) {
                    state.envelopeDone = true
                    return BnbPropagationOutcome.Infeasible()
                }
                return null
            }
            if (sliceExpired() && !work()) return BnbPropagationOutcome.Paused
            if (work.spent - state.congruencePreStartWork >= CONGRUENCE_INITIAL_QUANTUM) {
                // Retain unfinished modular continuation to interleave alongside CAD funded from solve work.
                state.congruencePreYielded = true
                return null
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun advanceEnvelope(node: BnbNode, state: NonlinearBnbNode): BnbPropagationOutcome? {
        val baseNormalized = rootNormalized ?: run {
            state.envelopeDone = true
            return null
        }
        val cursor = state.pendingEnvelope ?: run {
            val isRoot = node.depth == 0
            val maxProbeWork = if (isRoot) {
                maximumWork?.let { (it - work.spent).coerceAtLeast(0L) / 4 }
            } else null
            val tightenWork = QfNraWork(
                QfNraParams(
                    cancellation = work, maximumWork = null, polynomialLimits = limits,
                    bnbTuning = bnbTuning, lpEngineTuning = lpEngineTuning,
                ),
            )
            val tightenArith = PolynomialArithmetic(tightenWork, limits).also { tightenWork.execution = it.execution }
            ExactPolynomialTighteningCursor(
                normalized = baseNormalized,
                condition = state.condition.deltaFrom(rootCondition, arithmetic::step),
                boolCount = source.boolCount,
                variables = source.numericCount,
                queryVars = unfixedIntegerCoords(state.condition),
                integerColumns = integerSet,
                probeLpBounds = isRoot,
                requireProducts = false,
                arithmetic = tightenArith,
                work = tightenWork,
                maxProbeWork = maxProbeWork,
                bnbTuning = bnbTuning,
                lpEngineTuning = lpEngineTuning,
            ).also {
                state.pendingEnvelope = it
                activeEnvelopes.put(node.id, it)
            }
        }
        while (true) {
            val bounds = arithmetic.execution.handoff { cursor.next() }
            if (bounds != null) {
                finishEnvelope(node, state)
                state.envelopeDone = true
                if (bounds.infeasible) return BnbPropagationOutcome.Infeasible()
                val lower = state.condition.lower.toMutableMap()
                val upper = state.condition.upper.toMutableMap()
                var tightened = false
                for (id in source.integerCoordinates) {
                    arithmetic.step()
                    bounds.lower[id]?.let {
                        val bound = it.ceil()
                        if (lower[id]?.let { prev -> bound > prev } != false) {
                            lower[id] = bound
                            tightened = true
                        }
                    }
                    bounds.upper[id]?.let {
                        val bound = it.floor()
                        if (upper[id]?.let { prev -> bound < prev } != false) {
                            upper[id] = bound
                            tightened = true
                        }
                    }
                }
                if (tightened) {
                    state.condition = PolynomialCondition(state.condition.bools, lower, upper)
                    if (state.condition.hasEmptyIntegerWindow(source.integerCoordinates)) {
                        return BnbPropagationOutcome.Infeasible()
                    }
                    if (node.depth == 0) {
                        val delta = state.condition.deltaFrom(rootCondition, arithmetic::step)
                        val updated = checkNotNull(rootNormalized).conjoinCondition(
                            delta, source.boolCount, source.numericCount, arithmetic, fixedVariables(state.condition),
                        )
                        rootNormalized = updated
                        rootCondition = state.condition
                        if (updated.isConstantFalse) {
                            state.congruenceDone = true
                            return BnbPropagationOutcome.Infeasible()
                        }
                    }
                    state.cheapRefuter = null
                    state.cheapRefutationDone = false
                    state.cheapPreYielded = false
                    state.cheapPreStartWork = -1L
                    state.cheapInterleavedSpent = 0L
                    state.congruenceRefuter = null
                    state.congruenceDone = false
                    state.congruencePreYielded = false
                    state.congruencePreStartWork = -1L
                    state.congruenceInterleavedSpent = 0L
                    state.postEnvelopeCongruencePending = true
                }
                return null
            }
            if (work()) return BnbPropagationOutcome.Indeterminate(workStopReason())
            if (sliceExpired()) return BnbPropagationOutcome.Paused
        }
    }

    private fun finishEnvelope(node: BnbNode, state: NonlinearBnbNode) {
        val cursor = state.pendingEnvelope ?: return
        if (activeEnvelopes.remove(node.id) != null) {
            completedStats = completedStats.followedBy(cursor.stats)
        }
        state.pendingEnvelope = null
        cursor.close()
    }

    private fun openNodeQuery(node: BnbNode, state: NonlinearBnbNode): QfNraQuery = QfNraQuery(
        source.formula,
        source.boolCount,
        source.numericCount,
        QfNraParams(
            cancellation = work, maximumWork = null, polynomialLimits = limits,
            bnbTuning = bnbTuning, lpEngineTuning = lpEngineTuning,
        ),
        state.condition,
        sharedSubresultantCache = sharedSubresultantCache,
        preparedRoot = preparedRoot,
        integerCoordinates = integerSet,
        regionIntegerRefuter = { atoms, arith ->
            refuteFastNonlinearIntegerRegion(atoms, integerSet, state.condition, arith)
        },
    ).also {
        state.pendingQuery = it
        activeQueries.put(node.id, it)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun evaluateNode(
        node: BnbNode,
        stop: ExecutionControl,
        shouldPause: (() -> Boolean)?,
    ): BnbNodeEvaluation {
        val state = stateOf(node)
        activeCondition = state.condition
        var query = state.pendingQuery ?: openNodeQuery(node, state)

        while (true) {
            val beforeCad = work.spent
            val step = try {
                // Keep slice pauses out of the query's own stop token so yield(null) preserves its continuation.
                arithmetic.execution.handoff { query.next() }
            } catch (_: PolynomialInterrupted) {
                finishQuery(node, state, query)
                return BnbNodeEvaluation.Stopped(workStopReason())
            } catch (limit: PolynomialResourceLimit) {
                finishQuery(node, state, query)
                recordResource(limit.resource)
                return BnbNodeEvaluation.Stopped(TerminationReason.RepresentationDeclined)
            }
            state.cadWorkSpent += (work.spent - beforeCad).coerceAtLeast(0L)
            if (step != null) {
                finishQuery(node, state, query, step.stats)
                return classifyRelaxation(step)
            }
            val cheapRefuter = state.cheapRefuter
            if (!state.cheapRefutationDone && cheapRefuter != null && !work()) {
                val earned = (state.cadWorkSpent / INTEGER_INTERVAL_WORK_SHARE_DIVISOR) - state.cheapInterleavedSpent
                if (earned > 0L) {
                    val beforeCheap = work.spent
                    val prevCondition = state.condition
                    try {
                        while (work.spent - beforeCheap < earned) {
                            val verdict = cheapRefuter.step()
                            if (verdict != null) {
                                state.cheapRefuter = null
                                state.cheapRefutationDone = true
                                if (verdict) {
                                    finishQuery(node, state, query)
                                    return BnbNodeEvaluation.Refuted()
                                }
                                break
                            }
                            if (stop() || sliceExpired() || shouldPause?.invoke() == true) break
                        }
                        val tightened = applyCheapBounds(node, state, cheapRefuter.drainTightened())
                        if (tightened is BnbPropagationOutcome.Infeasible) {
                            finishQuery(node, state, query)
                            return BnbNodeEvaluation.Refuted()
                        }
                        if (state.condition !== prevCondition) {
                            activeCondition = state.condition
                            if (state.congruenceRefuter == null && !state.congruenceDone) {
                                val reopened = openNodeCongruenceRefuter(state)
                                if (reopened == null) {
                                    state.congruenceDone = true
                                    finishQuery(node, state, query)
                                    return BnbNodeEvaluation.Refuted()
                                }
                                state.congruenceRefuter = reopened
                            }
                            finishQuery(node, state, query)
                            query = openNodeQuery(node, state)
                        }
                    } catch (_: PolynomialInterrupted) {
                        finishQuery(node, state, query)
                        return BnbNodeEvaluation.Stopped(workStopReason())
                    } catch (limit: PolynomialResourceLimit) {
                        finishQuery(node, state, query)
                        recordResource(limit.resource)
                        return BnbNodeEvaluation.Stopped(TerminationReason.RepresentationDeclined)
                    } finally {
                        state.cheapInterleavedSpent += (work.spent - beforeCheap).coerceAtLeast(0L)
                    }
                }
            }
            val refuter = state.congruenceRefuter
            if (!state.congruenceDone && refuter != null && !work()) {
                val earned = (state.cadWorkSpent / CONGRUENCE_WORK_SHARE_DIVISOR) - state.congruenceInterleavedSpent
                if (earned > 0L) {
                    val beforeCongruence = work.spent
                    try {
                        while (work.spent - beforeCongruence < earned) {
                            val verdict = refuter.next()
                            if (verdict != null) {
                                state.congruenceRefuter = null
                                state.congruenceDone = true
                                if (verdict) {
                                    finishQuery(node, state, query)
                                    return BnbNodeEvaluation.Refuted()
                                }
                                break
                            }
                            if (stop() || sliceExpired() || shouldPause?.invoke() == true) break
                        }
                    } catch (_: PolynomialInterrupted) {
                        finishQuery(node, state, query)
                        return BnbNodeEvaluation.Stopped(workStopReason())
                    } finally {
                        state.congruenceInterleavedSpent += (work.spent - beforeCongruence).coerceAtLeast(0L)
                    }
                }
            }
            if (work()) continue
            if (state.cadWorkSpent >= NONLINEAR_NODE_CAD_FRACTIONAL_WORK) {
                query.fallbackWitness?.let { fallback ->
                    finishQuery(node, state, query)
                    return algebraicPoint(fallback)
                }
            }
            val cutoffExceeded = state.cadWorkSpent >= state.cadWorkBudget ||
                query.stats.projectedPolynomials >= state.cadProjectionBudget
            if (!state.cadCutoffDisabled && cutoffExceeded) {
                query.fallbackWitness?.let { fallback ->
                    finishQuery(node, state, query)
                    return algebraicPoint(fallback)
                }
                when (val cutoff = tryCadCutoffBranch(state)) {
                    CutoffOutcome.Infeasible -> {
                        finishQuery(node, state, query)
                        return BnbNodeEvaluation.Refuted()
                    }
                    CutoffOutcome.NoSplit -> state.cadCutoffDisabled = true
                    is CutoffOutcome.Split -> {
                        finishQuery(node, state, query)
                        return CadCutoffPoint(cutoff.branch)
                    }
                    CutoffOutcome.Interrupted -> {
                        finishQuery(node, state, query)
                        return BnbNodeEvaluation.Stopped(workStopReason())
                    }
                    is CutoffOutcome.ResourceDeclined -> {
                        finishQuery(node, state, query)
                        recordResource(cutoff.resource)
                        return BnbNodeEvaluation.Stopped(TerminationReason.RepresentationDeclined)
                    }
                }
            }
            if (stop() || sliceExpired() || shouldPause?.invoke() == true) {
                return BnbNodeEvaluation.Paused()
            }
        }
    }

    private sealed interface CutoffOutcome {
        data object Infeasible : CutoffOutcome
        data object NoSplit : CutoffOutcome
        data object Interrupted : CutoffOutcome
        class ResourceDeclined(val resource: PolynomialResource) : CutoffOutcome
        class Split(val branch: BnbBranch) : CutoffOutcome
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun tryCadCutoffBranch(state: NonlinearBnbNode): CutoffOutcome {
        return try {
            val baseNormalized = rootNormalized
            val delta = state.condition.deltaFrom(rootCondition, arithmetic::step)
            val fixed = fixedVariables(state.condition)
            val nodeNormalized = when {
                baseNormalized == null -> null
                delta.isEmpty -> baseNormalized
                else -> baseNormalized.conjoinCondition(
                    delta, source.boolCount, source.numericCount, arithmetic, fixed,
                )
            }
            val nonlinearCounts = MutableIntIntMap()
            if (nodeNormalized != null) {
                for (atom in nodeNormalized.atoms) {
                    arithmetic.step()
                    for (term in atom.polynomial.terms) {
                        val m = term.monomial
                        var degree = 0
                        for (k in 0 until m.variableCount) degree += m.degreeAt(k)
                        if (degree < 2) continue
                        for (k in 0 until m.variableCount) {
                            val v = m.variableAt(k)
                            if (v in integerSet) {
                                nonlinearCounts.put(v, nonlinearCounts.getOrDefault(v, 0) + 1)
                            }
                        }
                    }
                }
            }
            val nextFiniteBudget = saturatedAdd(
                state.cadWorkBudget,
                (state.cadWorkBudget ushr NONLINEAR_NODE_CAD_FINITE_GROWTH_SHIFT).coerceAtLeast(1L),
            )
            val nextFiniteProjections = saturatedAdd(
                state.cadProjectionBudget,
                (state.cadProjectionBudget ushr NONLINEAR_NODE_CAD_FINITE_GROWTH_SHIFT).coerceAtLeast(1L),
            )
            val nextOpenBudget = saturatedMul(state.cadWorkBudget, NONLINEAR_NODE_CAD_WORK_GROWTH)
            val nextOpenProjections = saturatedMul(state.cadProjectionBudget, NONLINEAR_NODE_CAD_WORK_GROWTH)
            val nextCutoffs = state.cadCutoffCount + 1

            // 1. Small-span nonlinear integers (`span <= 2`, e.g. `{0, 1}` or `{-1, 0, 1}`): fixing every value
            //    linearizes bilinear products across all children immediately.
            var bestSmallCol = -1
            var bestSmallSpan = Long.MAX_VALUE
            var bestSmallScore = 0
            for (col in 0 until numColumns) {
                arithmetic.step()
                val coord = source.integerCoordinates[col]
                val lo = state.condition.lower[coord]?.ceilInteger() ?: continue
                val hi = state.condition.upper[coord]?.floorInteger() ?: continue
                if (lo >= hi) continue
                val span = hi - lo
                if (!span.fitsLong()) continue
                val spanLong = span.toLongExact()
                if (spanLong > NONLINEAR_NODE_CAD_SMALL_SPAN) continue
                val score = nonlinearCounts.getOrDefault(coord, 0)
                if (score <= 0) continue
                val better = bestSmallCol < 0 ||
                    spanLong < bestSmallSpan ||
                    (spanLong == bestSmallSpan && score > bestSmallScore)
                if (better) {
                    bestSmallCol = col
                    bestSmallSpan = spanLong
                    bestSmallScore = score
                }
            }
            if (bestSmallCol >= 0) {
                val coord = source.integerCoordinates[bestSmallCol]
                val lo = requireNotNull(state.condition.lower[coord]).ceilInteger()
                val hi = requireNotNull(state.condition.upper[coord]).floorInteger()
                val branch = if (bestSmallSpan == 1L) {
                    buildCutoffIntegerSplit(
                        state, bestSmallCol, lo, nextFiniteBudget, nextFiniteProjections, nextCutoffs,
                    )
                } else {
                    buildSmallSpanEnumerationBranch(
                        state, bestSmallCol, lo, hi, nextFiniteBudget, nextFiniteProjections, nextCutoffs,
                    )
                }
                return CutoffOutcome.Split(branch)
            }

            // 2. Unassigned Boolean variables unlock unit propagation and richer forced atoms.
            if (nodeNormalized != null) {
                when (val boolId = nodeNormalized.unassignedBooleanDecision(arithmetic)) {
                    PolynomialFormula.BOOLEAN_DECISION_CONFLICT -> return CutoffOutcome.Infeasible
                    PolynomialFormula.NO_BOOLEAN_DECISION -> Unit
                    else -> {
                        val falseCond = state.condition.withBool(boolId, false)
                        val trueCond = state.condition.withBool(boolId, true)
                        val children = listOf(
                            BnbBranchChild(
                                adapterState = NonlinearBnbNode(
                                    falseCond, nextFiniteBudget, nextFiniteProjections, nextCutoffs,
                                ),
                                preferred = true,
                            ),
                            BnbBranchChild(
                                adapterState = NonlinearBnbNode(
                                    trueCond, nextFiniteBudget, nextFiniteProjections, nextCutoffs,
                                ),
                                preferred = false,
                            ),
                        )
                        return CutoffOutcome.Split(BnbBranch(children, BnbBranchSource.ADAPTER))
                    }
                }
            }

            // 3. Finite-domain unfixed integers: prefer nonlinear variables with narrowest width.
            var bestFiniteCol = -1
            var bestFiniteNonlinear = false
            var bestFiniteSpan: BigInt? = null
            var bestFiniteScore = -1
            for (col in 0 until numColumns) {
                arithmetic.step()
                val coord = source.integerCoordinates[col]
                val lo = state.condition.lower[coord]?.ceilInteger() ?: continue
                val hi = state.condition.upper[coord]?.floorInteger() ?: continue
                if (lo >= hi) continue
                val span = hi - lo
                val score = nonlinearCounts.getOrDefault(coord, 0)
                val isNonlinear = score > 0
                val better = when {
                    bestFiniteCol < 0 -> true
                    isNonlinear != bestFiniteNonlinear -> isNonlinear
                    bestFiniteSpan != null && span != bestFiniteSpan -> span < bestFiniteSpan
                    score != bestFiniteScore -> score > bestFiniteScore
                    else -> false
                }
                if (better) {
                    bestFiniteCol = col
                    bestFiniteNonlinear = isNonlinear
                    bestFiniteSpan = span
                    bestFiniteScore = score
                }
            }
            if (bestFiniteCol >= 0) {
                val coord = source.integerCoordinates[bestFiniteCol]
                val lo = requireNotNull(state.condition.lower[coord]).ceilInteger()
                val hi = requireNotNull(state.condition.upper[coord]).floorInteger()
                val mid = lo + (hi - lo) / BIG_TWO
                return CutoffOutcome.Split(
                    buildCutoffIntegerSplit(
                        state, bestFiniteCol, mid, nextFiniteBudget, nextFiniteProjections, nextCutoffs,
                    ),
                )
            }

            // 4. Sign-ambiguous integers: exact sign partition (`x = 0`, `x >= 1`, `x <= -1`) fixes signs.
            var bestSignCol = -1
            var bestSignScore = -1
            for (col in 0 until numColumns) {
                arithmetic.step()
                val coord = source.integerCoordinates[col]
                val lo = state.condition.lower[coord]?.ceilInteger()
                val hi = state.condition.upper[coord]?.floorInteger()
                if (lo != null && hi != null && lo >= hi) continue
                val includesZero = (lo == null || lo.signum() <= 0) && (hi == null || hi.signum() >= 0)
                if (!includesZero) continue
                val score = nonlinearCounts.getOrDefault(coord, 0)
                if (bestSignCol < 0 || score > bestSignScore) {
                    bestSignCol = col
                    bestSignScore = score
                }
            }
            if (bestSignCol >= 0) {
                return CutoffOutcome.Split(
                    buildSignPartitionBranch(state, bestSignCol, nextOpenBudget, nextOpenProjections, nextCutoffs),
                )
            }

            // 5. Half-bounded strictly-signed integers: cycle across candidates so no single variable peels forever.
            val halfBounded = IntArrayList()
            val halfBoundedNonlinear = IntArrayList()
            for (col in 0 until numColumns) {
                arithmetic.step()
                val coord = source.integerCoordinates[col]
                val lo = state.condition.lower[coord]?.ceilInteger()
                val hi = state.condition.upper[coord]?.floorInteger()
                if (lo != null && hi != null) continue
                if (lo == null && hi == null) continue
                halfBounded.add(col)
                if (nonlinearCounts.getOrDefault(coord, 0) > 0) halfBoundedNonlinear.add(col)
            }
            val pool = if (halfBoundedNonlinear.size > 0) halfBoundedNonlinear else halfBounded
            if (pool.size > 0) {
                val col = pool[state.cadCutoffCount % pool.size]
                val coord = source.integerCoordinates[col]
                val lo = state.condition.lower[coord]?.ceilInteger()
                val hi = state.condition.upper[coord]?.floorInteger()
                val splitPoint = if (lo != null) lo else requireNotNull(hi) - BIG_ONE
                return CutoffOutcome.Split(
                    buildCutoffIntegerSplit(
                        state, col, splitPoint, nextOpenBudget, nextOpenProjections, nextCutoffs,
                        preferUpper = lo == null,
                    ),
                )
            }

            CutoffOutcome.NoSplit
        } catch (_: PolynomialInterrupted) {
            CutoffOutcome.Interrupted
        } catch (limit: PolynomialResourceLimit) {
            CutoffOutcome.ResourceDeclined(limit.resource)
        }
    }

    @Suppress("LongParameterList")
    private fun buildCutoffIntegerSplit(
        state: NonlinearBnbNode,
        column: Int,
        exactFloor: BigInt,
        nextBudget: Long,
        nextProjections: Long,
        nextCutoffs: Int,
        preferUpper: Boolean = false,
    ): BnbBranch {
        val coord = source.integerCoordinates[column]
        val downFraction = BigFraction.of(exactFloor, BIG_ONE)
        val upFraction = BigFraction.of(exactFloor + BIG_ONE, BIG_ONE)
        val downCondition = state.condition.tightenUpper(coord, downFraction)
        val upCondition = state.condition.tightenLower(coord, upFraction)
        val fits = exactFloor.fitsLong() && exactFloor.toLongExact() < Long.MAX_VALUE
        return BnbBranch(
            children = integerBranchChildren(
                column = column,
                floorValue = if (fits) exactFloor.toLongExact() else null,
                fraction = 0.5,
                preferUpper = preferUpper,
                downState = NonlinearBnbNode(downCondition, nextBudget, nextProjections, nextCutoffs),
                upState = NonlinearBnbNode(upCondition, nextBudget, nextProjections, nextCutoffs),
            ),
            source = BnbBranchSource.ADAPTER,
            column = column,
        )
    }

    @Suppress("LongParameterList")
    private fun buildSmallSpanEnumerationBranch(
        state: NonlinearBnbNode,
        column: Int,
        lo: BigInt,
        hi: BigInt,
        nextBudget: Long,
        nextProjections: Long,
        nextCutoffs: Int,
    ): BnbBranch {
        val coord = source.integerCoordinates[column]
        val span = (hi - lo).toLongExact().toInt()
        val values = ArrayList<BigInt>(span + 1)
        val includesZero = lo.signum() <= 0 && hi.signum() >= 0
        if (includesZero) values.add(bigIntOf(0L))
        for (offset in 0..span) {
            val v = lo + bigIntOf(offset.toLong())
            if (!includesZero || v.signum() != 0) values.add(v)
        }
        val children = ArrayList<BnbBranchChild>(values.size)
        for (idx in values.indices) {
            val frac = BigFraction.of(values[idx], BIG_ONE)
            val cond = state.condition.tightenLower(coord, frac).tightenUpper(coord, frac)
            children.add(
                BnbBranchChild(
                    adapterState = NonlinearBnbNode(cond, nextBudget, nextProjections, nextCutoffs),
                    preferred = idx == 0,
                    branchColumn = column,
                ),
            )
        }
        return BnbBranch(children, BnbBranchSource.ADAPTER, column)
    }

    private fun buildSignPartitionBranch(
        state: NonlinearBnbNode,
        column: Int,
        nextBudget: Long,
        nextProjections: Long,
        nextCutoffs: Int,
    ): BnbBranch {
        val coord = source.integerCoordinates[column]
        val lo = state.condition.lower[coord]?.ceilInteger()
        val hi = state.condition.upper[coord]?.floorInteger()
        val children = ArrayList<BnbBranchChild>(3)
        // Prefer `x = 0` first because zeroing a nonlinear variable immediately linearizes its products.
        val zeroCond = state.condition.tightenLower(coord, BigFraction.ZERO).tightenUpper(coord, BigFraction.ZERO)
        children.add(
            BnbBranchChild(
                adapterState = NonlinearBnbNode(zeroCond, nextBudget, nextProjections, nextCutoffs),
                preferred = true,
                branchColumn = column,
            ),
        )
        if (hi == null || hi.signum() > 0) {
            val posCond = state.condition.tightenLower(coord, BigFraction.ONE)
            children.add(
                BnbBranchChild(
                    adapterState = NonlinearBnbNode(posCond, nextBudget, nextProjections, nextCutoffs),
                    preferred = false,
                    branchColumn = column,
                ),
            )
        }
        if (lo == null || lo.signum() < 0) {
            val negCond = state.condition.tightenUpper(coord, BigFraction.MINUS_ONE)
            children.add(
                BnbBranchChild(
                    adapterState = NonlinearBnbNode(negCond, nextBudget, nextProjections, nextCutoffs),
                    preferred = false,
                    branchColumn = column,
                ),
            )
        }
        return BnbBranch(children, BnbBranchSource.ADAPTER, column)
    }

    private fun finishQuery(
        node: BnbNode,
        state: NonlinearBnbNode,
        query: QfNraQuery,
        finalStats: QfNraStats? = null,
    ) {
        if (activeQueries.remove(node.id) != null) {
            completedStats = completedStats.followedBy(finalStats ?: query.stats)
        }
        state.pendingQuery = null
        query.close()
    }

    private fun classifyRelaxation(result: QfNraResult): BnbNodeEvaluation = when (result) {
        is QfNraResult.Unsatisfiable -> BnbNodeEvaluation.Refuted()
        is QfNraResult.Unknown -> {
            result.resource?.let(::recordResource)
            val reason = when (result.reason) {
                QfNraReason.ResourceLimit -> TerminationReason.RepresentationDeclined
                QfNraReason.WorkLimit -> TerminationReason.BudgetExhausted
                QfNraReason.Interrupted -> workStopReason()
            }
            BnbNodeEvaluation.Stopped(reason)
        }
        is QfNraResult.Satisfiable -> algebraicPoint(result.assignment)
    }

    private fun algebraicPoint(assignment: QfNraAssignment): BnbNodeEvaluation {
        try {
            val exactInts = arrayOfNulls<BigInt>(numColumns)
            val fractionalFloors = arrayOfNulls<BigInt>(numColumns)
            var firstFractional = -1
            for (col in 0 until numColumns) {
                val coord = source.integerCoordinates[col]
                val realVal = assignment.realValue(coord)
                val exact = algebraic.exactInteger(realVal)
                if (exact != null) {
                    exactInts[col] = exact
                } else {
                    val floorVal = algebraic.ceilInteger(realVal) - BIG_ONE
                    fractionalFloors[col] = floorVal
                    if (firstFractional < 0) firstFractional = col
                }
            }
            return AlgebraicPoint(assignment, exactInts, fractionalFloors, firstFractional)
        } catch (_: PolynomialInterrupted) {
            return BnbNodeEvaluation.Stopped(workStopReason())
        } catch (limit: PolynomialResourceLimit) {
            recordResource(limit.resource)
            return BnbNodeEvaluation.Stopped(TerminationReason.RepresentationDeclined)
        }
    }

    private inner class AlgebraicPoint(
        val assignment: QfNraAssignment,
        val exactInts: Array<BigInt?>,
        val fractionalFloors: Array<BigInt?>,
        val firstFractional: Int,
    ) : BnbNodePoint {
        // Feasibility has a constant objective. Only the exact coordinates determine a split.
        override val objective get() = 0.0
        override val certifiedBound get() = 0.0
        override val guideSize get() = numColumns

        override fun guideValue(column: Int): Double {
            val lower = fractionalFloors[column] ?: return Double.NaN
            val guide = assignment.realValue(source.integerCoordinates[column]).guideDouble
            return fractionalDouble(guide, lower)
        }

        override fun check(node: BnbNode, stop: ExecutionControl) = checkPoint(this)

        override fun split(node: BnbNode, selection: BranchSelection.Split): List<BnbBranchChild> = buildChildren(
            node, selection.column, requireNotNull(fractionalFloors[selection.column]), selection.fraction,
            preferUpper = selection.upGain < selection.downGain,
        )

        override fun fallback(node: BnbNode, stop: ExecutionControl): BnbBranch? {
            val column = firstFractional
            if (column < 0) return null
            val lower = requireNotNull(fractionalFloors[column])
            return BnbBranch(
                buildChildren(node, column, lower, fraction = 0.5, preferUpper = false),
                BnbBranchSource.ADAPTER, column,
            )
        }
    }

    private fun checkPoint(payload: AlgebraicPoint): BnbIncumbentCheck {
        if (payload.firstFractional < 0) {
            return try {
                if (checkNonlinearSource(source.formula, payload.assignment, arithmetic)) {
                    val ints = List(numColumns) { requireNotNull(payload.exactInts[it]) }
                    completedNodes++
                    BnbIncumbentCheck.Feasible(
                        objective = 0.0,
                        exactObjective = BigFraction.ZERO,
                        witness = VerifiedNonlinearWitness(payload.assignment, ints),
                        canCloseLeaf = true,
                    )
                } else {
                    BnbIncumbentCheck.Indeterminate(TerminationReason.RepresentationDeclined)
                }
            } catch (_: PolynomialInterrupted) {
                BnbIncumbentCheck.Indeterminate(workStopReason())
            } catch (limit: PolynomialResourceLimit) {
                recordResource(limit.resource)
                BnbIncumbentCheck.Indeterminate(TerminationReason.RepresentationDeclined)
            }
        }

        // Cheap primal check of rounded integer points; rejected candidates never refute the node.
        when (val rounded = tryRoundedWitnesses(payload)) {
            is RoundedOutcome.Found -> {
                completedNodes++
                return BnbIncumbentCheck.Feasible(
                    objective = 0.0,
                    exactObjective = BigFraction.ZERO,
                    witness = rounded.witness,
                    canCloseLeaf = true,
                )
            }
            is RoundedOutcome.Stopped -> return BnbIncumbentCheck.Indeterminate(rounded.reason)
            RoundedOutcome.None -> Unit
        }

        return BnbIncumbentCheck.NeedsBranching()
    }

    private sealed interface RoundedOutcome {
        data object None : RoundedOutcome
        class Found(val witness: VerifiedNonlinearWitness) : RoundedOutcome
        class Stopped(val reason: TerminationReason) : RoundedOutcome
    }

    @Suppress("ReturnCount")
    private fun tryRoundedWitnesses(payload: AlgebraicPoint): RoundedOutcome {
        val candidates = LinkedHashSet<List<BigInt>>(3)
        fun roundedList(pickUpper: (Int, BigInt) -> Boolean): List<BigInt> = List(numColumns) { col ->
            payload.exactInts[col] ?: run {
                val floorVal = requireNotNull(payload.fractionalFloors[col])
                if (pickUpper(col, floorVal)) floorVal + BIG_ONE else floorVal
            }
        }
        candidates += roundedList { _, _ -> false }
        candidates += roundedList { _, _ -> true }
        candidates += roundedList { col, floorVal ->
            val guide = payload.assignment.realValue(source.integerCoordinates[col]).guideDouble
            guide.isFinite() && floorVal.fitsLong() && guide - floorVal.toLongExact().toDouble() >= 0.5
        }

        val baseReals = payload.assignment.reals
        val baseBools = payload.assignment.bools
        for (ints in candidates) {
            if (work()) return RoundedOutcome.Stopped(workStopReason())
            try {
                val satisfiesPins = ints.indices.all { col ->
                    val coord = source.integerCoordinates[col]
                    val fraction = BigFraction.of(ints[col], BIG_ONE)
                    pins.lower[coord]?.let { fraction >= it } != false &&
                        pins.upper[coord]?.let { fraction <= it } != false
                }
                if (!satisfiesPins) continue
                val reals = baseReals.toMutableList()
                for (col in ints.indices) {
                    reals[source.integerCoordinates[col]] = algebraic.rational(BigFraction.of(ints[col], BIG_ONE))
                }
                val candidate = QfNraAssignment(baseBools, reals)
                if (checkNonlinearSource(source.formula, candidate, arithmetic)) {
                    return RoundedOutcome.Found(VerifiedNonlinearWitness(candidate, ints))
                }
            } catch (_: PolynomialInterrupted) {
                return RoundedOutcome.Stopped(workStopReason())
            } catch (_: PolynomialResourceLimit) {
                return RoundedOutcome.None
            }
        }
        return RoundedOutcome.None
    }

    private fun buildChildren(
        node: BnbNode,
        column: Int,
        exactFloor: BigInt,
        fraction: Double,
        preferUpper: Boolean,
    ): List<BnbBranchChild> {
        val coord = source.integerCoordinates[column]
        val parentCondition = stateOf(node).condition
        val downFraction = BigFraction.of(exactFloor, BIG_ONE)
        val upFraction = BigFraction.of(exactFloor + BIG_ONE, BIG_ONE)
        val downCondition = parentCondition.tightenUpper(coord, downFraction)
        val upCondition = parentCondition.tightenLower(coord, upFraction)

        val fits = exactFloor.fitsLong() && exactFloor.toLongExact() < Long.MAX_VALUE
        return integerBranchChildren(
            column = column,
            floorValue = if (fits) exactFloor.toLongExact() else null,
            fraction = fraction,
            preferUpper = preferUpper,
            downState = NonlinearBnbNode(
                downCondition,
                cadWorkBudget = initialCadWorkBudget,
                cadProjectionBudget = initialCadProjectionBudget,
            ),
            upState = NonlinearBnbNode(
                upCondition,
                cadWorkBudget = initialCadWorkBudget,
                cadProjectionBudget = initialCadProjectionBudget,
            ),
        )
    }

    private fun workStopReason(): TerminationReason = when {
        work.limitReached -> TerminationReason.BudgetExhausted
        else -> stopReason()
    }

    private fun recordResource(declined: PolynomialResource) {
        if (resource == null) resource = declined.theoryResource
    }

    override fun onNodeClosed(node: BnbNode, prunedByBound: Boolean, exactEvidence: Any?) {
        releaseNodeResources(node)
        completedNodes++
    }

    override fun onNodeSplit(node: BnbNode, branch: BnbBranch, children: List<BnbNode>) {
        releaseNodeResources(node)
        completedNodes++
    }

    private fun releaseNodeResources(node: BnbNode) {
        val state = node.adapterState as? NonlinearBnbNode ?: rootState.takeIf { node.depth == 0 } ?: return
        finishEnvelope(node, state)
        state.cheapRefuter = null
        state.congruenceRefuter = null
        state.pendingQuery?.let { finishQuery(node, state, it) }
    }

    override fun close() {
        if (closed) return
        closed = true
        activeEnvelopes.forEach { _, cursor ->
            completedStats = completedStats.followedBy(cursor.stats)
            cursor.close()
        }
        activeEnvelopes.clear()
        activeQueries.forEach { _, query ->
            completedStats = completedStats.followedBy(query.stats)
            query.close()
        }
        activeQueries.clear()
        sharedSubresultantCache.clear()
        preparedRoot = null
        rootNormalized = null
        rootSimplifying = null
    }
}

private fun fractionalDouble(guide: Double, exactFloor: BigInt): Double {
    if (!exactFloor.fitsLong()) return Double.NaN
    val fl = exactFloor.toLongExact()
    if (fl <= -INTEGRAL_DOUBLE_LIMIT.toLong() || fl >= INTEGRAL_DOUBLE_LIMIT.toLong()) return Double.NaN
    val flDouble = fl.toDouble()
    return if (guide.isFinite() && guide > flDouble + 1e-5 && guide < flDouble + 1.0 - 1e-5) {
        guide
    } else {
        flDouble + 0.5
    }
}

private fun PolynomialCondition.withBool(boolId: Int, value: Boolean): PolynomialCondition {
    if (bools[boolId] == value) return this
    val updated = bools.toMutableMap()
    updated[boolId] = value
    return PolynomialCondition(updated, lower, upper)
}

private fun PolynomialCondition.tightenUpper(coord: Int, value: BigFraction): PolynomialCondition {
    val existing = upper[coord]
    if (existing != null && existing <= value) return this
    val updated = upper.toMutableMap()
    updated[coord] = value
    return PolynomialCondition(bools, lower, updated)
}

private fun PolynomialCondition.tightenLower(coord: Int, value: BigFraction): PolynomialCondition {
    val existing = lower[coord]
    if (existing != null && existing >= value) return this
    val updated = lower.toMutableMap()
    updated[coord] = value
    return PolynomialCondition(bools, updated, upper)
}

private fun PolynomialCondition.roundIntegerBounds(
    integerCoordinates: List<Int>,
    step: () -> Unit,
): PolynomialCondition {
    var nextLower: MutableMap<Int, BigFraction>? = null
    var nextUpper: MutableMap<Int, BigFraction>? = null
    for (id in integerCoordinates) {
        step()
        lower[id]?.let {
            val rounded = it.ceil()
            if (rounded > it) {
                (nextLower ?: lower.toMutableMap().also { m -> nextLower = m })[id] = rounded
            }
        }
        upper[id]?.let {
            val rounded = it.floor()
            if (rounded < it) {
                (nextUpper ?: upper.toMutableMap().also { m -> nextUpper = m })[id] = rounded
            }
        }
    }
    return if (nextLower == null && nextUpper == null) this
    else PolynomialCondition(bools, nextLower ?: lower, nextUpper ?: upper)
}

private fun PolynomialCondition.hasEmptyIntegerWindow(integerCoordinates: List<Int>): Boolean =
    integerCoordinates.any { id ->
        val lo = lower[id]
        val hi = upper[id]
        lo != null && hi != null && lo > hi
    }
