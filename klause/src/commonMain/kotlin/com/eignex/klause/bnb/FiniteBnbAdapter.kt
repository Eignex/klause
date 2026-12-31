package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.importVarBounds
import com.eignex.klause.backtrack.selector.boundsMidpoint
import com.eignex.klause.backtrack.timed
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpNodeOverhead
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.bounding.cutExchange
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.cut.AggregationMirSeparator
import com.eignex.klause.lp.cut.AllDifferentSeparator
import com.eignex.klause.lp.cut.BqpCutSeparator
import com.eignex.klause.lp.cut.CliqueCutSeparator
import com.eignex.klause.lp.cut.CutContext
import com.eignex.klause.lp.cut.CutPool
import com.eignex.klause.lp.cut.CutSeparator
import com.eignex.klause.lp.cut.CutSharing
import com.eignex.klause.lp.cut.FlowCoverSeparator
import com.eignex.klause.lp.cut.GccSeparator
import com.eignex.klause.lp.cut.ImpliedBoundSeparator
import com.eignex.klause.lp.cut.KnapsackCoverSeparator
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.cut.RltCutSeparator
import com.eignex.klause.lp.cut.RootCutDeferred
import com.eignex.klause.lp.cut.RootCutInfeasible
import com.eignex.klause.lp.cut.RootCutPoint
import com.eignex.klause.lp.cut.RootCutProgress
import com.eignex.klause.lp.cut.RootCutRound
import com.eignex.klause.lp.cut.RootCutStep
import com.eignex.klause.lp.cut.SchedulingCompletionSeparator
import com.eignex.klause.lp.cut.SharedCut
import com.eignex.klause.lp.cut.SourceCut
import com.eignex.klause.lp.cut.orNull
import com.eignex.klause.lp.cut.separateRootCuts
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.BnbProbeResult
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpLayoutRemap
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.certifiedTightObjectiveLowerBound
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.engine.solveCertificationWork
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.lp.lp
import com.eignex.klause.lp.primal.LpHeuristicSchedule
import com.eignex.klause.lp.primal.LpPrimalScope
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.lp.primal.LpRoundingMode
import com.eignex.klause.lp.primal.PumpPinOutcome
import com.eignex.klause.lp.primal.allDiscreteFixed
import com.eignex.klause.lp.primal.pinGuidedCrossover
import com.eignex.klause.lp.primal.pinTowardLp
import com.eignex.klause.lp.primal.pumpColTarget
import com.eignex.klause.lp.primal.rinsAgreementTolerance
import com.eignex.klause.lp.primal.runFeasibilityPump
import com.eignex.klause.lp.primal.runLocalBranching
import com.eignex.klause.lp.primal.runLpDiving
import com.eignex.klause.lp.primal.runLpRens
import com.eignex.klause.lp.primal.runLpRins
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LeafRealSolver
import com.eignex.klause.lp.relaxation.LpExplanation
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.SessionDomains
import com.eignex.klause.lp.relaxation.floatReals
import com.eignex.klause.lp.relaxation.modelUnder
import com.eignex.klause.lp.relaxation.withCompactedModel
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.projection.selectedFactorProjections
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.ConflictAnalyzer
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.propagation.clause
import com.eignex.klause.propagation.propagatedImplicationGraph
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentSubscription
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.leafLinearEncodingProvider
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.OriginCounts
import com.eignex.klause.util.WorkCursor
import com.eignex.klause.util.sumDown
import com.eignex.klause.util.toOutwardLowerDouble
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedMul
import com.eignex.util.numbers.toLongSaturated
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.round
import kotlin.math.sqrt

// Pluggable finite-domain propagation and LP adapter for `BnbEngine`.
//
// Bridges `PropagationSession`, `CpToLpRelaxation`, `BnbNodeLpDriver`, unified `lp/cut` separators,
// reduced-cost fixing, LP-guided rounding heuristics, and `LeafRealSolver` onto the modular B&B engine.
// In numerical mode (`solveContext.numericalDeductions == true`), performs zero exact certification.
internal class FiniteBnbAdapter(
    val problem: BakedProblem,
    val objective: LinearObjective?,
    val params: BacktrackParams,
    val plan: LpPlan,
    val lpConfig: LpConfig,
    val solveContext: LpSolveContext,
    val sink: SolveStatsSink,
    val session: PropagationSession,
    rootCpLevel: Int,
    private var relaxation: LpRelaxation,
    val driver: BnbNodeLpDriver,
    private val createLeafRealSolver: (() -> LeafRealSolver)?,
    private val conditionalRows: BnbConditionalRows,
    private val boundSupplier: () -> Double,
    private val onLocalIncumbent: (Sample, Double) -> Unit,
    private val onDualBound: (Double) -> Unit,
    private val tuning: BnbTuning = BnbTuning.DEFAULT,
    private val lpTuning: LpTuning = LpTuning.DEFAULT,
    private val primalTuning: LpPrimalTuning = LpPrimalTuning.DEFAULT,
    private val lastPublishedLo: LongArray = LongArray(problem.numIntVars) { problem.rootIntDomain(it).min },
    private val lastPublishedHi: LongArray = LongArray(problem.numIntVars) { problem.rootIntDomain(it).max },
    initialPeerDeductions: Boolean = false,
) : BnbLpAdapter, CutSharing, AutoCloseable {

    private val cpTrail = BnbCpTrail(session, rootCpLevel, ::applyCpStep)
    private val baseRelaxation: LpRelaxation = relaxation
    private val hasAssumptions = !params.assumptions.isEmpty || !params.assumptions.deductions.isEmpty

    // Conditional rows the LP carries for the synced path, with how many of them each path node leaves standing.
    private val bindingRows = IntArrayList()
    private val isBinding = BooleanArray(conditionalRows.rows.size)
    private val cpNodeBindingRows = IntArrayList()
    private var rootBindingRowCount = 0
    private val feasibilityTolerance = solveContext.feasibilityTolerance
    private val rowTolerance = bnbRowTolerance(feasibilityTolerance)
    private val integralityTolerance = lpIntegralityTolerance(feasibilityTolerance)
    private val objectiveClosureTolerance = bnbObjectiveClosureTolerance(feasibilityTolerance)
    private val rinsTolerance = rinsAgreementTolerance(feasibilityTolerance)
    private val probeSideWorkLimit: Long = run {
        val model = relaxation.model
        val extent = model.n.toLong() + model.m.toLong() + model.csc.colPtr[model.n].toLong()
        val factor = lpTuning.bounding.sizeBudgetExtentFactor
        val scaled = extent.coerceAtMost(Long.MAX_VALUE / factor) * factor
        scaled.coerceIn(lpTuning.bounding.initialNodeWorkOps, lpTuning.bounding.maxNodeWorkOps)
    }
    private val discreteRows = BnbDiscreteRows(problem, rowTolerance)
    private val cutPool = CutPool(
        feasibilityTolerance = feasibilityTolerance,
        tuning = lpTuning.cut,
    )
    private val importedCutUses = OriginCounts()
    private val pendingImportedCuts = ArrayList<Pair<Cut, Int>>()
    private val structuralSeparators: List<CutSeparator> = buildSeparators()
    private var nextCutRowId: Long = driver.solver.state.rows.lastId + 1L
    private val roundingFullDepth: Int = tuning.roundingHeuristicFullDepth
    private val roundingCadence: Long = tuning.roundingHeuristicCadence
    private var roundingAttempts = 0L
    private val heuristicSchedule = LpHeuristicSchedule(primalTuning)
    private var rootCutsApplied = false
    private val rootCutProgress = RootCutProgress()
    private var stalledRootCutDeferrals = 0
    private var rootLpNeedsCutResolve = false
    private var pendingRootCutResolveObjective = Double.NaN
    private var lastRootBasis: Basis? = null
    private var lastRootCutResult: BnbNodeLpResult.Optimal? = null
    private var rootLpSolved = false
    private var leftRoot = false
    private var rootBoundObserved = false
    private var globalUnsat = false
    private var rootHasCutoffBounds = false
    private val rootRcFixings = ArrayList<BnbBoundChange>()
    private var driverCutoffDepth: Int = Int.MAX_VALUE
    private var pendingDriverRootPop = false
    private var importedPeerDeductions = initialPeerDeductions
    private var importedPeerClauses = false
    private var pendingResumeSync = false
    private var pendingRootReprocess = false
    private var rootLpDirty = false
    private var inRootSignalSinceLastRestart = false
    private var inRootCutRoundsUsed = 0
    private var sharedRootBoundsCursor = 0
    private var sharedGlobalCutsCursor = 0
    private var attachedSharedTree: BnbSharedTree? = null
    private var attachedSlotId: Int = -1
    private var pendingRestartDualBound: Pair<Double, BigFraction?>? = null
    private var clauseExchangeStarted = false
    private var clauseExchangeEnded = false
    private val pendingLearnedClauses = ArrayList<PendingLearnedClause>()
    private val pendingLearnedKeys = LongHashSet()
    private val pooledIncumbents = params.pooledIncumbents?.let { IncumbentSubscription(it) }
    private var guidedIncumbent: Sample? = null
    private var guidedIncumbentObjective: Double = Double.POSITIVE_INFINITY
    private val rootLpLo = LongArray(relaxation.colVarId.size) { col ->
        val v = relaxation.colVarId[col]
        when {
            v < 0 || relaxation.colRealId[col] >= 0 -> Long.MIN_VALUE
            relaxation.colIsBool[col] -> if (session.boolValue(v) == true) 1L else 0L
            else -> session.intDomain(v).min
        }
    }
    private val rootLpHi = LongArray(relaxation.colVarId.size) { col ->
        val v = relaxation.colVarId[col]
        when {
            v < 0 || relaxation.colRealId[col] >= 0 -> Long.MAX_VALUE
            relaxation.colIsBool[col] -> if (session.boolValue(v) == false) 0L else 1L
            else -> session.intDomain(v).max
        }
    }

    val hasReals: Boolean = problem.numRealVars > 0
    private val hasIncompleteRealProduct: Boolean =
        hasReals && problem.factors.any { it is Product && it.isReal && !it.hasCompleteLpCompletion() }
    private var createdLeafRealSolver: LeafRealSolver? = null
    private var pendingCompactions: ArrayList<LpLayoutRemap>? = null
    private var lastNodeCertModel: LpModel? = null
    private var lastNodeCertDuals: DoubleArray? = null
    private var lastNodeCert: FloatDeductionCertificate? = null
    private var cachedIntegralBaseModel: ExactLpModel? = null
    private var cachedIntegralObjectiveRef: ExactLpObjective? = null
    private var cachedIntegralObjectiveValue: Boolean? = null
    val objectiveConstant: Double = relaxation.objectiveConstant.toDouble()

    init {
        driver.onCompacted = ::onLpCompacted
    }

    override val numColumns: Int get() = relaxation.model.n
    override val integralObjective: Boolean = objective == null || (
        !hasReals &&
            (objective.realCoefficientValues.isEmpty() || objective.realCoefficientValues.all { it == 0.0 })
        )
    override val numericalMode: Boolean get() = solveContext.numericalDeductions

    override fun isSatisfactionComplete(): Boolean = objective == null

    var rootCutRoundsRun: Int = 0
        private set
    var rootCutsAddedCount: Int = 0
        private set
    private var nodeCutOpportunities: Long = 0L
    private var nodeCutWork: Long = 0L
    val totalLpWork: Long
        get() = saturatedAdd(
            saturatedAdd(saturatedAdd(sink.lp.totalWork, driver.probeLpWork), nodeCutWork),
            driver.solver.pendingFloatWork,
        )
    val propagationWork: Long
        get() = session.work

    override fun columnKind(column: Int): BnbColumnKind {
        if (column !in 0 until relaxation.colVarId.size) return BnbColumnKind.REAL
        if (relaxation.colRealId[column] >= 0) return BnbColumnKind.REAL
        if (relaxation.colVarId[column] < 0) return BnbColumnKind.REAL
        return if (relaxation.colIsBool[column]) BnbColumnKind.BOOLEAN else BnbColumnKind.INTEGER
    }

    override fun columnLower(column: Int): Double = columnBound(column, upper = false)

    override fun columnUpper(column: Int): Double = columnBound(column, upper = true)

    private fun columnBound(column: Int, upper: Boolean): Double {
        if (column in relaxation.colVarId.indices) {
            val v = relaxation.colVarId[column]
            if (v >= 0 && relaxation.colRealId[column] < 0) {
                if (relaxation.colIsBool[column]) return if (session.boolValue(v) ?: upper) 1.0 else 0.0
                val domain = session.intDomain(v)
                return (if (upper) domain.max else domain.min).toDouble()
            }
        }
        val bounds = driver.solver.state.model.column(column).bounds
        val side = if (upper) bounds.upper else bounds.lower
        return side?.number?.approximation ?: if (upper) Double.POSITIVE_INFINITY else Double.NEGATIVE_INFINITY
    }

    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (globalUnsat) return BnbPropagationOutcome.Infeasible()
        if (driver.hasPendingFloat(node) && cpTrail.path.lastOrNull() === node) {
            return BnbPropagationOutcome.Consistent()
        }
        if (pendingResumeSync && !driver.solver.floatPaused) {
            pendingResumeSync = false
            syncSharedStateAtRoot(stop, reprocessLp = false)
            if (globalUnsat) return BnbPropagationOutcome.Infeasible()
            if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }
        if (pendingDriverRootPop && !driver.solver.floatPaused) {
            if (!popDriverToRoot(stop)) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }
        if (node.depth > 0) {
            leftRoot = true
            // When this worker steals a non-root node on a shared tree without having solved depth 0
            // locally, settle standing peer clauses at level 0 once and mark root LP available.
            if (!rootLpSolved) rootLpSolved = true
            if (!clauseExchangeStarted && params.clauseExchange != null) {
                when (val imported = importRootClauses(stop)) {
                    is BnbPropagationOutcome.Consistent -> Unit
                    else -> return imported
                }
            }
        }
        flushImportedCuts(stop)
        if (pendingLearnedClauses.isNotEmpty()) {
            flushPendingLearnedClauses(stop)
            if (globalUnsat) return BnbPropagationOutcome.Infeasible()
            if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }

        // 1. Sync finite-domain PropagationSession via LCA.
        val cpSynced = cpTrail.syncTo(node, stop)
        when (cpSynced) {
            true -> Unit
            false -> return BnbPropagationOutcome.Infeasible()
            null -> return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }

        // 2. Sync LP solver via LCA first so its bounds reflect `node`, not the previous sibling.
        val lpSynced = driver.syncTo(node, stop = stop)
        if (driverCutoffDepth >= driver.lastSharedNodes) driverCutoffDepth = Int.MAX_VALUE
        syncBindingRows(driver.lastSharedNodes, driver.syncedPathSize)
        lpSynced.lpRejection(stop)?.let { return it }

        // 3. Collect tightened finite-domain bounds from PropagationSession relative to `node`'s LP model.
        val extraBounds = collectTightenedCpBounds()
        val newRows = newlyBindingRows()
        if (extraBounds.isNotEmpty() || newRows.isNotEmpty()) {
            driver.applyNodeEdits(extraBounds, newRows.map { conditionalRows.rows[it].scoped() }, stop)
                .lpRejection(stop)?.let { return it }
            bindRows(newRows, node)
        }
        return BnbPropagationOutcome.Consistent(extraBounds)
    }

    // Leave the rows of dropped path nodes unbound, and give nodes the path gained the rows that already stand.
    private fun syncBindingRows(shared: Int, pathSize: Int) {
        val kept = minOf(shared, cpNodeBindingRows.size)
        cpNodeBindingRows.truncateTo(kept)
        val standing = if (kept == 0) rootBindingRowCount else cpNodeBindingRows[kept - 1]
        for (at in standing until bindingRows.size) isBinding[bindingRows[at]] = false
        bindingRows.truncateTo(standing)
        while (cpNodeBindingRows.size < pathSize) cpNodeBindingRows.add(standing)
    }

    private fun bindRows(rows: List<Int>, node: BnbNode) {
        if (rows.isEmpty()) return
        for (index in rows) {
            isBinding[index] = true
            bindingRows.add(index)
        }
        if (!cpNodeBindingRows.isEmpty()) cpNodeBindingRows[cpNodeBindingRows.size - 1] = bindingRows.size
        if (node.depth == 0) rootBindingRowCount = bindingRows.size
    }

    // Whether every change stands without a conflict, or null once an interrupted pin leaves the session partial: its
    // unfinished domain mutation admits no further pin.
    private fun applyCpStep(step: BnbNode): Boolean? {
        val handleUnsat: (PropagationResult.Unsat) -> Unit = { unsat ->
            recordCpConflict(unsat, step)
        }
        // Depth-0 reduced-cost fixings stay active in `driver.solver` across `cpTrail.popToRoot()`;
        // replay them at root so `session` never falls wider than `workingModel`.
        if (step.depth == 0 && rootRcFixings.isNotEmpty()) {
            for (change in rootRcFixings) {
                val applied = applyCpBoundChange(change, onUnsat = null)
                if (applied != true) return applied
            }
        }
        for (change in step.boundChanges) {
            val applied = applyCpBoundChange(change, onUnsat = handleUnsat)
            if (applied != true) return applied
        }
        val res = when (val extra = step.decision) {
            is SearchDecision.Bool -> assumeBool(Lit.variable(extra.literal), Lit.isPositive(extra.literal))
            is SearchDecision.IntAtMost -> session.pinIntAtMost(extra.variable, extra.upper)
            is SearchDecision.IntAtLeast -> session.pinIntAtLeast(extra.variable, extra.lower)
            is SearchDecision.IntEqual -> session.pinInt(extra.variable, extra.value)
            is SearchDecision.Theory -> error("Unexpected theory decision on a finite branch")
            null -> return true
        }
        if (res is PropagationResult.Unsat) {
            handleUnsat(res)
            return false
        }
        return if (session.fixpointCancelled) null else true
    }

    private fun applyCpBoundChange(
        change: BnbBoundChange,
        onUnsat: ((PropagationResult.Unsat) -> Unit)?,
    ): Boolean? {
        val col = change.column
        if (col !in relaxation.colVarId.indices) return true
        val v = relaxation.colVarId[col]
        if (v < 0 || relaxation.colRealId[col] >= 0) return true
        return session.pinColumnBound(v, relaxation.colIsBool[col], change, onUnsat)
    }

    private fun assumeBool(id: Int, value: Boolean): PropagationResult = when (session.boolValue(id)) {
        null -> session.pinBool(id, value)
        value -> PropagationResult.Implied.EMPTY
        else -> PropagationResult.Unsat()
    }

    private fun newlyBindingRows(): List<Int> = conditionalRows.rows.indices.filter { index ->
        val row = conditionalRows.rows[index]
        !isBinding[index] && !row.statedByRelaxation && row.op != LinearOp.NE && guardValue(row) == true
    }

    private fun guardValue(row: BnbConditionalRows.Row): Boolean? =
        if (row.guard == Lit.NONE) true
        else session.boolValue(Lit.variable(row.guard))?.let { Lit.evaluate(row.guard, it) }

    private fun collectTightenedCpBounds(): List<BnbBoundChange> {
        val stateModel = driver.solver.state.model
        val changes = ArrayList<BnbBoundChange>()
        val n = minOf(stateModel.n, relaxation.colVarId.size)
        for (col in 0 until n) {
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            val colSpec = stateModel.column(col)
            val origin = colSpec.origin.value
            val lpBounds = colSpec.bounds
            val curLo = lpBounds.lower?.let { side ->
                val shifted = if (origin.isZero) side.number.value else origin + side.number.value
                shifted.ceilInteger().toLongSaturated()
            } ?: Long.MIN_VALUE
            val curHi = lpBounds.upper?.let { side ->
                val shifted = if (origin.isZero) side.number.value else origin + side.number.value
                shifted.floorInteger().toLongSaturated()
            } ?: Long.MAX_VALUE
            addTightenedBounds(col, v, curLo, curHi, changes)
        }
        return changes
    }

    // Add to `out` each bound of the session that is tighter than the `lower` and `upper` the LP has for `col`.
    private fun addTightenedBounds(col: Int, v: Int, lower: Long, upper: Long, out: MutableList<BnbBoundChange>) {
        val min: Long
        val max: Long
        if (relaxation.colIsBool[col]) {
            val value = session.boolValue(v) ?: return
            min = if (value) 1L else Long.MIN_VALUE
            max = if (value) Long.MAX_VALUE else 0L
        } else {
            val domain = session.intDomain(v)
            min = domain.min
            max = domain.max
        }
        if (min > lower) out.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(min)))
        if (max < upper) out.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(max)))
    }

    override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult =
        solveNodeLp(node, warm, stop) { false }

    override fun solveNodeLp(
        node: BnbNode,
        warm: Basis?,
        stop: ExecutionControl,
        shouldPause: () -> Boolean,
    ): BnbNodeLpResult {
        if (node.depth == 0) lastRootCutResult = null
        val effectiveWarm = if (node.depth == 0 && warm == null) lastRootBasis else warm
        if (!driver.hasPendingFloat(node)) sink.lp.observeNodePass()
        val outcome = driver.solveNodeFloat(node, effectiveWarm, stop, sink.lp, shouldPause)
        if (outcome.paused) return cancelledNodeLp(outcome.pivots, paused = true)
        return interpretLpResult(node, outcome.termination, outcome.result, outcome.pivots, stop)
    }

    private fun resolveRootNodePausable(
        node: BnbNode,
        warm: Basis?,
        stop: ExecutionControl,
        pause: () -> Boolean,
    ): BnbNodeLpResult {
        sink.lp.observeSolve()
        val (term, floatRes) = driver.solveCurrentFloat(node, warm, stop, pause = pause)
        val metrics = driver.solver.lastMetrics
        sink.lp.observeEngineCost(LpRoute.ROOT, metrics)
        if (driver.hasPendingFloat(node)) return cancelledNodeLp(metrics.pivots, paused = true)
        return interpretLpResult(node, term, floatRes, metrics.pivots, stop)
    }

    private fun resolveNode(node: BnbNode, warm: Basis?, route: LpRoute, stop: ExecutionControl): BnbNodeLpResult {
        sink.lp.observeSolve()
        val (term, floatRes) = driver.solveCurrentFloat(node, warm, stop)
        val metrics = driver.solver.lastMetrics
        sink.lp.observeEngineCost(route, metrics)
        return interpretLpResult(node, term, floatRes, metrics.pivots, stop)
    }

    private fun interpretLpResult(
        node: BnbNode,
        term: LpFloatTermination?,
        floatRes: FloatLpResult?,
        iters: Int,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        val workingModel = driver.solver.state.ownerWorkingModel()
        if (node.depth == 0) {
            rootLpNeedsCutResolve = false
            if (term != LpFloatTermination.CANCELLED && !stop()) {
                rootLpSolved = true
                if (term == LpFloatTermination.OPTIMAL_CANDIDATE) {
                    lastRootBasis = floatRes?.basis ?: lastRootBasis
                }
            }
        }
        return when (term) {
            LpFloatTermination.INFEASIBLE_CANDIDATE -> {
                if (numericalMode) {
                    val cert = if (workingModel != null && canLearnFromNode(node) && !stop()) {
                        driver.solver.floatFarkasCertificate(stop)
                    } else null
                    val refuted = cert != null || (!stop() && driver.solver.floatRayRefutes(stop))
                    if (refuted) {
                        if (cert != null && workingModel != null) {
                            val curRel = rebindRelaxation(workingModel)
                            LpExplanation.infeasibilityClause(curRel, cert, session)?.let { raw ->
                                recordLpConflictClause(raw, node)
                            }
                        }
                        sink.lp.observeInfeasiblePrune()
                        BnbNodeLpResult.Infeasible(exactCertified = false, iterations = iters)
                    } else if (stop()) {
                        cancelledNodeLp(iters)
                    } else {
                        driver.forgetLiveBasis()
                        driver.solver.discardRetainedBasis()
                        node.fallbackNodeLp(iters, floatRes?.primal)
                    }
                } else {
                    val certified = certifyInfeasibleExact(workingModel, stop)
                    if (certified != null) {
                        if (workingModel != null && canLearnFromNode(node) && !stop()) {
                            val curRel = rebindRelaxation(workingModel)
                            val raw = certified.farkasRay?.let {
                                LpExplanation.infeasibilityClause(curRel, it, session)
                            } ?: certified.infeasibleRows?.let {
                                LpExplanation.premiseClauseForRows(curRel, it, session)
                            }
                            if (raw != null) recordLpConflictClause(raw, node)
                        }
                        sink.lp.observeInfeasiblePrune()
                        BnbNodeLpResult.Infeasible(exactCertified = true, iterations = iters)
                    } else if (stop()) {
                        cancelledNodeLp(iters)
                    } else {
                        // Exact infeasibility declined on float candidate: retain sound inherited dual bound.
                        driver.forgetLiveBasis()
                        driver.solver.discardRetainedBasis()
                        node.fallbackNodeLp(iters, floatRes?.primal)
                    }
                }
            }

            LpFloatTermination.OPTIMAL_CANDIDATE -> {
                val res = floatRes ?: return node.fallbackNodeLp(iters, primal = null)
                val (certBound, exactBound) = computeDualBound(workingModel, res, stop)
                res.toNodeLp(certBound, exactBound, iters, objective = res.objective + objectiveConstant)
            }

            LpFloatTermination.UNBOUNDED_CANDIDATE -> {
                val primal = floatRes?.primal ?: DoubleArray(numColumns)
                val ray = driver.lastFloatRecession?.direction ?: DoubleArray(numColumns)
                BnbNodeLpResult.Unbounded(primal, ray, iters)
            }

            LpFloatTermination.CANCELLED -> cancelledNodeLp(iters)

            else -> if (stop()) {
                cancelledNodeLp(iters)
            } else {
                // Non-fatal LP stop (work/iteration/numerical): preserve parent bound and keep branching.
                node.fallbackNodeLp(iters, floatRes?.primal)
            }
        }
    }

    private fun floatRayRefutes(stop: ExecutionControl): Boolean = driver.solver.floatRayRefutes(stop)

    private fun certifyInfeasibleExact(workingModel: LpModel?, stop: ExecutionControl): CertifiedLpResult? {
        if (workingModel == null || stop()) return null
        val certified = driver.solver.solve(
            warm = null,
            token = stop,
            claim = LpClaim.CONTRADICTION,
        )
        return certified?.takeIf { it.farkasRay != null || it.rationalConflict != null }
    }

    private fun computeDualBound(
        workingModel: LpModel?,
        res: FloatLpResult,
        stop: ExecutionControl,
    ): Pair<Double, BigFraction?> {
        if (objective == null) return 0.0 to (if (numericalMode) null else BigFraction.ZERO)
        if (workingModel == null || stop()) return Double.NEGATIVE_INFINITY to null
        val observer = sink.lp.certificationObserver(LpRoute.NODE)
        if (numericalMode) {
            val state = workingModel.exactState
            val baseModel = state?.baseModel
            val objRef = state?.model?.objective
            val knownIntegral = if (baseModel != null && baseModel === cachedIntegralBaseModel &&
                objRef === cachedIntegralObjectiveRef
            ) {
                cachedIntegralObjectiveValue
            } else {
                null
            }
            val cert = FloatDeductionCertificate.of(
                workingModel,
                res.duals,
                observer,
                feasibilityTolerance = feasibilityTolerance,
                cancellation = stop,
                retainCitations = false,
                knownIntegralObjective = knownIntegral,
            )
            lastNodeCertModel = workingModel
            lastNodeCertDuals = res.duals
            lastNodeCert = cert
            if (cert != null) {
                val isIntObj = cert.isIntegralObjective()
                if (knownIntegral == null && baseModel != null && objRef != null) {
                    cachedIntegralBaseModel = baseModel
                    cachedIntegralObjectiveRef = objRef
                    cachedIntegralObjectiveValue = isIntObj
                }
                val full = sumDown(cert.roundedLowerBound, relaxation.objectiveConstant)
                if (full.isFinite()) return full to null
            }
            // Fallback only if duals could not form a FloatDeductionCertificate (e.g. open side):
            // never over-prune, return -Infinity so search continues safely.
            return Double.NEGATIVE_INFINITY to null
        }
        // Exact mode: Neumaier-Shcherbina / Int128 safe bound, escalating to certifyLpBoundOnly if needed.
        val tight =
            certifiedTightObjectiveLowerBound(workingModel, res.duals, observer, solveContext.certificationPolicy)
        if (tight != null && tight.isFinite()) {
            val exact = BigFraction.ofDouble(tight)?.plus(BigFraction.ofLong(relaxation.objectiveConstant))
            if (exact != null) {
                return exact.toOutwardLowerDouble() to exact
            }
        }
        val boundOnly = certifyLpBoundOnly(
            workingModel,
            res.duals,
            solveContext.reconstructionLimits(workingModel, solveCertificationWork(0L, 0L, stop)),
            stop,
            observer,
            solveContext.certificationPolicy,
            tuning = solveContext.tuning,
        ).bound?.value
        if (boundOnly != null) {
            val fullExact = boundOnly + BigFraction.ofLong(relaxation.objectiveConstant)
            val rounded = if (workingModel.hasIntegralObjective()) {
                fullExact.ceilLongOrNull()?.let(BigFraction::ofLong) ?: fullExact
            } else fullExact
            return rounded.toOutwardLowerDouble() to rounded
        }
        return Double.NEGATIVE_INFINITY to null
    }

    private fun maxRootCutRounds(): Int =
        if (lpConfig.emphasis.ordinal >= com.eignex.klause.lp.bounding.LpEmphasis.AGGRESSIVE.ordinal) {
            tuning.aggressiveRootCutRounds
        } else {
            lpTuning.cut.defaultRootCutRounds
        }

    private fun hasPendingInitialRootCuts(): Boolean =
        !rootCutsApplied && !rootCutProgress.completed && lpConfig.resolved(LpTechnique.CUTS) &&
            (rootLpNeedsCutResolve || rootCutProgress.rounds < maxRootCutRounds())

    override fun deferRootCutsForNextSlice(): Boolean {
        if (rootCutsApplied || !lpConfig.resolved(LpTechnique.CUTS) || rootCutProgress.completed) return false
        if (!rootLpNeedsCutResolve && rootCutProgress.rounds >= maxRootCutRounds()) {
            finishRootCuts()
            return false
        }
        if (stalledRootCutDeferrals >= tuning.rootCutMaxStalledDeferrals) {
            // Yield to branching without abandoning pending progress; later slices or in-root restarts resume it.
            stalledRootCutDeferrals = 0
            return false
        }
        stalledRootCutDeferrals++
        return true
    }

    private fun finishRootCuts() {
        rootCutsApplied = true
        rootCutProgress.completed = true
        pendingRootCutResolveObjective = Double.NaN
        lastRootCutResult = null
    }

    // Bounded root cut rounds through unified `lp/cut` (structural separators + `ModelCutSeparator`
    // Gomory/MIR/c-MIR/`{0, 1/2}`), appending global cuts permanently to `driver.solver` and
    // re-solving warm-started.
    override fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult = separateRootCuts(node, initial, stop = ExecutionControl.Never, sliceStop = stop)

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    override fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
        sliceStop: ExecutionControl,
    ): BnbNodeLpResult {
        if (rootCutsApplied || !lpConfig.resolved(LpTechnique.CUTS)) return initial
        if (allDiscreteFixed(problem, session) && !rootLpNeedsCutResolve) {
            finishRootCuts()
            return initial
        }
        val maxRounds = maxRootCutRounds()
        if (maxRounds <= 0 && !rootLpNeedsCutResolve) {
            finishRootCuts()
            return initial
        }
        if (stop()) return initial
        if (sliceStop()) {
            return if (deferRootCutsForNextSlice()) cancelledNodeLp(0, paused = true) else initial
        }
        // Cap root cut separation to 40% of remaining slice time so rounding heuristics and branching
        // still get budget inside portfolio slices.
        val cutStop = sliceStop.shorten(tuning.rootCutSliceFraction)
        var startPoint = lastRootCutResult?.also { lastRootCutResult = null } ?: initial
        if (rootLpNeedsCutResolve) {
            when (val resumed = solveNodeLp(node, lastRootBasis, stop) { cutStop() }) {
                is BnbNodeLpResult.Optimal -> if (resumed.isFallback) {
                    pendingRootCutResolveObjective = Double.NaN
                    return if (startPoint.isFallback) resumed else startPoint
                } else {
                    startPoint = resumed
                }
                is BnbNodeLpResult.Infeasible -> {
                    finishRootCuts()
                    return resumed
                }
                is BnbNodeLpResult.Indeterminate -> return resumed
                is BnbNodeLpResult.Unbounded -> {
                    finishRootCuts()
                    return resumed
                }
            }
        }
        if (pendingRootCutResolveObjective.isFinite()) {
            val previous = pendingRootCutResolveObjective
            pendingRootCutResolveObjective = Double.NaN
            if (objective != null) {
                rootCutProgress.observeObjective(previous, startPoint.objective, lpTuning.cut)
            }
        }
        if (rootCutProgress.completed || rootCutProgress.rounds >= maxRounds) {
            finishRootCuts()
            if (!sliceStop()) {
                exchangeCuts(sliceStop, flushToLp = true)
            }
            return startPoint
        }
        val roundsBefore = rootCutProgress.rounds
        val result = runRootCuts(
            node = node,
            initial = startPoint,
            maxRounds = maxRounds,
            cutStop = cutStop,
            globalStop = stop,
            progress = rootCutProgress,
            deferOnStop = true,
        )
        val madeRoundProgress = rootCutProgress.rounds > roundsBefore
        if (madeRoundProgress) stalledRootCutDeferrals = 0
        if (result is BnbNodeLpResult.Infeasible) {
            finishRootCuts()
            return result
        }
        val needsDeferral = rootLpNeedsCutResolve || !rootCutProgress.completed
        if (needsDeferral) {
            if (!stop()) {
                val canDefer = rootLpNeedsCutResolve || madeRoundProgress ||
                    stalledRootCutDeferrals < tuning.rootCutMaxStalledDeferrals
                if (canDefer) {
                    if (!madeRoundProgress && !rootLpNeedsCutResolve) stalledRootCutDeferrals++
                    if (!rootLpNeedsCutResolve && result is BnbNodeLpResult.Optimal && !result.isFallback) {
                        lastRootCutResult = result
                    }
                    return cancelledNodeLp(0, paused = true)
                }
                // Yield to branching while retaining pending progress for later slices or in-root restarts.
                stalledRootCutDeferrals = 0
                if (!rootLpNeedsCutResolve && result is BnbNodeLpResult.Optimal && !result.isFallback) {
                    lastRootCutResult = result
                }
            }
            if (!sliceStop()) {
                exchangeCuts(sliceStop, flushToLp = true)
            }
            return result
        }
        finishRootCuts()
        if (!sliceStop()) {
            exchangeCuts(sliceStop, flushToLp = true)
        }
        return result
    }

    @Suppress("LongParameterList")
    private fun runRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        maxRounds: Int,
        cutStop: ExecutionControl,
        globalStop: ExecutionControl = cutStop,
        progress: RootCutProgress = RootCutProgress(),
        deferOnStop: Boolean = false,
        allowExport: Boolean = !hasAssumptions,
    ): BnbNodeLpResult = driver.solver.separateRootCuts(
        initial = rootCutPoint(initial),
        maxRounds = maxRounds,
        numericalMode = numericalMode,
        feasibilityTolerance = feasibilityTolerance,
        stop = cutStop,
        nextRowId = ::takeCutRowId,
        separateStructure = { round, point -> separateStructuralCuts(round, point.primal, cutStop, allowExport) },
        admit = { cut ->
            val intCut = cut.integerCut
            intCut == null || addToCutPool(intCut, relaxation, allowGlobalExport = cut.global && allowExport)
        },
        tuning = lpTuning.cut,
        checkTailingOff = objective != null,
        progress = progress,
        stopBeforeRound = { point -> isIntegralRootOptimum(point, cutStop) },
        resolve = { round, point -> resolveRootCuts(node, round, point, cutStop, globalStop, deferOnStop) },
    )

    @Suppress("ReturnCount")
    private fun isIntegralRootOptimum(point: RootCutPoint<BnbNodeLpResult>, stop: ExecutionControl): Boolean {
        val optimal = point.result as? BnbNodeLpResult.Optimal ?: return false
        if (optimal.isFallback || !isLpDiscreteIntegral(optimal.primal)) return false
        val outcome = tryVerifyRoundedPoint(optimal, stop) as? LeafOutcome.Feasible ?: return false
        if (objective == null) return true
        if (!outcome.optimalCompletion) return false
        if (numericalMode) {
            return optimal.objective.isFinite() &&
                outcome.check.objective <= optimal.objective + objectiveClosureTolerance
        }
        val exactObj = outcome.check.exactObjective ?: return false
        val exactBound = optimal.exactBound ?: return false
        return exactObj <= exactBound
    }

    // Single bounded local cut round at shallow/periodic tree nodes using the live basis.
    override fun separateNodeCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (node.depth <= 0 || node.depth > tuning.nodeCutMaxDepth || tuning.nodeCutMaxCuts <= 0) return initial
        if (!lpConfig.resolved(LpTechnique.CUTS) || initial.isFallback || driver.solver.floatPaused || stop()) {
            return initial
        }
        if (driver.solver.state.depth != node.depth) return initial
        val opportunity = nodeCutOpportunities++
        if (node.depth > tuning.nodeCutFullDepth && (opportunity % tuning.nodeCutCadence) != 0L) return initial
        if (driver.solver.state.rows.activeCount > baseRelaxation.model.m + lpTuning.cut.nodeCutMaxActiveCuts) {
            return initial
        }

        val workingModel = driver.solver.state.ownerWorkingModel() ?: return initial
        val workLimit = lpTuning.cut.nodeCutWorkLimit
        if (workLimit <= 0L) return initial
        val cuts = ModelCutSeparator.separate(
            exactModel = driver.solver.state.model,
            lpModel = workingModel,
            basis = initial.basis,
            primal = initial.primal,
            numericalMode = numericalMode,
            globalBoundsOnly = false,
            maxCuts = tuning.nodeCutMaxCuts,
            workLimit = workLimit,
            stop = stop,
            onWork = { w -> nodeCutWork = saturatedAdd(nodeCutWork, w) },
            feasibilityTolerance = feasibilityTolerance,
            tuning = lpTuning.cut,
            live = initial.basis?.let(driver.solver::liveTableauRowSource),
        )
        if (cuts.isEmpty() || stop()) return initial

        val localRows = cuts.map { cut -> BnbLocalRow(cut.toScopedRow(takeCutRowId())) }
        val applied = driver.applyNodeEdits(emptyList(), localRows, stop)
        if (applied == null || stop()) return initial
        if (!applied) return BnbNodeLpResult.Infeasible(exactCertified = false)
        sink.lp.observeCuts(localRows.size)
        return when (val next = resolveNode(node, initial.basis, LpRoute.NODE, stop)) {
            is BnbNodeLpResult.Infeasible -> next
            is BnbNodeLpResult.Optimal -> if (next.isFallback) initial else next
            is BnbNodeLpResult.Indeterminate -> if (stop()) next else initial
            is BnbNodeLpResult.Unbounded -> initial
        }
    }

    internal fun layoutKey(): BnbTreeLayoutKey = BnbTreeLayoutKey(
        numColumns = baseRelaxation.model.n,
        numericalMode = numericalMode,
        satisfactionOnly = objective == null,
        colVarId = baseRelaxation.colVarId,
        colIsBool = baseRelaxation.colIsBool,
        colRealId = baseRelaxation.colRealId,
        colRealSign = baseRelaxation.colRealSign,
    )

    internal fun attachSharedTree(shared: BnbSharedTree) {
        attachedSharedTree = shared
    }

    override fun shouldTriggerInRootRestart(): Boolean =
        (inRootSignalSinceLastRestart || hasPendingInitialRootCuts()) &&
            !rootHasCutoffBounds && !globalUnsat && !driver.solver.floatPaused

    override fun syncFromSharedTree(shared: BnbSharedTree, slotId: Int, stop: ExecutionControl): Boolean {
        if (attachedSharedTree == null) attachedSharedTree = shared
        if (attachedSlotId < 0) attachedSlotId = slotId
        if (globalUnsat || stop() || driver.solver.floatPaused) return !globalUnsat
        val (newBounds, nextBoundsCursor) = shared.drainRootBounds(sharedRootBoundsCursor, slotId)
        val (newCuts, nextCutsCursor) = shared.drainGlobalCuts(sharedGlobalCutsCursor, slotId)
        if (newBounds.isEmpty()) sharedRootBoundsCursor = nextBoundsCursor
        if (newCuts.isEmpty()) sharedGlobalCutsCursor = nextCutsCursor
        if (newBounds.isEmpty() && newCuts.isEmpty()) return true
        var appliedBounds = false
        if (newBounds.isNotEmpty()) {
            if (session.decisionLevel != cpTrail.rootLevel) popCpToRoot(stop)
            for (change in newBounds) {
                if (stop() || session.fixpointCancelled) break
                val col = change.column
                if (col !in relaxation.colVarId.indices) continue
                val v = relaxation.colVarId[col]
                if (v < 0 || relaxation.colRealId[col] >= 0) continue
                val ok = session.implyColumnBound(v, relaxation.colIsBool[col], change)
                if (!ok) {
                    globalUnsat = true
                    sharedRootBoundsCursor = nextBoundsCursor
                    return false
                }
            }
            if (!stop() && !session.fixpointCancelled) {
                sharedRootBoundsCursor = nextBoundsCursor
                appliedBounds = applyNewRootBoundsToLp(stop)
                if (appliedBounds) {
                    rootLpDirty = true
                    pendingRootReprocess = true
                    inRootSignalSinceLastRestart = true
                }
            }
        }
        if (newCuts.isNotEmpty() && !globalUnsat && !stop()) {
            val restamped = newCuts.map { row ->
                LpScopedRow(takeCutRowId(), row.terms, row.rhs, row.logical, row.metadata, row.cost)
            }
            if (driver.appendGlobalRows(restamped, stop)) {
                sharedGlobalCutsCursor = nextCutsCursor
                rootLpDirty = true
                inRootSignalSinceLastRestart = true
                sink.lp.observeCuts(restamped.size)
            }
        }
        return !globalUnsat
    }

    override fun exportGlobalCuts(): List<SharedCut> =
        if (hasAssumptions) emptyList() else cutPool.exportGlobalCuts()

    override fun exportNewGlobalCuts(): List<SharedCut> =
        if (hasAssumptions) emptyList() else cutPool.drainNewGlobalCuts()

    override fun importCuts(cuts: List<SharedCut>, origins: IntArray) {
        for (i in cuts.indices) {
            val cut = cuts[i].toCut(relaxation) ?: continue
            if (!cut.global) continue
            val origin = origins.getOrElse(i) { CutPool.NO_ORIGIN }
            if (cutPool.add(cut, relaxation, origin)) {
                pendingImportedCuts.add(cut to origin)
            }
        }
    }

    override fun drainImportUses(action: (origin: Int, uses: Long) -> Unit) {
        importedCutUses.drain(action)
        cutPool.drainImportUses(action)
    }

    internal fun exchangeCuts(stop: ExecutionControl, flushToLp: Boolean = true) {
        params.cutExchange?.exchange(this)
        if (flushToLp) flushImportedCuts(stop)
    }

    private fun flushImportedCuts(stop: ExecutionControl) {
        if (pendingImportedCuts.isEmpty() || driver.solver.floatPaused || stop()) return
        val batchLimit = maxOf(1, lpTuning.cut.maxRootCutsPerRound)
        val rows = ArrayList<LpScopedRow>(minOf(pendingImportedCuts.size, batchLimit))
        val origins = IntArrayList()
        var consumed = 0
        while (consumed < pendingImportedCuts.size && rows.size < batchLimit) {
            val (cut, origin) = pendingImportedCuts[consumed++]
            val row = cutToScopedRow(cut, takeCutRowId()) ?: continue
            rows.add(row)
            origins.add(origin)
        }
        if (rows.isEmpty()) {
            if (consumed > 0) pendingImportedCuts.subList(0, consumed).clear()
            return
        }
        if (driver.appendGlobalRows(rows, stop)) {
            pendingImportedCuts.subList(0, consumed).clear()
            rootLpDirty = true
            sink.lp.observeCuts(rows.size)
            for (i in 0 until origins.size) {
                importedCutUses.note(origins[i])
            }
        }
    }

    private fun addToCutPool(cut: Cut, rel: LpRelaxation, allowGlobalExport: Boolean = cut.global): Boolean {
        if (allowGlobalExport && cut.global && !hasAssumptions) {
            val mapped = SourceCut.fromCut(cut, rel).orNull()
            if (mapped != null) {
                return cutPool.add(mapped, checkNotNull(rel.sourceMap))
            }
        }
        return cutPool.add(cut)
    }

    override fun isRootInfeasible(): Boolean = globalUnsat

    override fun mayDependOnExternalCutoff(): Boolean = importedPeerDeductions

    override fun hasPendingRootReprocess(): Boolean =
        pendingRootReprocess && !driver.solver.floatPaused && !globalUnsat

    override fun isNodeRefutedAtRoot(node: BnbNode): Boolean {
        if (session.decisionLevel != cpTrail.rootLevel) return false
        var cursor: BnbNode? = node
        while (cursor != null && cursor.depth > 0) {
            for (change in cursor.boundChanges) {
                val col = change.column
                if (col !in relaxation.colVarId.indices) continue
                val v = relaxation.colVarId[col]
                if (v < 0 || relaxation.colRealId[col] >= 0) continue
                if (session.contradictsColumnBound(v, relaxation.colIsBool[col], change)) return true
            }
            when (val extra = cursor.decision) {
                is SearchDecision.Bool -> {
                    val current = session.boolValue(Lit.variable(extra.literal))
                    if (current != null && !Lit.evaluate(extra.literal, current)) return true
                }
                is SearchDecision.IntAtMost -> if (extra.upper < session.intDomain(extra.variable).min) return true
                is SearchDecision.IntAtLeast -> if (extra.lower > session.intDomain(extra.variable).max) return true
                is SearchDecision.IntEqual -> if (extra.value !in session.intDomain(extra.variable)) return true
                is SearchDecision.Theory -> error("Unexpected theory decision on a finite branch")
                null -> Unit
            }
            cursor = cursor.parent
        }
        return false
    }

    override fun consumeRestartDualBound(): Pair<Double, BigFraction?>? {
        val current = pendingRestartDualBound
        pendingRestartDualBound = null
        return current
    }

    private fun canLearnFromNode(node: BnbNode): Boolean =
        !rootHasCutoffBounds && !cpTrail.hasCutoffPins && !node.dualBoundCap.isFinite()

    private fun canPublishGlobally(node: BnbNode): Boolean =
        canLearnFromNode(node) && !hasAssumptions && !importedPeerDeductions

    private fun recordCpConflict(unsat: PropagationResult.Unsat, step: BnbNode) {
        if (!canLearnFromNode(step)) return
        val learned = unsat.learnedClause?.clause() ?: return
        enqueueLearnedClause(learned.literals, learned.lbd, step)
    }

    private fun recordLpConflictClause(rawClause: IntArray, node: BnbNode) {
        if (!canLearnFromNode(node)) return
        if (rawClause.isEmpty()) {
            globalUnsat = true
            return
        }
        val analyzed = if (session.decisionLevel > cpTrail.rootLevel) {
            session.analyzeConflictClause(rawClause)
        } else {
            ConflictAnalyzer.AnalysisResult.NotApplicable
        }
        if (session.fixpointCancelled) return
        val learned = analyzed.clause()
        if (learned != null) {
            enqueueLearnedClause(learned.literals, learned.lbd, node)
            return
        }
        if (session.refutesRoot(rawClause)) {
            globalUnsat = true
            return
        }
        enqueueLearnedClause(rawClause, rawClause.size, node)
    }

    private fun enqueueLearnedClause(literals: IntArray, lbd: Int, node: BnbNode) {
        if (literals.isEmpty()) {
            globalUnsat = true
            return
        }
        val key = clauseKey(literals)
        if (canPublishGlobally(node)) {
            params.clauseExchange?.publishGlobal(session.asSharedClause(literals, lbd))
        }
        if (pendingLearnedKeys.add(key)) {
            val permanent = literals.size == 1 && !hasAssumptions && !importedPeerDeductions
            pendingLearnedClauses.add(PendingLearnedClause(literals, lbd, permanent))
            inRootSignalSinceLastRestart = true
        }
        if (literals.size == 1) pendingRootReprocess = true
    }

    private fun popCpToRoot(stop: ExecutionControl) {
        val driverHadCutoff = driverCutoffDepth <= driver.solver.state.depth
        cpTrail.popToRoot()
        if (driverHadCutoff && !popDriverToRoot(stop)) pendingDriverRootPop = true
    }

    private fun popDriverToRoot(stop: ExecutionControl): Boolean {
        if (!driver.popToRoot(stop)) return false
        pendingDriverRootPop = false
        driverCutoffDepth = Int.MAX_VALUE
        syncBindingRows(driver.lastSharedNodes, driver.syncedPathSize)
        return true
    }

    private fun flushPendingLearnedClauses(stop: ExecutionControl): Boolean {
        if (pendingLearnedClauses.isEmpty() || globalUnsat || stop() || driver.solver.floatPaused) return false
        if (session.decisionLevel != cpTrail.rootLevel) popCpToRoot(stop)
        var consumed = 0
        var cpTightened = false
        while (consumed < pendingLearnedClauses.size) {
            if (stop() || session.fixpointCancelled) break
            val entry = pendingLearnedClauses[consumed++]
            val res = session.addLearnedClause(Clause(entry.literals), entry.lbd, permanent = entry.permanent)
            if (res is PropagationResult.Unsat) {
                pendingLearnedClauses.clear()
                pendingLearnedKeys.clear()
                globalUnsat = true
                return false
            }
            if (res is PropagationResult.Implied && (!res.isEmpty || !res.deductions.isEmpty)) {
                cpTightened = true
            }
        }
        if (consumed == pendingLearnedClauses.size) {
            pendingLearnedClauses.clear()
            pendingLearnedKeys.clear()
        } else if (consumed > 0) {
            pendingLearnedClauses.subList(0, consumed).clear()
            pendingLearnedKeys.clear()
            for (remaining in pendingLearnedClauses) pendingLearnedKeys.add(clauseKey(remaining.literals))
        }
        publishRootVarBounds()
        val lpTightened = applyNewRootBoundsToLp(stop)
        if (lpTightened) rootLpDirty = true
        if (lpTightened || cpTightened) pendingRootReprocess = true
        return lpTightened || cpTightened
    }

    private fun publishRootVarBounds() {
        if (hasAssumptions || importedPeerClauses || session.decisionLevel != 0) return
        publishGlobalVarBounds(problem, session, params, lastPublishedLo, lastPublishedHi)
    }

    private fun reprocessRootLp(stop: ExecutionControl) {
        if (!rootLpDirty || rootHasCutoffBounds || globalUnsat || stop() || driver.solver.floatPaused) return
        if (!popDriverToRoot(stop)) return
        val outcome = driver.solveRootFloat(stop, sink.lp)
        if (stop()) return
        rootLpDirty = false
        val rootLp = settleRootLp(outcome, stop) ?: return
        val resumeInitialCuts = hasPendingInitialRootCuts()
        if (resumeInitialCuts && lpConfig.resolved(LpTechnique.CUTS) && !globalUnsat &&
            !rootLp.isFallback && !stop()
        ) {
            val cutStop = stop.shorten(tuning.rootCutSliceFraction)
            val syntheticRoot = BnbNode.root(
                bound = rootLp.certifiedBound,
                exactBound = rootLp.exactBound,
                basis = rootLp.basis,
                lpObjective = rootLp.objective,
            )
            when (val cutResult = resumeInitialRootCutsAtRestart(syntheticRoot, rootLp, cutStop)) {
                is BnbNodeLpResult.Infeasible -> globalUnsat = true
                is BnbNodeLpResult.Optimal -> if (!cutResult.isFallback) {
                    recordRestartDualBound(cutResult.certifiedBound, cutResult.exactBound, observeAsRootBound = true)
                }
                else -> Unit
            }
            if (!stop()) {
                exchangeCuts(stop, flushToLp = !globalUnsat)
            }
        }
    }

    private fun clauseKey(literals: IntArray): Long {
        val tokens = LongArray(literals.size) { literals[it].toLong() }
        return SharedClause.contentKey(tokens, tokens.size)
    }

    override fun importRootClauses(stop: ExecutionControl): BnbPropagationOutcome {
        val ex = params.clauseExchange ?: return BnbPropagationOutcome.Consistent()
        if (clauseExchangeStarted) return BnbPropagationOutcome.Consistent()
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (session.decisionLevel != cpTrail.rootLevel) popCpToRoot(stop)
        clauseExchangeStarted = true
        val before = session.pendingClauseAttachments
        ex.onSearchStart(session)
        if (session.pendingClauseAttachments > before || session.hasPendingUnits) {
            importedPeerClauses = true
            if (objective != null) importedPeerDeductions = true
            when (settleImportedClauses(session, stop)) {
                false -> {
                    globalUnsat = true
                    return BnbPropagationOutcome.Infeasible()
                }
                null -> return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
                true -> Unit
            }
            if (applyNewRootBoundsToLp(stop)) {
                rootLpDirty = true
                if (!rootBoundObserved || hasPendingInitialRootCuts()) pendingRootReprocess = true
            }
            if (globalUnsat) return BnbPropagationOutcome.Infeasible()
            if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }
        return BnbPropagationOutcome.Consistent()
    }

    override fun onRestart(stop: ExecutionControl) {
        syncSharedStateAtRoot(stop, reprocessLp = true)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    override fun onInRootRestart(stop: ExecutionControl): BnbInRootRestartOutcome {
        syncSharedStateAtRoot(stop, reprocessLp = false)
        inRootSignalSinceLastRestart = false
        if (globalUnsat || stop() || driver.solver.floatPaused || rootHasCutoffBounds || !rootLpSolved) {
            return BnbInRootRestartOutcome()
        }
        if (session.decisionLevel != cpTrail.rootLevel) {
            popCpToRoot(stop)
            if (stop() || session.fixpointCancelled) return BnbInRootRestartOutcome()
        }
        if (!popDriverToRoot(stop)) return BnbInRootRestartOutcome()

        var rootLp = solveInRootLp(stop) ?: return BnbInRootRestartOutcome()
        val probeFixings = probeAtRoot(rootLp, stop)
        if (globalUnsat || stop()) return BnbInRootRestartOutcome(probeFixings = probeFixings)
        if (probeFixings > 0) {
            publishRootVarBounds()
            if (applyNewRootBoundsToLp(stop)) {
                rootLpDirty = true
            }
            if (globalUnsat || stop()) return BnbInRootRestartOutcome(probeFixings = probeFixings)
            rootLp = solveInRootLp(stop) ?: return BnbInRootRestartOutcome(probeFixings = probeFixings)
        }

        var cutsAdded = 0
        val resumeInitialCuts = hasPendingInitialRootCuts()
        val recoveringRootBound = !rootBoundObserved || resumeInitialCuts
        val maxExtraRounds = minOf(
            tuning.inRootCutRoundsPerRestart,
            (tuning.inRootMaxCutRounds - inRootCutRoundsUsed).coerceAtLeast(0),
        )
        if ((resumeInitialCuts || maxExtraRounds > 0) &&
            lpConfig.resolved(LpTechnique.CUTS) && !rootLp.isFallback && !stop()
        ) {
            val roundsBefore = rootCutRoundsRun
            val cutsBefore = rootCutsAddedCount
            val cutStop = stop.shorten(tuning.rootCutSliceFraction)
            val syntheticRoot = BnbNode.root(
                bound = rootLp.certifiedBound,
                exactBound = rootLp.exactBound,
                basis = rootLp.basis,
                lpObjective = rootLp.objective,
            )
            val cutResult = if (resumeInitialCuts) {
                resumeInitialRootCutsAtRestart(syntheticRoot, rootLp, cutStop)
            } else {
                runRootCuts(
                    syntheticRoot, rootLp, maxExtraRounds, cutStop,
                    allowExport = !hasAssumptions && !importedPeerDeductions,
                )
            }
            if (!resumeInitialCuts) {
                inRootCutRoundsUsed += (rootCutRoundsRun - roundsBefore)
            }
            cutsAdded = rootCutsAddedCount - cutsBefore
            when (cutResult) {
                is BnbNodeLpResult.Infeasible -> {
                    globalUnsat = true
                }
                is BnbNodeLpResult.Optimal -> if (!cutResult.isFallback) {
                    rootLp = cutResult
                }
                else -> Unit
            }
            if (!stop()) {
                exchangeCuts(stop, flushToLp = !globalUnsat)
            }
        }
        if (!globalUnsat && !rootLp.isFallback) {
            recordRestartDualBound(rootLp.certifiedBound, rootLp.exactBound, observeAsRootBound = recoveringRootBound)
        }
        rootLpDirty = false
        return BnbInRootRestartOutcome(probeFixings = probeFixings, cutsAdded = cutsAdded)
    }

    private fun resumeInitialRootCutsAtRestart(
        syntheticRoot: BnbNode,
        rootLp: BnbNodeLpResult.Optimal,
        cutStop: ExecutionControl,
    ): BnbNodeLpResult {
        if (pendingRootCutResolveObjective.isFinite()) {
            val previous = pendingRootCutResolveObjective
            pendingRootCutResolveObjective = Double.NaN
            if (objective != null) {
                rootCutProgress.observeObjective(previous, rootLp.objective, lpTuning.cut)
            }
        }
        rootLpNeedsCutResolve = false
        if (rootCutProgress.completed || rootCutProgress.rounds >= maxRootCutRounds()) {
            finishRootCuts()
            return rootLp
        }
        val cutResult = runRootCuts(
            node = syntheticRoot,
            initial = rootLp,
            maxRounds = maxRootCutRounds(),
            cutStop = cutStop,
            progress = rootCutProgress,
            deferOnStop = false,
            allowExport = !hasAssumptions && !importedPeerDeductions,
        )
        if (rootCutProgress.completed || cutResult is BnbNodeLpResult.Infeasible) {
            finishRootCuts()
        }
        return cutResult
    }

    private fun solveInRootLp(stop: ExecutionControl): BnbNodeLpResult.Optimal? {
        val outcome = driver.solveRootFloat(stop, sink.lp)
        return if (stop()) null else settleRootLp(outcome, stop)
    }

    private fun settleRootLp(outcome: NodeLpSolveOutcome, stop: ExecutionControl): BnbNodeLpResult.Optimal? {
        val workingModel = driver.solver.state.ownerWorkingModel()
        return when (outcome.termination) {
            LpFloatTermination.INFEASIBLE_CANDIDATE -> {
                val refuted = if (numericalMode) {
                    !stop() && driver.solver.floatRayRefutes(stop)
                } else {
                    certifyInfeasibleExact(workingModel, stop) != null
                }
                if (refuted) {
                    sink.lp.observeInfeasiblePrune()
                    globalUnsat = true
                }
                null
            }
            LpFloatTermination.OPTIMAL_CANDIDATE -> {
                val res = outcome.result ?: return null
                rootLpSolved = true
                res.basis?.let { lastRootBasis = it }
                val (rawBound, rawExact) = computeDualBound(workingModel, res, stop)
                recordRestartDualBound(rawBound, rawExact)
                res.toNodeLp(rawBound, rawExact, outcome.pivots, objective = res.objective + objectiveConstant)
            }
            else -> null
        }
    }

    private fun recordRestartDualBound(
        rawBound: Double,
        rawExact: BigFraction?,
        observeAsRootBound: Boolean = false,
    ) {
        val published = if (importedPeerDeductions) {
            minOf(rawBound, externalIncumbentCutoff())
        } else {
            rawBound
        }
        if (importedPeerDeductions) {
            if (published.isFinite()) pendingRestartDualBound = published to null
        } else if (rawBound.isFinite() || rawExact != null) {
            pendingRestartDualBound = rawBound to rawExact
        }
        if (objective != null && published.isFinite() && (!rootBoundObserved || observeAsRootBound)) {
            val tol = if (numericalMode) bnbBoundPruningTolerance(feasibilityTolerance) else 0.0
            val eff = effectiveDualBound(published, integralObjective, tol)
            if (eff.isFinite()) {
                sink.lp.observeRootBound(0, eff)
                rootBoundObserved = true
            }
        }
    }

    // Probe a bounded number of fractional discrete columns at level 0 to discover global fixings or root unsat.
    // Exact mode relies strictly on exact CP propagation; numerical mode may also use bounded float LP probes.
    @Suppress("CyclomaticComplexMethod", "LongMethod", "ReturnCount")
    private fun probeAtRoot(rootLp: BnbNodeLpResult.Optimal, stop: ExecutionControl): Int {
        val maxCandidates = tuning.inRootProbeCandidates
        if (maxCandidates <= 0 || stop() || globalUnsat || session.decisionLevel != cpTrail.rootLevel) return 0
        val primal = rootLp.primal
        val limit = minOf(primal.size, relaxation.colVarId.size)
        val candidates = ArrayList<Pair<Int, Double>>()
        for (col in 0 until limit) {
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            val value = primal[col]
            if (!value.isFinite()) continue
            val fl = floor(value)
            val frac = value - fl
            if (frac <= integralityTolerance || frac >= 1.0 - integralityTolerance) continue
            if (fl < Long.MIN_VALUE.toDouble() || fl >= Long.MAX_VALUE.toDouble()) continue
            val distToHalf = abs(frac - 0.5)
            candidates.add(col to distToHalf)
        }
        if (candidates.isEmpty()) return 0
        candidates.sortBy { it.second }
        val toProbe = minOf(candidates.size, maxCandidates)
        var fixings = 0
        val lpIterCap = if (numericalMode) tuning.inRootProbeLpIterations else 0
        for (idx in 0 until toProbe) {
            if (stop() || session.fixpointCancelled || globalUnsat) break
            val col = candidates[idx].first
            val v = relaxation.colVarId[col]
            val isBool = relaxation.colIsBool[col]
            if (isBool && session.boolValue(v) != null) continue
            val fl = floor(primal[col]).toLong()
            if (!isBool) {
                val dom = session.intDomain(v)
                if (dom.isFixed || fl < dom.min || fl + 1L > dom.max) continue
            }

            var downInf = false
            var upInf = false
            val savedLevel = session.decisionLevel
            val downCp = if (isBool) session.pinBool(v, false) else session.pinIntAtMost(v, fl)
            if (!session.fixpointCancelled && downCp is PropagationResult.Unsat) downInf = true
            session.popToLevel(savedLevel)
            if (session.fixpointCancelled || stop()) break

            val upCp = if (isBool) session.pinBool(v, true) else session.pinIntAtLeast(v, fl + 1L)
            if (!session.fixpointCancelled && upCp is PropagationResult.Unsat) upInf = true
            session.popToLevel(savedLevel)
            if (session.fixpointCancelled || stop()) break

            if (!downInf && !upInf && lpIterCap > 0) {
                val lpProbe = driver.probeColumnFloat(
                    col, fl, rootLp.basis, lpIterCap, stop, workLimit = probeSideWorkLimit,
                    refutes = ::floatRayRefutes,
                )
                if (lpProbe != null) {
                    if (lpProbe.down.infeasible) downInf = true
                    if (lpProbe.up.infeasible) upInf = true
                }
            }

            if (downInf && upInf) {
                globalUnsat = true
                return fixings
            }
            if (downInf || upInf) {
                val res = when {
                    isBool -> session.implyBool(v, downInf)
                    downInf -> session.implyIntAtLeast(v, fl + 1L)
                    else -> session.implyIntAtMost(v, fl)
                }
                if (res is PropagationResult.Unsat) {
                    globalUnsat = true
                    return fixings
                }
                if (session.fixpointCancelled) break
                fixings++
            }
        }
        return fixings
    }

    internal fun onSliceResume(stop: ExecutionControl) {
        if (driver.solver.floatPaused) {
            pollPooledIncumbent()
            pendingResumeSync = true
            return
        }
        pendingResumeSync = false
        syncSharedStateAtRoot(stop, reprocessLp = false)
    }

    internal fun onSlicePause() {
        params.clauseExchange?.onSearchPause(session)
    }

    internal fun onSearchEnd() {
        if (!clauseExchangeEnded) {
            clauseExchangeEnded = true
            params.clauseExchange?.onSearchEnd(session)
        }
        if (!driver.solver.floatPaused) {
            params.cutExchange?.exchange(this)
        }
    }

    private fun syncSharedStateAtRoot(stop: ExecutionControl, reprocessLp: Boolean) {
        pollPooledIncumbent()
        if (globalUnsat || stop() || driver.solver.floatPaused) return
        if (reprocessLp) pendingRootReprocess = false
        exchangeCuts(stop)
        val hasClauseSync = (rootLpSolved || clauseExchangeStarted) && params.clauseExchange != null
        val needsRootPop = reprocessLp || pendingLearnedClauses.isNotEmpty() || hasClauseSync ||
            params.globalVarLowerSupplier != null
        if (needsRootPop) {
            popCpToRoot(stop)
            val learnedTightened = flushPendingLearnedClauses(stop)
            if (globalUnsat || session.fixpointCancelled || stop()) return
            val importedBounds = importGlobalVarBounds(
                problem, session, params, lastPublishedLo, lastPublishedHi,
                onUnsat = { globalUnsat = true },
            )
            if (importedBounds) importedPeerDeductions = true
            if (globalUnsat || session.fixpointCancelled || stop()) return
            val importedClauses = if (hasClauseSync) importPeerClausesAtRoot(stop) else false
            if (globalUnsat || session.fixpointCancelled || stop()) return
            publishRootVarBounds()
            val importedLpTightened = (importedBounds || importedClauses) && applyNewRootBoundsToLp(stop)
            if (importedLpTightened) rootLpDirty = true
            val lpTightened = learnedTightened || importedLpTightened
            if (lpTightened || importedBounds || importedClauses) {
                inRootSignalSinceLastRestart = true
            }
            if (reprocessLp) {
                pendingRootReprocess = false
            } else if (lpTightened || importedBounds || importedClauses) {
                pendingRootReprocess = true
            }
        }
        if (reprocessLp && rootLpSolved) {
            reprocessRootLp(stop)
        }
    }

    private fun importPeerClausesAtRoot(stop: ExecutionControl): Boolean {
        val ex = params.clauseExchange ?: return false
        val before = session.pendingClauseAttachments
        if (!clauseExchangeStarted) {
            clauseExchangeStarted = true
            ex.onSearchStart(session)
        } else {
            ex.onRestart(session)
        }
        if (session.pendingClauseAttachments <= before && !session.hasPendingUnits) {
            return false
        }
        importedPeerClauses = true
        if (objective != null) importedPeerDeductions = true
        if (settleImportedClauses(session, stop) == false) globalUnsat = true
        return true
    }

    private fun applyNewRootBoundsToLp(stop: ExecutionControl): Boolean {
        val tightened = ArrayList<BnbBoundChange>()
        for (col in relaxation.colVarId.indices) {
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            addTightenedBounds(col, v, rootLpLo[col], rootLpHi[col], tightened)
        }
        if (tightened.isEmpty()) return false
        if (!popDriverToRoot(stop)) return false
        when (driver.applyNodeEdits(tightened, emptyList(), stop)) {
            false -> {
                globalUnsat = true
                return false
            }
            true -> {
                for (change in tightened) {
                    val bound = change.bound.value.floorLongOrNull() ?: continue
                    if (change.upper) rootLpHi[change.column] = minOf(rootLpHi[change.column], bound)
                    else rootLpLo[change.column] = maxOf(rootLpLo[change.column], bound)
                }
                if (!hasAssumptions && !importedPeerDeductions && !rootHasCutoffBounds && session.decisionLevel == 0) {
                    attachedSharedTree?.publishRootBounds(attachedSlotId, tightened)
                }
                return true
            }
            null -> return false
        }
    }

    internal fun pollPooledIncumbent() {
        val polled = pooledIncumbents?.poll() ?: return
        if (polled.objective < guidedIncumbentObjective) {
            guidedIncumbent = polled.assignment
            guidedIncumbentObjective = polled.objective
        }
    }

    private fun rootCutPoint(result: BnbNodeLpResult.Optimal): RootCutPoint<BnbNodeLpResult> =
        RootCutPoint(result, result.objective, result.primal, result.basis)

    private fun takeCutRowId(): Long {
        // A conditional row that binds at the root takes ids too.
        nextCutRowId = maxOf(nextCutRowId, driver.solver.state.rows.lastId + 1L)
        return nextCutRowId++
    }

    private fun onLpCompacted(remap: LpLayoutRemap) {
        val workingModel = driver.solver.state.ownerWorkingModel()
        if (workingModel != null) {
            val remaps = pendingCompactions
            relaxation = if (remaps != null && remaps.isNotEmpty()) {
                remaps.add(remap)
                relaxation.withCompactedModel(workingModel, remaps, sources = relaxation.sourceMap).also {
                    remaps.clear()
                }
            } else {
                relaxation.withModel(workingModel, sources = relaxation.sourceMap, remap = remap)
            }
        } else {
            (pendingCompactions ?: ArrayList<LpLayoutRemap>(1).also { pendingCompactions = it }).add(remap)
        }
    }

    private fun rebindRelaxation(workingModel: LpModel): LpRelaxation {
        val remaps = pendingCompactions
        if (remaps != null && remaps.isNotEmpty()) {
            val rebound = relaxation.withCompactedModel(workingModel, remaps)
            remaps.clear()
            relaxation = rebound
            return rebound
        }
        return relaxation.withModel(workingModel)
    }

    // Structural separators from lp/cut (KnapsackCover, Clique, AggregationMir, FlowCover, etc.)
    private fun separateStructuralCuts(
        round: RootCutRound,
        primal: DoubleArray,
        stop: ExecutionControl,
        allowGlobalExport: Boolean,
    ) {
        val curRel = rebindRelaxation(round.model)
        relaxation = curRel
        if (structuralSeparators.isEmpty() || stop()) return
        val ctx = CutContext(
            problem, curRel, primal, session, stop,
            onWork = round::charge,
            feasibilityTolerance = feasibilityTolerance,
            tuning = lpTuning.cut,
        )
        val structuralCap = lpTuning.cut.maxRootCutsPerRound / 2
        if (structuralCap <= 0) return
        val candidates = ArrayList<Cut>()
        for (sep in structuralSeparators) {
            if (stop() || round.workSpent) break
            val produced = sep.separate(ctx)
            round.candidates += produced.size
            for (cut in produced) {
                if (cut.global) candidates.add(cut)
            }
        }
        if (candidates.isEmpty()) return
        if (candidates.size > 1) {
            candidates.sortByDescending { cutEfficacyAt(it, primal) }
        }
        val structural = ArrayList<Cut>(minOf(structuralCap, candidates.size))
        for (cut in candidates) {
            if (structural.size >= structuralCap) break
            if (addToCutPool(cut, curRel, allowGlobalExport = allowGlobalExport)) {
                structural.add(cut)
            }
        }
        for (cut in structural) {
            cutToScopedRow(cut, takeCutRowId())?.let(round.rows::add)
        }
    }

    private fun cutEfficacyAt(cut: Cut, primal: DoubleArray): Double {
        val terms = cut.terms
        var lhs = 0.0
        var normSq = 0.0
        for (i in 0 until terms.size) {
            val col = terms.columnAt(i)
            val c = terms.coefficientAt(i).toDouble()
            if (col in primal.indices) lhs += c * primal[col]
            normSq += c * c
        }
        if (!(normSq > 0.0)) return 0.0
        val rhs = cut.rhs.toDouble()
        val violation = when (cut.rel) {
            Relation.LE -> lhs - rhs
            Relation.GE -> rhs - lhs
            Relation.EQ -> abs(lhs - rhs)
        }
        return if (violation > 0.0) violation / sqrt(normSq) else 0.0
    }

    // Re-solve warm-started from the previous optimal basis (extended with new cut slacks).
    @Suppress("LongParameterList", "ReturnCount")
    private fun resolveRootCuts(
        node: BnbNode,
        round: RootCutRound,
        current: RootCutPoint<BnbNodeLpResult>,
        cutStop: ExecutionControl,
        globalStop: ExecutionControl,
        deferOnStop: Boolean,
    ): RootCutStep<BnbNodeLpResult>? {
        val appendStop = if (deferOnStop) globalStop else cutStop
        val appended = driver.solver.append(emptyList(), round.rows, scoped = false, token = appendStop)
        if (!appended || appendStop()) return null
        if (!hasAssumptions && !importedPeerDeductions) {
            val globalRows = round.rows.filter { it.metadata.global }
            if (globalRows.isNotEmpty()) attachedSharedTree?.publishGlobalCuts(attachedSlotId, globalRows)
        }
        rootCutsAddedCount += round.rows.size
        rootCutRoundsRun++
        sink.lp.observeCuts(round.rows.size)
        sink.lp.observeCutAccounting(round.candidates, round.rows.size, round.totalCuts)
        if (deferOnStop) {
            lastRootBasis = current.basis
            if (cutStop()) {
                rootLpNeedsCutResolve = true
                pendingRootCutResolveObjective = current.objective
                return RootCutDeferred(current.result)
            }
            return when (val next = resolveRootNodePausable(node, current.basis, globalStop) { cutStop() }) {
                is BnbNodeLpResult.Infeasible -> RootCutInfeasible(next)
                is BnbNodeLpResult.Optimal -> if (next.isFallback) null else {
                    lastRootBasis = next.basis
                    rootCutPoint(next)
                }
                is BnbNodeLpResult.Indeterminate -> if (next.paused || cutStop()) {
                    rootLpNeedsCutResolve = true
                    pendingRootCutResolveObjective = current.objective
                    RootCutDeferred(current.result)
                } else {
                    null
                }
                is BnbNodeLpResult.Unbounded -> null
            }
        }
        return when (val next = resolveNode(node, current.basis, LpRoute.ROOT, cutStop)) {
            is BnbNodeLpResult.Infeasible -> RootCutInfeasible(next)
            is BnbNodeLpResult.Optimal -> if (next.isFallback) null else rootCutPoint(next)
            else -> null
        }
    }

    private fun cutToScopedRow(cut: Cut, id: Long): LpScopedRow? {
        val terms = cut.terms
        val size = terms.size
        if (size == 0) return null
        val flip = cut.rel == Relation.GE
        val cols = IntArray(size) { terms.columnAt(it) }
        val rowTerms = ExactLpRowTerms.fromColumns(cols) { idx ->
            val c = terms.coefficientAt(idx)
            if (flip) ExactLpNumber.of(BigFraction.ofLong(c).negated()) else ExactLpNumber.of(c)
        }
        val rhs = if (flip) ExactLpNumber.of(BigFraction.ofLong(cut.rhs).negated()) else ExactLpNumber.of(cut.rhs)
        val zero = ExactLpSide(ExactLpNumber.of(0L))
        val slackBounds = if (cut.rel == Relation.EQ) {
            ExactLpBounds(lower = zero, upper = zero)
        } else {
            ExactLpBounds(lower = zero)
        }
        val slack = ExactLpColumn(slackBounds, integral = false)
        return LpScopedRow(id, rowTerms, rhs, slack, ExactLpRow(global = cut.global))
    }

    override fun applyReducedCostFixing(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbPropagationOutcome {
        if (objective == null || !numericalMode || result.isFallback || !cutoff.isFinite() || stop()) {
            return BnbPropagationOutcome.Consistent()
        }
        val workingModel = driver.solver.state.ownerWorkingModel() ?: return BnbPropagationOutcome.Consistent()
        val cert = if (lastNodeCertModel === workingModel && lastNodeCertDuals === result.duals) {
            lastNodeCert
        } else {
            FloatDeductionCertificate.of(
                workingModel,
                result.duals,
                feasibilityTolerance = feasibilityTolerance,
                cancellation = stop,
                retainCitations = false,
            )
        } ?: return BnbPropagationOutcome.Consistent()
        val fixing = ReducedCostFixing.of(workingModel, cert, cutoff, feasibilityTolerance, objectiveConstant)
            ?: return BnbPropagationOutcome.Consistent()
        if (fixing.infeasible) return BnbPropagationOutcome.Infeasible()
        val n = minOf(workingModel.n, relaxation.colVarId.size)
        var fixedAny = false
        val savedLevel = session.decisionLevel
        for (col in 0 until n) {
            // An interrupted pin leaves an unfinished domain mutation, which admits no further pin.
            if (session.fixpointCancelled) break
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            fixing.onIntegerBound(col) { upper, bound ->
                when (pinReducedCostBound(col, v, upper, bound)) {
                    -1 -> {
                        session.popToLevel(savedLevel)
                        return BnbPropagationOutcome.Infeasible()
                    }
                    1 -> {
                        fixedAny = true
                        sink.lp.observeFix()
                    }
                }
            }
        }
        if (session.fixpointCancelled) {
            session.popToLevel(savedLevel)
            return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }
        if (!fixedAny) return BnbPropagationOutcome.Consistent()
        return commitReducedCostFixings(node, cutoff, savedLevel, stop)
    }

    // Returns 1 if a tighter bound was pinned, 0 if unchanged, or -1 if the reduced-cost bound conflicts.
    private fun pinReducedCostBound(col: Int, v: Int, upper: Boolean, bound: Long): Int {
        if (relaxation.colIsBool[col]) {
            val cur = session.boolValue(v)
            val forced = if (upper) 0L else 1L
            val excludesBoth = if (upper) bound < forced else bound > forced
            if (excludesBoth || (bound == forced && cur == upper)) return -1
            if (bound != forced || cur != null) return 0
            return if (session.pinBool(v, !upper) is PropagationResult.Unsat) -1 else 1
        }
        val dom = session.intDomain(v)
        val empty = if (upper) bound < dom.min else bound > dom.max
        if (empty) return -1
        val tighter = if (upper) bound < dom.max else bound > dom.min
        if (!tighter) return 0
        val pinned = if (upper) session.pinIntAtMost(v, bound) else session.pinIntAtLeast(v, bound)
        return if (pinned is PropagationResult.Unsat) -1 else 1
    }

    // Forward both direct RC fixings and all CP-propagated consequences to the node LP.
    private fun commitReducedCostFixings(
        node: BnbNode,
        cutoff: Double,
        savedLevel: Int,
        stop: ExecutionControl,
    ): BnbPropagationOutcome {
        val lpEdits = collectTightenedCpBounds()
        val newRows = newlyBindingRows()
        if (lpEdits.isNotEmpty() || newRows.isNotEmpty()) {
            val applied = driver.applyNodeEdits(lpEdits, newRows.map { conditionalRows.rows[it].scoped() }, stop)
            if (applied != true) session.popToLevel(savedLevel)
            applied.lpRejection(stop)?.let { return it }
            bindRows(newRows, node)
            if (node.depth == 0) {
                rootHasCutoffBounds = true
                rootRcFixings.addAll(lpEdits)
            } else {
                driverCutoffDepth = minOf(driverCutoffDepth, node.depth)
            }
        } else if (node.depth == 0) {
            rootHasCutoffBounds = true
        }
        // Update recorded CP level for the current node so backtracking restores reduced-cost fixes too.
        cpTrail.retainPins(cutoffRelative = true)
        return BnbPropagationOutcome.Consistent(lpEdits, dualBoundCap = cutoff)
    }

    override fun probeColumn(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        column: Int,
        floorValue: Long,
        iterationLimit: Int,
        stop: ExecutionControl,
    ): BnbProbeResult? {
        val raw = driver.probeColumnFloat(
            column, floorValue, result.basis, iterationLimit, stop, workLimit = probeSideWorkLimit,
            refutes = if (numericalMode) ::floatRayRefutes else null,
        ) ?: return null
        if (objectiveConstant == 0.0) return raw
        return BnbProbeResult(
            down = raw.down.copy(objective = raw.down.objective?.plus(objectiveConstant)),
            up = raw.up.copy(objective = raw.up.objective?.plus(objectiveConstant)),
        )
    }

    override fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        if (result.isFallback) {
            if (stop()) return BnbIncumbentCheck.Paused
            findUnfixedCpBranch()?.let { return BnbIncumbentCheck.NeedsBranching(it) }
            return checkFixedLeaf(node, stop, result)
        }

        // Propagation or reduced-cost fixing may already have fixed every discrete variable in session,
        // even when the pre-fixing LP primal vector still has fractional entries.
        if (allDiscreteFixed(problem, session)) {
            return checkFixedLeaf(node, if (hasReals) stop else params.cancellation, result)
        }

        val allLpDiscreteIntegral = isLpDiscreteIntegral(result.primal)
        if (allLpDiscreteIntegral) {
            val verifyStop = if (hasReals) stop else params.cancellation
            when (val outcome = tryVerifyRoundedPoint(result, verifyStop)) {
                is LeafOutcome.Feasible -> {
                    val fixedLeaf = allDiscreteFixed(problem, session) && outcome.optimalCompletion
                    val numLpOptimal = numericalMode && outcome.optimalCompletion && result.objective.isFinite() &&
                        outcome.check.objective <= result.objective + objectiveClosureTolerance
                    return outcome.check.copy(canCloseLeaf = isSatisfactionComplete() || fixedLeaf || numLpOptimal)
                }
                LeafOutcome.Paused -> return BnbIncumbentCheck.Paused
                is LeafOutcome.Indeterminate -> {
                    if (params.cancellation()) return BnbIncumbentCheck.Indeterminate(outcome.reason)
                    if (verifyStop()) return BnbIncumbentCheck.Paused
                    (violatedRowBranch(result.primal) ?: findUnfixedCpBranch())
                        ?.let { return BnbIncumbentCheck.NeedsBranching(it) }
                    return BnbIncumbentCheck.UnresolvedLeaf(result.certifiedBound, result.exactBound, outcome.reason)
                }
                LeafOutcome.Infeasible -> {
                    // LP discrete columns are integral, but either a CP variable outside LP is unfixed
                    // or a hole/factor rejected the rounded point -> branch on the row it violates, else on an
                    // unfixed CP variable.
                    (violatedRowBranch(result.primal) ?: findUnfixedCpBranch())
                        ?.let { return BnbIncumbentCheck.NeedsBranching(it) }
                    return BnbIncumbentCheck.Infeasible
                }
            }
        }

        // Fractional LP point: periodically run shared primal heuristics (rounding, diving, RINS, and root pump).
        if (!stop() && (node.depth <= roundingFullDepth || roundingAttempts++ % roundingCadence == 0L)) {
            val found = runPrimalHeuristics(node, result, stop)
            if (found != null) {
                return found
            }
        }
        return BnbIncumbentCheck.NeedsBranching(null)
    }

    override fun fallbackBranch(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbBranch? =
        (if (result.isFallback) null else violatedRowBranch(result.primal)) ?: findUnfixedCpBranch()

    override fun checkUnbounded(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): Any? {
        val obj = objective ?: return null
        if (!hasReals || stop() || findUnfixedCpBranch() != null) return null
        val solver = leafRealSolver() ?: return null
        val discrete = fixedSample() ?: return null
        val leaf = solver.solve(discrete, stop, params.toleranceCheck)
        if (leaf.verdict != LpVerdict.UNBOUNDED) return null
        val direction = leaf.direction ?: return null
        if (leaf.toleranceCompletion && params.toleranceCheck == null) return null
        val sample = discrete.copy(reals = leaf.reals, exactReals = leaf.exactReals)
        val tolerated = leaf.toleranceCompletion && params.toleranceCheck?.invoke(sample) == true
        if (problem.factorProjections?.requiresRealSourceCheck == true && !tolerated &&
            verifyRealCoordinates(problem, sample, stop) !is Verification.Accepted
        ) return null
        val accepted = params.toleranceCheck?.invoke(sample) ?: discreteRows.hold(sample, numericalMode)
        if (!accepted) return null
        val exactObj = exactObjective(obj, sample)
        val objDouble = exactObj?.toDouble() ?: obj.evaluate(sample)
        if (!objDouble.isFinite()) return null
        return FiniteBnbUnboundedWitness(sample, objDouble, direction)
    }

    // The row of an open guard may be what bounds the objective, so settle that guard before giving up on the node.
    override fun onUnboundedRelaxation(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? = conditionalRows.rows
        .firstOrNull { !it.statedByRelaxation && guardValue(it) == null && it.blocks(result.direction, rowTolerance) }
        ?.let { boolBranch(Lit.variable(it.guard), preferred = Lit.isPositive(it.guard)) }

    private fun violatedRowBranch(primal: DoubleArray): BnbBranch? {
        for (rowIndex in conditionalRows.rows.indices) {
            val row = conditionalRows.rows[rowIndex]
            val guard = guardValue(row)
            if (guard == false || !row.violatedAt(primal, rowTolerance)) continue
            if (guard == null) {
                val id = Lit.variable(row.guard)
                val column = relaxation.boolColOf[id]
                val taken = column < 0 || Lit.evaluate(row.guard, primal[column] >= 0.5)
                if (taken) return boolBranch(id, preferred = Lit.isPositive(row.guard))
            } else if (row.splits && cpTrail.path.none { (it.adapterState as? SideSplit)?.rowIndex == rowIndex }) {
                val split = SideSplit(rowIndex)
                return BnbBranch(listOf(
                    BnbBranchChild(localRows = listOf(row.below()), adapterState = split, preferred = true),
                    BnbBranchChild(localRows = listOf(row.above()), adapterState = split),
                ), BnbBranchSource.ADAPTER)
            }
        }
        return null
    }

    private fun checkFixedLeaf(
        node: BnbNode,
        stop: ExecutionControl,
        nodeLp: BnbNodeLpResult.Optimal? = null,
    ): BnbIncumbentCheck =
        when (val outcome = completeAndScoreSample(stop, nodeLp)) {
            is LeafOutcome.Feasible -> outcome.check.copy(canCloseLeaf = outcome.optimalCompletion)
            LeafOutcome.Infeasible -> BnbIncumbentCheck.Infeasible
            LeafOutcome.Paused -> BnbIncumbentCheck.Paused
            is LeafOutcome.Indeterminate -> when {
                params.cancellation() -> BnbIncumbentCheck.Indeterminate(outcome.reason)
                stop() -> BnbIncumbentCheck.Paused
                else -> BnbIncumbentCheck.UnresolvedLeaf(
                    nodeLp?.certifiedBound ?: node.dualBound,
                    nodeLp?.exactBound ?: node.exactDualBound,
                    outcome.reason,
                )
            }
        }

    private sealed interface LeafOutcome {
        data class Feasible(
            val check: BnbIncumbentCheck.Feasible,
            val optimalCompletion: Boolean = true,
        ) : LeafOutcome
        data object Infeasible : LeafOutcome
        data object Paused : LeafOutcome
        data class Indeterminate(val reason: TerminationReason) : LeafOutcome
    }

    private fun isLpDiscreteIntegral(primal: DoubleArray): Boolean {
        val limit = minOf(primal.size, relaxation.colVarId.size)
        if (limit == 0 && relaxation.colVarId.isNotEmpty()) return false
        for (col in 0 until limit) {
            if (columnKind(col) == BnbColumnKind.REAL) continue
            val v = primal[col]
            if (!v.isFinite()) return false
            if (abs(v - round(v)) > integralityTolerance) return false
        }
        return true
    }

    private fun tryVerifyRoundedPoint(result: BnbNodeLpResult.Optimal, stop: ExecutionControl): LeafOutcome {
        val primal = result.primal
        val savedLevel = session.decisionLevel
        try {
            val limit = minOf(primal.size, relaxation.colVarId.size)
            for (col in 0 until limit) {
                if (stop()) return LeafOutcome.Paused
                val v = relaxation.colVarId[col]
                if (v < 0 || relaxation.colRealId[col] >= 0) continue
                val rounded = round(primal[col]).toLong()
                val res = if (relaxation.colIsBool[col]) {
                    assumeBool(v, rounded != 0L)
                } else {
                    val dom = session.intDomain(v)
                    if (!dom.contains(rounded)) PropagationResult.Unsat()
                    else if (dom.isFixed) PropagationResult.Implied.EMPTY
                    else session.pinInt(v, rounded)
                }
                if (res is PropagationResult.Unsat) return LeafOutcome.Infeasible
                if (session.fixpointCancelled) return LeafOutcome.Paused
            }
            // Pin any remaining unfixed discrete CP variables (e.g. auxiliary/objective vars outside LP) if trivial.
            for (b in 0 until problem.numBoolVars) {
                if (stop()) return LeafOutcome.Paused
                if (session.boolValue(b) == null) {
                    if (session.pinBool(b, false) is PropagationResult.Unsat) return LeafOutcome.Infeasible
                    if (session.fixpointCancelled) return LeafOutcome.Paused
                }
            }
            for (i in 0 until problem.numIntVars) {
                if (stop()) return LeafOutcome.Paused
                val dom = session.intDomain(i)
                if (!dom.isFixed) {
                    if (session.pinInt(i, dom.min) is PropagationResult.Unsat) return LeafOutcome.Infeasible
                    if (session.fixpointCancelled) return LeafOutcome.Paused
                }
            }
            return completeAndScoreSample(stop, result)
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun runPrimalHeuristics(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        pollPooledIncumbent()
        val guide = guidedIncumbent
        val standingCutoff = minOf(guidedIncumbentObjective, externalIncumbentCutoff())
        var best = tryDirectedRounding(result.primal, guide, stop)
        if (best != null && isSatisfactionComplete()) return best

        val better = { a: BnbIncumbentCheck.Feasible, b: BnbIncumbentCheck.Feasible -> a.objective < b.objective }
        if (guide != null && !stop()) {
            val crossed = tryGuidedCrossover(result.primal, guide, stop)
            val rounded = best
            if (crossed != null && (rounded == null || better(crossed, rounded))) best = crossed
            if (best != null && isSatisfactionComplete()) return best
        }

        fun guideNear(point: BnbIncumbentCheck.Feasible?): Sample = checkNotNull(point?.witness as? Sample ?: guide)
        fun cutoff(point: BnbIncumbentCheck.Feasible?): Double =
            minOf(point?.objective ?: Double.POSITIVE_INFINITY, standingCutoff)
        return heuristicSchedule.run(
            depth = node.depth,
            found = best,
            guided = guide != null,
            anyPoint = isSatisfactionComplete(),
            stop = stop,
            better = better,
            trails = { standingCutoff.isFinite() && it.objective >= standingCutoff },
            rens = { tryLpRens(result, guide, cutoff(it), stop) },
            dive = { tryLpDiving(result, guide, stop) },
            rins = { tryLpRins(result, guideNear(it), cutoff(it), stop) },
            localBranching = { tryLocalBranching(result, guideNear(it), cutoff(it), stop) },
            pump = { tryRootFeasibilityPump(result.primal, stop) },
        )
    }

    private fun tryDirectedRounding(
        primal: DoubleArray,
        guide: Sample?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val nearest = trySingleRounding(primal, LpRoundingMode.NEAREST, guide, stop)
        if (nearest != null || guide != null || stop()) return nearest
        return trySingleRounding(primal, LpRoundingMode.UP, null, stop)
            ?: if (!stop()) trySingleRounding(primal, LpRoundingMode.DOWN, null, stop) else null
    }

    private fun tryGuidedCrossover(
        primal: DoubleArray,
        guide: Sample,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? = completePinnedLeaf(stop) {
        pinGuidedCrossover(problem, session, relaxation, primal, guide, stop)
    }

    private fun trySingleRounding(
        primal: DoubleArray,
        mode: LpRoundingMode,
        guide: Sample?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? = completePinnedLeaf(stop) {
        pinTowardLp(problem, session, relaxation, mode, guide, integralityTolerance) { col ->
            primal.getOrNull(col)?.takeIf { it.isFinite() }
        }
    }

    private fun completePinnedLeaf(stop: ExecutionControl, pin: () -> Sample?): BnbIncumbentCheck.Feasible? =
        inPoppedProbe(stop) {
            val leaf = pin()
            if (leaf == null || stop() || session.fixpointCancelled || session.probeCancelled) {
                null
            } else {
                completeLeaf(stop)
            }
        }

    private fun completeLeaf(stop: ExecutionControl): BnbIncumbentCheck.Feasible? =
        (completeAndScoreSample(stop) as? LeafOutcome.Feasible)?.check

    private fun <T> inPoppedProbe(stop: ExecutionControl, probe: () -> T): T {
        val savedLevel = session.decisionLevel
        return try {
            session.withProbeInvocation(stop, probe)
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    // Runs `search` with the CP session and the node LP both scoped, so every pin and row it adds is undone.
    private fun inPrimalScope(
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
        search: LpPrimalScope<BnbIncumbentCheck.Feasible>.(BnbPrimalLpScope) -> BnbIncumbentCheck.Feasible?,
    ): BnbIncumbentCheck.Feasible? = inPoppedProbe(stop) {
        driver.withPrimalScope(result.basis, stop) { lpScope ->
            LpPrimalScope<BnbIncumbentCheck.Feasible>(
                problem = problem,
                session = session,
                relaxation = relaxation,
                objectiveConstant = objectiveConstant,
                objectiveClosureTolerance = objectiveClosureTolerance,
                integralityTolerance = integralityTolerance,
                tuning = primalTuning,
                stop = stop,
                resolveLp = { iterLimit, stepStop ->
                    lpScope.assertBoundsAndSolve(collectTightenedCpBounds(), probeSideWorkLimit, iterLimit, stepStop)
                },
                completeLeaf = ::completeLeaf,
            ).search(lpScope)
        }
    }

    private fun tryLpDiving(
        result: BnbNodeLpResult.Optimal,
        guide: Sample?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (stop() || primalTuning.divingMaxSteps <= 0) return null
        return inPrimalScope(result, stop) { runLpDiving(result.primal, guide, primalTuning.divingMaxSteps) }
    }

    private fun tryLpRins(
        result: BnbNodeLpResult.Optimal,
        guide: Sample,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (stop()) return null
        return inPrimalScope(result, stop) { runLpRins(result.primal, guide, cutoff, rinsTolerance) }
    }

    private fun tryLpRens(
        result: BnbNodeLpResult.Optimal,
        guide: Sample?,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (stop()) return null
        return inPrimalScope(result, stop) { runLpRens(result.primal, guide, cutoff) }
    }

    private fun tryLocalBranching(
        result: BnbNodeLpResult.Optimal,
        guide: Sample,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (stop()) return null
        return inPrimalScope(result, stop) { lpScope ->
            runLocalBranching(guide, cutoff, takeCutRowId()) { row, iterLimit, stepStop ->
                lpScope.appendRowAndSolve(row, collectTightenedCpBounds(), probeSideWorkLimit, iterLimit, stepStop)
            }
        }
    }

    private fun tryRootFeasibilityPump(
        initialPrimal: DoubleArray,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val baseModel = baseRelaxation.model
        if (primalTuning.pumpRounds <= 0 || baseModel.exactState != null || baseModel.sense != Sense.MINIMIZE ||
            baseModel.n == 0 || stop()
        ) return null
        val pumpStop = stop.shorten(primalTuning.pumpSliceFraction)
        return runFeasibilityPump(
            problem = problem,
            initialRelaxation = baseRelaxation,
            initialPrimal = initialPrimal,
            rounds = primalTuning.pumpRounds,
            maxRestarts = primalTuning.pumpMaxRestarts,
            minFlip = primalTuning.pumpMinFlip,
            randomSeed = params.randomSeed ?: 0L,
            integralityTolerance = integralityTolerance,
            stop = pumpStop,
            solveDistanceLp = ::solvePumpDistanceLp,
            tryPinAndAccept = { rel, intTarget, boolTarget, stepStop ->
                inPoppedProbe(stepStop) {
                    val leaf = pinTowardLp(
                        problem = problem,
                        session = session,
                        relaxation = rel,
                        rounding = LpRoundingMode.NEAREST,
                        integralityTolerance = integralityTolerance,
                    ) { col -> pumpColTarget(rel, intTarget, boolTarget, col) }
                    when {
                        session.probeCancelled || session.fixpointCancelled || stepStop() -> PumpPinOutcome.Stop
                        leaf == null -> PumpPinOutcome.Continue
                        else -> completeLeaf(stepStop)?.let { PumpPinOutcome.Accepted(it) } ?: PumpPinOutcome.Continue
                    }
                }
            },
        )
    }

    private fun solvePumpDistanceLp(
        distance: LinearObjective,
        stop: ExecutionControl,
    ): Pair<LpRelaxation, DoubleArray>? {
        if (stop()) return null
        val rebound = try {
            baseRelaxation.modelUnder(distance)
        } catch (_: CheckedLongOverflowException) {
            return null
        }
        val simplex = newTableauCutSolver(
            rebound,
            stop,
            workLimit = probeSideWorkLimit,
            factory = solveContext.tunedEngineFactory,
            pricing = LpPricingOptions(),
            feasibilityTolerance = feasibilityTolerance,
        )
        return try {
            sink.lp.observeSolve()
            val res = simplex.solvePrimal(null)?.takeIf { it.optimal }
                ?: simplex.solve(null)?.takeIf { it.optimal }
            sink.lp.observeEngineCost(LpRoute.ROOT, simplex.lastMetrics)
            res?.let { baseRelaxation.withModel(rebound) to it.primal }
        } finally {
            simplex.close()
        }
    }

    private fun leafRealSolver(): LeafRealSolver? =
        createdLeafRealSolver ?: createLeafRealSolver?.invoke()?.also { createdLeafRealSolver = it }

    // Returns 1 when every discrete column matches `sample` exactly, 0 when all match within integrality
    // tolerance, or -1 when any discrete column disagrees or cannot be compared safely in binary64.
    private fun matchNodeLpDiscrete(primal: DoubleArray, sample: Sample): Int {
        if (primal.size < relaxation.colVarId.size) return -1
        var exact = true
        for (col in relaxation.colVarId.indices) {
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            val value = primal[col]
            if (!value.isFinite()) return -1
            val target = if (relaxation.colIsBool[col]) {
                if (sample.bools[v]) 1.0 else 0.0
            } else {
                val intVal = sample.ints[v]
                if (intVal !in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER) return -1
                intVal.toDouble()
            }
            val diff = abs(value - target)
            if (diff > integralityTolerance) return -1
            if (diff > 0.0) exact = false
        }
        return if (exact) 1 else 0
    }

    private fun hasViolatedUnboundConditionalRow(primal: DoubleArray): Boolean {
        for (index in conditionalRows.rows.indices) {
            if (isBinding[index]) continue
            val row = conditionalRows.rows[index]
            if (!row.statedByRelaxation && guardValue(row) == true && row.violatedAt(primal, rowTolerance)) {
                return true
            }
        }
        return false
    }

    // In numerical mode, a node LP optimum whose discrete coordinates agree with the fixed leaf and whose
    // extracted reals pass source tolerance already optimizes the leaf LP without a standalone re-solve.
    private fun tryReuseNodeLpReals(sample: Sample, nodeLp: BnbNodeLpResult.Optimal): LeafOutcome.Feasible? {
        if (!numericalMode || !params.toleranceCheck.permitsToleranceOptimum() ||
            nodeLp.isFallback || problem.hasEmptyRealDomain() || hasIncompleteRealProduct
        ) {
            return null
        }
        val primal = nodeLp.primal
        val discreteMatch = matchNodeLpDiscrete(primal, sample)
        if (discreteMatch < 0 || hasViolatedUnboundConditionalRow(primal)) return null
        val reals = relaxation.floatReals(primal, problem)
        if (!reals.all { it.isFinite() }) return null
        val candidate = sample.copy(reals = reals)
        val acceptance = params.toleranceCheck as? FiniteSourceAcceptance
        // Require unscaled source feasibility to shortcut via node-LP reals; scaled-row drift falls through to the
        // leaf LP so fixed discrete columns can be removed and the continuous solution polished inside source units.
        val reuseCheck = acceptance?.unscaledAccept ?: params.toleranceCheck
        if (reuseCheck?.invoke(candidate) != true) return null
        val obj = objective ?: return LeafOutcome.Feasible(
            BnbIncumbentCheck.Feasible(0.0, null, candidate),
            optimalCompletion = true,
        )
        val exactObj = (params.toleranceCheck as? FiniteSourceAcceptance)?.objective?.invoke(candidate)
        val objDouble = exactObj?.toDouble() ?: obj.evaluate(candidate)
        val objectiveOk = objDouble.isFinite() && (
            discreteMatch > 0 ||
                (nodeLp.objective.isFinite() && objDouble <= nodeLp.objective + objectiveClosureTolerance)
            )
        if (!objectiveOk) return null
        return LeafOutcome.Feasible(
            BnbIncumbentCheck.Feasible(objDouble, exactObj, candidate),
            optimalCompletion = true,
        )
    }

    private fun completeAndScoreSample(
        stop: ExecutionControl,
        nodeLp: BnbNodeLpResult.Optimal? = null,
    ): LeafOutcome {
        if (stop()) return LeafOutcome.Paused
        var sample = fixedSample() ?: return LeafOutcome.Infeasible
        var optimalCompletion = true
        if (hasReals) {
            nodeLp?.let { tryReuseNodeLpReals(sample, it) }?.let { return it }
            if (stop()) return LeafOutcome.Paused
            val leaf = leafRealSolver()?.solve(sample, stop, params.toleranceCheck)
                ?: return LeafOutcome.Indeterminate(TerminationReason.Unsupported)
            when (leaf.verdict) {
                LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM -> optimalCompletion = true
                LpVerdict.FEASIBLE -> optimalCompletion = false
                LpVerdict.INFEASIBLE -> return LeafOutcome.Infeasible
                LpVerdict.UNBOUNDED -> return LeafOutcome.Indeterminate(TerminationReason.Unsupported)
                else -> return if (stop()) {
                    LeafOutcome.Paused
                } else {
                    LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
                }
            }
            if (leaf.toleranceCompletion && params.toleranceCheck == null) {
                return LeafOutcome.Indeterminate(TerminationReason.Unsupported)
            }
            sample = sample.copy(reals = leaf.reals, exactReals = leaf.exactReals)
            val tolerated = leaf.toleranceCompletion && params.toleranceCheck?.invoke(sample) == true
            if (problem.factorProjections?.requiresRealSourceCheck == true && !tolerated) {
                when (verifyRealCoordinates(problem, sample, stop)) {
                    is Verification.Accepted -> Unit
                    is Verification.Rejected -> return LeafOutcome.Infeasible
                    is Verification.Indeterminate -> return if (stop()) {
                        LeafOutcome.Paused
                    } else {
                        LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
                    }
                }
            }
        }
        // Source acceptance reads every row under its own tolerance.
        val accepted = params.toleranceCheck?.invoke(sample) ?: discreteRows.hold(sample, numericalMode)
        if (!accepted) return LeafOutcome.Infeasible
        val obj = objective
        if (obj == null) {
            return LeafOutcome.Feasible(
                BnbIncumbentCheck.Feasible(0.0, if (numericalMode) null else BigFraction.ZERO, sample),
                optimalCompletion = true,
            )
        }
        val exactObj = exactObjective(obj, sample)
        val objDouble = exactObj?.toDouble() ?: obj.evaluate(sample)
        if (!objDouble.isFinite()) return LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
        return LeafOutcome.Feasible(BnbIncumbentCheck.Feasible(objDouble, exactObj, sample), optimalCompletion)
    }

    // The session's discrete values once every variable is fixed.
    private fun fixedSample(): Sample? {
        val bools = BooleanArray(problem.numBoolVars) { session.boolValue(it) ?: return null }
        val ints = LongArray(problem.numIntVars) {
            val d = session.intDomain(it)
            if (!d.isFixed) return null
            d.min
        }
        return Sample(bools, ints)
    }

    private fun exactObjective(obj: LinearObjective, sample: Sample): BigFraction? =
        (params.toleranceCheck as? FiniteSourceAcceptance)?.objective?.invoke(sample)
            ?: if (!numericalMode && integralObjective) obj.evaluateExact(sample) else null

    private fun boolBranch(id: Int, preferred: Boolean): BnbBranch {
        val col = relaxation.boolColOf[id]
        val children = listOf(false, true).map { value ->
            BnbBranchChild(
                boundChanges = if (col < 0) emptyList()
                else listOf(BnbBoundChange(col, upper = !value, ExactLpNumber.of(if (value) 1L else 0L))),
                decision = SearchDecision.Bool(Lit.make(id, value)),
                preferred = value == preferred,
            )
        }
        return BnbBranch(children, BnbBranchSource.ADAPTER, col)
    }

    private fun findUnfixedCpBranch(): BnbBranch? {
        for (b in 0 until problem.numBoolVars) {
            if (session.boolValue(b) == null) return boolBranch(b, preferred = false)
        }
        for (i in 0 until problem.numIntVars) {
            val dom = session.intDomain(i)
            if (!dom.isFixed) {
                val mid = boundsMidpoint(dom)
                val col = relaxation.intColOf[i]
                fun child(upper: Boolean): BnbBranchChild {
                    val bound = if (upper) mid else mid + 1L
                    return BnbBranchChild(
                        boundChanges = if (col < 0) emptyList()
                        else listOf(BnbBoundChange(col, upper, ExactLpNumber.of(bound))),
                        decision = if (upper) SearchDecision.IntAtMost(i, bound)
                        else SearchDecision.IntAtLeast(i, bound),
                        preferred = upper,
                    )
                }
                return BnbBranch(listOf(child(upper = true), child(upper = false)), BnbBranchSource.ADAPTER, col)
            }
        }
        return null
    }

    override fun externalIncumbentCutoff(): Double {
        if (objective == null) return Double.POSITIVE_INFINITY
        val ext = boundSupplier()
        return if (ext.isFinite()) ext else Double.POSITIVE_INFINITY
    }

    override fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {
        if (objective == null) return
        if (bound.isFinite()) {
            val published = if (importedPeerDeductions) {
                minOf(bound, externalIncumbentCutoff())
            } else {
                bound
            }
            if (!leftRoot) {
                sink.lp.observeRootBound(0, published)
                rootBoundObserved = true
            }
            onDualBound(published)
        }
    }

    override fun onIncumbentFound(objective: Double, exactObjective: BigFraction?, witness: Any) {
        val sample = witness as? Sample ?: return
        if (objective < guidedIncumbentObjective) {
            guidedIncumbent = sample
            guidedIncumbentObjective = objective
            inRootSignalSinceLastRestart = true
        }
        onLocalIncumbent(sample, objective)
    }

    override fun onNodeClosed(node: BnbNode, prunedByBound: Boolean, exactEvidence: Any?) {
        if (prunedByBound) {
            sink.lp.observePrune()
        }
    }

    override fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean {
        if (objective == null) return false
        val gap = params.optimalityGap ?: return false
        val inc = exactIncumbent ?: BigFraction.ofDouble(incumbent) ?: return false
        val bnd = exactBound ?: BigFraction.ofDouble(bound) ?: return false
        return gap.closes(inc, bnd)
    }

    private fun buildSeparators(): List<CutSeparator> = buildList {
        add(KnapsackCoverSeparator())
        add(AggregationMirSeparator())
        add(CliqueCutSeparator())
        add(BqpCutSeparator())
        add(RltCutSeparator())
        if (plan.flowCoverCuts || lpConfig.resolved(LpTechnique.CUTS)) add(FlowCoverSeparator())
        if (plan.impliedBoundCuts) {
            add(
                ImpliedBoundSeparator(
                    maxCandidates = lpTuning.cut.maxImpliedBoundCandidates,
                    buildGraph = Problem::propagatedImplicationGraph,
                ),
            )
        }
        if (plan.cuts) {
            add(AllDifferentSeparator())
            add(GccSeparator())
        }
        if (plan.schedulingCompletionCuts) {
            val resourceIds = (0 until problem.numFactors)
                .filter {
                    val f = problem.factors[it]
                    f is com.eignex.klause.factor.scheduling.Cumulative && f.starts.size >= 2
                }
                .toIntArray()
            if (resourceIds.isNotEmpty()) add(SchedulingCompletionSeparator(resourceIds))
        }
    }

    override fun close() {
        driver.onCompacted = null
        lastNodeCertModel = null
        lastNodeCertDuals = null
        lastNodeCert = null
        cachedIntegralBaseModel = null
        cachedIntegralObjectiveRef = null
        cachedIntegralObjectiveValue = null
        if (clauseExchangeStarted) {
            params.clauseExchange?.onSearchClose(session)
        }
        createdLeafRealSolver?.close()
        driver.close()
        session.releaseRetainedState()
    }

    private class PendingLearnedClause(val literals: IntArray, val lbd: Int, val permanent: Boolean)

    // Marks a chosen side by index into `conditionalRows.rows` so stolen nodes remain portable across workers.
    private data class SideSplit(val rowIndex: Int)

    internal sealed interface OpenOutcome {
        data class Ready(val adapter: FiniteBnbAdapter) : OpenOutcome
        data object Infeasible : OpenOutcome
        data class ExhaustedByExternalCutoff(val cutoff: Double) : OpenOutcome
        data object Unsupported : OpenOutcome
    }

    companion object {
        // Attempt to open a `FiniteBnbAdapter` for `problem` + `objective`. Distinguishes proven root
        // infeasibility from models whose LP relaxation cannot be emitted.
        @Suppress("LongParameterList", "LongMethod", "CyclomaticComplexMethod")
        fun opening(
            problem: BakedProblem,
            objective: LinearObjective?,
            params: BacktrackParams,
            lpConfig: LpConfig,
            solveContext: LpSolveContext,
            sink: SolveStatsSink,
            boundSupplier: () -> Double,
            onLocalIncumbent: (Sample, Double) -> Unit,
            onDualBound: (Double) -> Unit,
            stop: ExecutionControl,
            tuning: BnbTuning = BnbTuning.DEFAULT,
            lpTuning: LpTuning = LpTuning.DEFAULT,
            primalTuning: LpPrimalTuning = LpPrimalTuning.DEFAULT,
        ): WorkCursor<OpenOutcome> = WorkCursor {
            if (params.componentFactory != null ||
                problem.requiresRealCompletionSearch() ||
                problem.statesRealChoices()
            ) {
                return@WorkCursor OpenOutcome.Unsupported
            }
            var resolved: LpPlan? = null
            val planning = sequence<Unit> {
                resolved = with(LpAutoConfig) {
                    prepare(problem, lpConfig, params.lpPlan, objective, tuning = lpTuning)
                }
            }
            planning.forEach {
                if (stop()) return@WorkCursor OpenOutcome.Unsupported
                checkpoint(work)
            }
            val plan = checkNotNull(resolved)
            if (!plan.bounding) return@WorkCursor OpenOutcome.Unsupported
            val session = PropagationSession(problem, stop)
            var transferred = false
            try {
                fun decline(outcome: OpenOutcome): OpenOutcome {
                    params.variableSelector.onSessionCreated(session)
                    return outcome
                }
                if (session.isUnsatAtRoot || session.seed(params.assumptions) is PropagationResult.Unsat) {
                    return@WorkCursor decline(OpenOutcome.Infeasible)
                }
                checkpoint(work)
                val rootCpLevel = session.decisionLevel
                val hasAssumptions = !params.assumptions.isEmpty || !params.assumptions.deductions.isEmpty
                val lastPublishedLo = LongArray(problem.numIntVars) { problem.rootIntDomain(it).min }
                val lastPublishedHi = LongArray(problem.numIntVars) { problem.rootIntDomain(it).max }
                var rootUnsat = false
                val peerDeductions = importGlobalVarBounds(
                    problem, session, params, lastPublishedLo, lastPublishedHi,
                ) {
                    rootUnsat = true
                }
                if (rootUnsat || session.fixpointCancelled || stop()) {
                    val ext = if (!stop()) boundSupplier() else Double.POSITIVE_INFINITY
                    return@WorkCursor decline(
                        if (rootUnsat && ext.isFinite()) OpenOutcome.ExhaustedByExternalCutoff(ext)
                        else OpenOutcome.Infeasible,
                    )
                }
                if (!hasAssumptions && session.decisionLevel == 0) {
                    publishGlobalVarBounds(problem, session, params, lastPublishedLo, lastPublishedHi)
                }
                checkpoint(work)
                val relaxer = CpToLpRelaxation(
                    problem = problem,
                    objective = objective,
                    elementHull = plan.element,
                    tableHull = plan.table,
                    cumulative = plan.cumulative,
                    diffn = plan.diffn,
                    cumulativeTimeIndexed = plan.cumulativeTimeIndexed,
                    nValueHull = plan.nValue,
                    mddHull = plan.mdd,
                    gccCountHull = plan.gccCount,
                    circuitArcs = plan.circuit,
                    realResidual = plan.realResidual,
                    linMaxTightFace = plan.linMaxTightFace,
                    productMcCormick = plan.productMcCormick,
                    booleanRlt = plan.booleanRlt,
                    coveredFactors = problem.factors.indices.filter { id ->
                        (problem.factors[id] as? Linear)?.let(BnbConditionalRows::isConditional) == true
                    }.toIntArray(),
                    lpTuning = lpTuning,
                )
                checkpoint(work)
                var built: LpRelaxation? = null
                var charged = 0L
                val assembly = relaxer.prepareBuild(SessionDomains(session), stop, onWork = { units ->
                    charged = saturatedAdd(charged, saturatedMul(units, LpNodeOverhead.BUILD))
                }) { built = it }
                while (true) {
                    val more = try {
                        assembly.hasNext()
                    } catch (_: Throwable) {
                        return@WorkCursor OpenOutcome.Unsupported
                    }
                    checkpoint(charged)
                    if (!more) break
                    assembly.next()
                }
                val relaxation = checkNotNull(built)
                if (relaxation.model.n == 0 || relaxation.model.m == 0) {
                    return@WorkCursor OpenOutcome.Unsupported
                }
                val exactModel = relaxation.model.authoritativeModel()
                    ?: return@WorkCursor OpenOutcome.Unsupported
                checkpoint(work)
                val conditionalRows = BnbConditionalRows.of(problem, relaxation, stop)
                    ?: return@WorkCursor OpenOutcome.Unsupported
                checkpoint(work)
                val pricing = LpPricingOptions()
                val scopedSolver = LpScopedSolver(
                    initial = LpExactState(exactModel),
                    cancellation = stop,
                    context = solveContext,
                    pricing = pricing,
                )
                val driver = BnbNodeLpDriver(scopedSolver, tuning)
                val createLeafSolver: (() -> LeafRealSolver)? = if (problem.numRealVars > 0) {
                    {
                        LeafRealSolver(
                            problem,
                            objective,
                            sink.lp,
                            solveContext,
                            pricing,
                            encodingProvider = problem.selectedFactorProjections().leafLinearEncodingProvider(),
                        )
                    }
                } else null
                val adapter = FiniteBnbAdapter(
                    problem = problem,
                    objective = objective,
                    params = params,
                    plan = plan,
                    lpConfig = lpConfig,
                    solveContext = solveContext,
                    sink = sink,
                    session = session,
                    rootCpLevel = rootCpLevel,
                    relaxation = relaxation,
                    driver = driver,
                    createLeafRealSolver = createLeafSolver,
                    conditionalRows = conditionalRows,
                    boundSupplier = boundSupplier,
                    onLocalIncumbent = onLocalIncumbent,
                    onDualBound = onDualBound,
                    tuning = tuning,
                    lpTuning = lpTuning,
                    primalTuning = primalTuning,
                    lastPublishedLo = lastPublishedLo,
                    lastPublishedHi = lastPublishedHi,
                    initialPeerDeductions = peerDeductions,
                )
                params.variableSelector.onSessionCreated(session)
                adapter.exchangeCuts(stop)
                adapter.pollPooledIncumbent()
                transferred = true
                return@WorkCursor OpenOutcome.Ready(adapter)
            } finally {
                if (!transferred) session.releaseRetainedState()
            }
        }

        private fun importGlobalVarBounds(
            problem: BakedProblem,
            session: PropagationSession,
            params: BacktrackParams,
            lastPublishedLo: LongArray,
            lastPublishedHi: LongArray,
            onUnsat: () -> Unit,
        ): Boolean {
            if (session.fixpointCancelled) return false
            var tightened = false
            params.timed(SharingChannel.Bounds) {
                params.importVarBounds(session, problem.numIntVars) { v, lower, bound, result ->
                    if (lower) lastPublishedLo[v] = maxOf(lastPublishedLo[v], bound)
                    else lastPublishedHi[v] = minOf(lastPublishedHi[v], bound)
                    tightened = true
                    if (result is PropagationResult.Unsat) onUnsat()
                    result !is PropagationResult.Unsat && !session.fixpointCancelled
                }
            }
            return tightened
        }

        private fun publishGlobalVarBounds(
            problem: BakedProblem,
            session: PropagationSession,
            params: BacktrackParams,
            lastPublishedLo: LongArray,
            lastPublishedHi: LongArray,
        ) {
            val sink = params.globalVarBoundSink ?: return
            if (session.decisionLevel != 0) return
            params.timed(SharingChannel.Bounds) {
                for (v in 0 until problem.numIntVars) {
                    val d = session.intDomain(v)
                    if (d.min > lastPublishedLo[v] || d.max < lastPublishedHi[v]) {
                        lastPublishedLo[v] = maxOf(lastPublishedLo[v], d.min)
                        lastPublishedHi[v] = minOf(lastPublishedHi[v], d.max)
                        sink(v, d.min, d.max)
                    }
                }
            }
        }

        private fun settleImportedClauses(session: PropagationSession, stop: ExecutionControl): Boolean? {
            val iter = session.prepareRestartClauseFixpoint()
            while (iter.hasNext()) {
                if (stop()) {
                    session.abandonRestartClauseFixpoint()
                    return null
                }
                val res = iter.next() ?: continue
                return res !is PropagationResult.Unsat
            }
            return true
        }
    }
}

internal data class FiniteBnbUnboundedWitness(
    val sample: Sample,
    val objective: Double,
    val direction: List<BigFraction>,
)
