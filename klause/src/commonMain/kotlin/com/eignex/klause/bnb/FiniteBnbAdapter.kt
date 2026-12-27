package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.boundsMidpoint
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpTechnique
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
import com.eignex.klause.lp.cut.RootCutInfeasible
import com.eignex.klause.lp.cut.RootCutPoint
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
import com.eignex.klause.lp.engine.ExactLpNumber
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
import com.eignex.klause.lp.engine.exactBounds
import com.eignex.klause.lp.engine.exactShift
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.engine.lowerBoundDouble
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.newTableauCutSolver
import com.eignex.klause.lp.engine.solveCertificationWork
import com.eignex.klause.lp.hasCompleteLpCompletion
import com.eignex.klause.lp.primal.LpPrimalTuning
import com.eignex.klause.lp.primal.LpRoundingMode
import com.eignex.klause.lp.primal.PumpPinOutcome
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
import com.eignex.klause.lp.relaxation.floatReals
import com.eignex.klause.lp.relaxation.withCompactedModel
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.ConflictAnalyzer
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.SharedClause
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.IncumbentSubscription
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.permitsToleranceOptimum
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SharingChannel
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.OriginCounts
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round
import kotlin.time.TimeSource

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
) : BnbNodeAdapter, CutSharing, AutoCloseable {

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
    private val rcFixingTolerance = reducedCostFixingTolerance(feasibilityTolerance)
    private val rcFixingSafety = reducedCostFixingSafety(feasibilityTolerance)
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
    private var divingAttempts = 0L
    private var rensAttempts = 0L
    private var rinsAttempts = 0L
    private var localBranchingAttempts = 0L
    private var pumpAttempts = 0L
    private var rootPumpAttempted = false
    private var rootCutsApplied = false
    private var rootCutDeferredOnce = false
    private var rootLpSolved = false
    private var leftRoot = false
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

    override fun columnLower(column: Int): Double {
        if (column in relaxation.colVarId.indices) {
            val v = relaxation.colVarId[column]
            if (v >= 0 && relaxation.colRealId[column] < 0) {
                return if (relaxation.colIsBool[column]) {
                    when (session.boolValue(v)) {
                        true -> 1.0
                        false, null -> 0.0
                    }
                } else {
                    session.intDomain(v).min.toDouble()
                }
            }
        }
        return driver.solver.state.model.column(column).bounds.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY
    }

    override fun columnUpper(column: Int): Double {
        if (column in relaxation.colVarId.indices) {
            val v = relaxation.colVarId[column]
            if (v >= 0 && relaxation.colRealId[column] < 0) {
                return if (relaxation.colIsBool[column]) {
                    when (session.boolValue(v)) {
                        false -> 0.0
                        true, null -> 1.0
                    }
                } else {
                    session.intDomain(v).max.toDouble()
                }
            }
        }
        return driver.solver.state.model.column(column).bounds.upper?.number?.approximation ?: Double.POSITIVE_INFINITY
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
            if (!driver.popToRoot(stop)) {
                return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
            }
            pendingDriverRootPop = false
            driverCutoffDepth = Int.MAX_VALUE
            syncBindingRows(driver.lastSharedNodes, driver.syncedPathSize)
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
            if (newRows.isNotEmpty()) {
                for (index in newRows) {
                    isBinding[index] = true
                    bindingRows.add(index)
                }
                cpNodeBindingRows[cpNodeBindingRows.size - 1] = bindingRows.size
                if (node.depth == 0) rootBindingRowCount = bindingRows.size
            }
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
        // Also handle adapter-specific CP decisions for variables outside the LP (e.g., domain holes).
        val extra = step.adapterState as? CpBranchAction ?: return true
        val res = when (extra) {
            is CpBranchAction.BoolPin -> assumeBool(extra.varId, extra.value)
            is CpBranchAction.IntAtMost -> session.pinIntAtMost(extra.varId, extra.bound)
            is CpBranchAction.IntAtLeast -> session.pinIntAtLeast(extra.varId, extra.bound)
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
        val stands = if (relaxation.colIsBool[col]) {
            session.pinBoolBound(v, change, onUnsat) ?: return true
        } else {
            session.pinIntBound(v, change, onUnsat)
        }
        if (!stands) return false
        return if (session.fixpointCancelled) null else true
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
                shifted.ceilLongOrNull() ?: if (shifted.signum() > 0) Long.MAX_VALUE else Long.MIN_VALUE
            } ?: Long.MIN_VALUE
            val curHi = lpBounds.upper?.let { side ->
                val shifted = if (origin.isZero) side.number.value else origin + side.number.value
                shifted.floorLongOrNull() ?: if (shifted.signum() < 0) Long.MIN_VALUE else Long.MAX_VALUE
            } ?: Long.MAX_VALUE
            if (relaxation.colIsBool[col]) {
                when (session.boolValue(v)) {
                    true -> if (curLo < 1L) changes.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(1L)))
                    false -> if (curHi > 0L) changes.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(0L)))
                    null -> Unit
                }
            } else {
                val dom = session.intDomain(v)
                if (dom.min > curLo) {
                    changes.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(dom.min)))
                }
                if (dom.max < curHi) {
                    changes.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(dom.max)))
                }
            }
        }
        return changes
    }

    override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult =
        solveNodeLp(node, warm, stop) { false }

    override fun solveNodeLp(
        node: BnbNode,
        warm: Basis?,
        stop: ExecutionControl,
        shouldPause: () -> Boolean,
    ): BnbNodeLpResult {
        if (!driver.hasPendingFloat(node)) sink.lp.observeNodePass()
        val outcome = driver.solveNodeFloat(node, warm, stop, sink.lp, shouldPause)
        if (outcome.paused) return cancelledNodeLp(outcome.pivots, paused = true)
        return interpretLpResult(node, outcome.termination, outcome.result, outcome.pivots, stop)
    }

    private fun interpretLpResult(
        node: BnbNode,
        term: LpFloatTermination?,
        floatRes: FloatLpResult?,
        iters: Int,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        val workingModel = driver.solver.state.ownerWorkingModel()
        if (node.depth == 0 && (term == LpFloatTermination.OPTIMAL_CANDIDATE ||
                term == LpFloatTermination.INFEASIBLE_CANDIDATE ||
                term == LpFloatTermination.UNBOUNDED_CANDIDATE)
        ) {
            rootLpSolved = true
        }
        return when (term) {
            LpFloatTermination.INFEASIBLE_CANDIDATE -> {
                if (numericalMode) {
                    if (workingModel != null && canLearnFromNode(node) && !stop()) {
                        driver.solver.floatFarkasCertificate(stop)?.let { cert ->
                            val curRel = rebindRelaxation(workingModel)
                            LpExplanation.infeasibilityClause(curRel, cert, session)?.let { raw ->
                                recordLpConflictClause(raw, node)
                            }
                        }
                    }
                    sink.lp.observeInfeasiblePrune()
                    BnbNodeLpResult.Infeasible(exactCertified = false, iterations = iters)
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
                        fallbackNodeResult(node, floatRes, iters)
                    }
                }
            }

            LpFloatTermination.OPTIMAL_CANDIDATE -> {
                val res = floatRes ?: return fallbackNodeResult(node, null, iters)
                val (certBound, exactBound) = computeDualBound(workingModel, res, stop)
                val fullObj = res.objective + objectiveConstant
                BnbNodeLpResult.Optimal(
                    objective = fullObj,
                    certifiedBound = certBound,
                    exactBound = exactBound,
                    primal = res.primal,
                    duals = res.duals,
                    basis = res.basis,
                    iterations = iters,
                )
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
                fallbackNodeResult(node, floatRes, iters)
            }
        }
    }

    private fun fallbackNodeResult(
        node: BnbNode,
        floatRes: FloatLpResult?,
        iters: Int,
    ): BnbNodeLpResult.Optimal = BnbNodeLpResult.Optimal(
        objective = node.dualBound,
        certifiedBound = node.dualBound,
        exactBound = node.exactDualBound,
        primal = floatRes?.primal ?: DoubleArray(0),
        duals = DoubleArray(0),
        basis = null,
        iterations = iters,
        isFallback = true,
    )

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
            val cert = FloatDeductionCertificate.of(
                workingModel, res.duals, observer, feasibilityTolerance = feasibilityTolerance,
            )
            if (cert != null) {
                val full = addObjectiveConstantDownward(cert.roundedLowerBound, relaxation.objectiveConstant)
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
                return (exact.lowerBoundDouble() ?: Double.NEGATIVE_INFINITY) to exact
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
            return (rounded.lowerBoundDouble() ?: Double.NEGATIVE_INFINITY) to rounded
        }
        return Double.NEGATIVE_INFINITY to null
    }

    // Downward-rounded sum `base + constant` in binary64 so a large objective constant never rounds a dual bound up.
    private fun addObjectiveConstantDownward(base: Double, constant: Long): Double {
        if (constant == 0L || !base.isFinite()) return base
        val cLo = if (constant in -MAX_EXACT_INTEGER..MAX_EXACT_INTEGER) {
            constant.toDouble()
        } else {
            constant.toDouble().nextDown()
        }
        val sum = base + cLo
        if (!sum.isFinite()) return Double.NEGATIVE_INFINITY
        val v = sum - base
        val err = (base - (sum - v)) + (cLo - v)
        return if (err < 0.0) sum.nextDown() else sum
    }

    override fun deferRootCutsForNextSlice(): Boolean {
        if (rootCutsApplied || !lpConfig.resolved(LpTechnique.CUTS) || rootCutDeferredOnce) return false
        rootCutDeferredOnce = true
        return true
    }

    // Bounded root cut rounds through unified `lp/cut` (structural separators + `ModelCutSeparator`
    // Gomory/MIR/c-MIR/`{0, 1/2}`), appending global cuts permanently to `driver.solver` and
    // re-solving warm-started.
    override fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (rootCutsApplied || !lpConfig.resolved(LpTechnique.CUTS)) return initial
        if (allDiscreteFixed()) {
            rootCutsApplied = true
            return initial
        }
        if (stop()) {
            return if (deferRootCutsForNextSlice()) cancelledNodeLp(0, paused = true) else initial
        }
        val maxRounds = if (lpConfig.emphasis.ordinal >= com.eignex.klause.lp.bounding.LpEmphasis.AGGRESSIVE.ordinal) {
            tuning.aggressiveRootCutRounds
        } else {
            lpTuning.cut.defaultRootCutRounds
        }
        val remainingRounds = maxRounds - rootCutRoundsRun
        if (remainingRounds <= 0) {
            rootCutsApplied = true
            return initial
        }
        // Cap root cut separation to 40% of remaining slice time so rounding heuristics and branching
        // still get budget inside portfolio slices.
        val cutStop = stop.shorten(tuning.rootCutSliceFraction)
        val result = driver.solver.separateRootCuts(
            initial = rootCutPoint(initial),
            maxRounds = remainingRounds,
            numericalMode = numericalMode,
            feasibilityTolerance = feasibilityTolerance,
            stop = cutStop,
            nextRowId = ::takeCutRowId,
            separateStructure = { round, point -> separateStructuralCuts(round, point.primal, cutStop) },
            admit = { cut ->
                val intCut = cut.integerCut
                intCut == null || addToCutPool(intCut, relaxation, allowGlobalExport = cut.global)
            },
            tuning = lpTuning.cut,
            checkTailingOff = objective != null,
            resolve = { round, point -> resolveRootCuts(node, round, point.basis, cutStop) },
        )
        if (result !is BnbNodeLpResult.Infeasible && cutStop() && rootCutRoundsRun < maxRounds &&
            !rootCutDeferredOnce
        ) {
            // Slice budget ended before root cuts could finish; defer remaining rounds once to the next slice.
            rootCutDeferredOnce = true
            return cancelledNodeLp(0, paused = true)
        }
        rootCutsApplied = true
        if (!stop()) {
            exchangeCuts(stop, flushToLp = result !is BnbNodeLpResult.Infeasible)
        }
        return result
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
        sink.lp.observeSolve()
        val (term, floatRes) = driver.solveCurrentFloat(node, initial.basis, stop)
        val metrics = driver.solver.lastMetrics
        sink.lp.observeEngineCost(LpRoute.NODE, metrics)
        return when (val next = interpretLpResult(node, term, floatRes, metrics.pivots, stop)) {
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
        inRootSignalSinceLastRestart && !rootHasCutoffBounds && !globalUnsat && !driver.solver.floatPaused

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
                val ok = implyRootBoundInSession(col, v, change)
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

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun implyRootBoundInSession(col: Int, v: Int, change: BnbBoundChange): Boolean {
        val bound = change.bound.value
        if (relaxation.colIsBool[col]) {
            val desired = if (change.upper) {
                when {
                    bound < BigFraction.ZERO || (change.strict && bound == BigFraction.ZERO) -> return false
                    bound < BigFraction.ONE || (change.strict && bound == BigFraction.ONE) -> false
                    else -> return true
                }
            } else {
                when {
                    bound > BigFraction.ONE || (change.strict && bound == BigFraction.ONE) -> return false
                    bound > BigFraction.ZERO || (change.strict && bound == BigFraction.ZERO) -> true
                    else -> return true
                }
            }
            val current = session.boolValue(v)
            if (current != null) return current == desired
            return session.implyBool(v, desired) !is PropagationResult.Unsat
        }
        val dom = session.intDomain(v)
        if (change.upper) {
            val fl = bound.floorLongOrNull() ?: return bound.signum() >= 0
            val hi = if (change.strict && bound.isInteger) {
                if (fl == Long.MIN_VALUE) return false else fl - 1L
            } else fl
            if (hi < dom.min) return false
            if (hi >= dom.max) return true
            return session.implyIntAtMost(v, hi) !is PropagationResult.Unsat
        }
        val cl = bound.ceilLongOrNull() ?: return bound.signum() <= 0
        val lo = if (change.strict && bound.isInteger) {
            if (cl == Long.MAX_VALUE) return false else cl + 1L
        } else cl
        if (lo > dom.max) return false
        if (lo <= dom.min) return true
        return session.implyIntAtLeast(v, lo) !is PropagationResult.Unsat
    }

    override fun exportGlobalCuts(): List<SharedCut> =
        if (hasAssumptions) emptyList() else cutPool.exportGlobalCuts()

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
                val refuted = if (relaxation.colIsBool[col]) {
                    session.contradictsBoolBound(v, change)
                } else {
                    session.contradictsIntBound(v, change)
                }
                if (refuted) return true
            }
            when (val extra = cursor.adapterState as? CpBranchAction) {
                is CpBranchAction.BoolPin -> if (session.boolValue(extra.varId) == !extra.value) return true
                is CpBranchAction.IntAtMost -> if (extra.bound < session.intDomain(extra.varId).min) return true
                is CpBranchAction.IntAtLeast -> if (extra.bound > session.intDomain(extra.varId).max) return true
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
        val learned = extractClauseFromAnalysis(unsat.learnedClause ?: return) ?: return
        enqueueLearnedClause(learned.first, learned.second, step)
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
        val learned = extractClauseFromAnalysis(analyzed)
        if (learned != null) {
            enqueueLearnedClause(learned.first, learned.second, node)
            return
        }
        if (session.refutesRoot(rawClause)) {
            globalUnsat = true
            return
        }
        enqueueLearnedClause(rawClause, rawClause.size, node)
    }

    private fun extractClauseFromAnalysis(result: ConflictAnalyzer.AnalysisResult): Pair<IntArray, Int>? =
        when (result) {
            is ConflictAnalyzer.AnalysisResult.Learned -> result.literals to result.lbd
            is ConflictAnalyzer.AnalysisResult.LearnedPb -> result.fallbackClause?.let { it.literals to it.lbd }
            is ConflictAnalyzer.AnalysisResult.LearnedIntegerRow ->
                result.fallbackClause.literals to result.fallbackClause.lbd
            ConflictAnalyzer.AnalysisResult.NotApplicable -> null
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
        if (driverHadCutoff) {
            if (!driver.popToRoot(stop)) {
                pendingDriverRootPop = true
            } else {
                pendingDriverRootPop = false
                driverCutoffDepth = Int.MAX_VALUE
                syncBindingRows(driver.lastSharedNodes, driver.syncedPathSize)
            }
        }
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
        if (!hasAssumptions && !importedPeerClauses && session.decisionLevel == 0) {
            publishGlobalVarBounds(problem, session, params, lastPublishedLo, lastPublishedHi)
        }
        val lpTightened = applyNewRootBoundsToLp(stop)
        if (lpTightened) rootLpDirty = true
        if (lpTightened || cpTightened) pendingRootReprocess = true
        return lpTightened || cpTightened
    }

    private fun reprocessRootLp(stop: ExecutionControl) {
        if (!rootLpDirty || rootHasCutoffBounds || globalUnsat || stop() || driver.solver.floatPaused) return
        if (!driver.popToRoot(stop)) return
        pendingDriverRootPop = false
        driverCutoffDepth = Int.MAX_VALUE
        syncBindingRows(driver.lastSharedNodes, driver.syncedPathSize)
        val outcome = driver.solveRootFloat(stop, sink.lp)
        if (stop()) return
        rootLpDirty = false
        val workingModel = driver.solver.state.ownerWorkingModel()
        when (outcome.termination) {
            LpFloatTermination.INFEASIBLE_CANDIDATE -> {
                if (numericalMode) {
                    sink.lp.observeInfeasiblePrune()
                    globalUnsat = true
                } else if (certifyInfeasibleExact(workingModel, stop) != null) {
                    sink.lp.observeInfeasiblePrune()
                    globalUnsat = true
                }
            }
            LpFloatTermination.OPTIMAL_CANDIDATE -> {
                val res = outcome.result ?: return
                val (rawBound, rawExact) = computeDualBound(workingModel, res, stop)
                if (importedPeerDeductions) {
                    val capped = minOf(rawBound, externalIncumbentCutoff())
                    if (capped.isFinite()) pendingRestartDualBound = capped to null
                } else if (rawBound.isFinite() || rawExact != null) {
                    pendingRestartDualBound = rawBound to rawExact
                }
            }
            else -> Unit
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
        if (session.pendingClauseAttachments > before || session.explanationState.learned.unitsPending) {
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
            if (applyNewRootBoundsToLp(stop)) rootLpDirty = true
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
        if (!driver.popToRoot(stop)) return BnbInRootRestartOutcome()
        pendingDriverRootPop = false
        driverCutoffDepth = Int.MAX_VALUE
        syncBindingRows(driver.lastSharedNodes, driver.syncedPathSize)

        var rootLp = solveInRootLp(stop) ?: return BnbInRootRestartOutcome()
        val probeFixings = probeAtRoot(rootLp, stop)
        if (globalUnsat || stop()) return BnbInRootRestartOutcome(probeFixings = probeFixings)
        if (probeFixings > 0) {
            if (!hasAssumptions && !importedPeerClauses && session.decisionLevel == 0) {
                publishGlobalVarBounds(problem, session, params, lastPublishedLo, lastPublishedHi)
            }
            if (applyNewRootBoundsToLp(stop)) {
                rootLpDirty = true
            }
            if (globalUnsat || stop()) return BnbInRootRestartOutcome(probeFixings = probeFixings)
            rootLp = solveInRootLp(stop) ?: return BnbInRootRestartOutcome(probeFixings = probeFixings)
        }

        var cutsAdded = 0
        val maxExtraRounds = minOf(
            tuning.inRootCutRoundsPerRestart,
            (tuning.inRootMaxCutRounds - inRootCutRoundsUsed).coerceAtLeast(0),
        )
        if (maxExtraRounds > 0 && lpConfig.resolved(LpTechnique.CUTS) && !rootLp.isFallback && !stop()) {
            val roundsBefore = rootCutRoundsRun
            val cutsBefore = rootCutsAddedCount
            val allowExport = !hasAssumptions && !importedPeerDeductions
            val cutStop = stop.shorten(tuning.rootCutSliceFraction)
            val syntheticRoot = BnbNode(
                id = 0L,
                parent = null,
                depth = 0,
                boundChanges = emptyList(),
                localRows = emptyList(),
                dualBound = rootLp.certifiedBound,
                exactDualBound = rootLp.exactBound,
                warmBasis = rootLp.basis,
                branchColumn = -1,
                branchUpper = false,
                branchFraction = Double.NaN,
                parentLpObjective = rootLp.objective,
                estimate = rootLp.certifiedBound,
            )
            val cutResult = driver.solver.separateRootCuts(
                initial = rootCutPoint(rootLp),
                maxRounds = maxExtraRounds,
                numericalMode = numericalMode,
                feasibilityTolerance = feasibilityTolerance,
                stop = cutStop,
                nextRowId = ::takeCutRowId,
                separateStructure = { round, point ->
                    separateStructuralCuts(round, point.primal, cutStop, allowGlobalExport = allowExport)
                },
                admit = { cut ->
                    val intCut = cut.integerCut
                    intCut == null || addToCutPool(intCut, relaxation, allowGlobalExport = cut.global && allowExport)
                },
                tuning = lpTuning.cut,
                checkTailingOff = objective != null,
                resolve = { round, point ->
                    resolveRootCuts(syntheticRoot, round, point.basis, cutStop, allowSharedPublish = allowExport)
                },
            )
            inRootCutRoundsUsed += (rootCutRoundsRun - roundsBefore)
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
            recordRestartDualBound(rootLp.certifiedBound, rootLp.exactBound)
        }
        rootLpDirty = false
        return BnbInRootRestartOutcome(probeFixings = probeFixings, cutsAdded = cutsAdded)
    }

    private fun solveInRootLp(stop: ExecutionControl): BnbNodeLpResult.Optimal? {
        val outcome = driver.solveRootFloat(stop, sink.lp)
        if (stop()) return null
        val workingModel = driver.solver.state.ownerWorkingModel()
        return when (outcome.termination) {
            LpFloatTermination.INFEASIBLE_CANDIDATE -> {
                if (numericalMode) {
                    sink.lp.observeInfeasiblePrune()
                    globalUnsat = true
                } else if (certifyInfeasibleExact(workingModel, stop) != null) {
                    sink.lp.observeInfeasiblePrune()
                    globalUnsat = true
                }
                null
            }
            LpFloatTermination.OPTIMAL_CANDIDATE -> {
                val res = outcome.result ?: return null
                val (rawBound, rawExact) = computeDualBound(workingModel, res, stop)
                recordRestartDualBound(rawBound, rawExact)
                BnbNodeLpResult.Optimal(
                    objective = res.objective + objectiveConstant,
                    certifiedBound = rawBound,
                    exactBound = rawExact,
                    primal = res.primal,
                    duals = res.duals,
                    basis = res.basis,
                    iterations = outcome.pivots,
                )
            }
            else -> null
        }
    }

    private fun recordRestartDualBound(rawBound: Double, rawExact: BigFraction?) {
        if (importedPeerDeductions) {
            val capped = minOf(rawBound, externalIncumbentCutoff())
            if (capped.isFinite()) pendingRestartDualBound = capped to null
        } else if (rawBound.isFinite() || rawExact != null) {
            pendingRestartDualBound = rawBound to rawExact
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
            if (downInf) {
                val res = if (isBool) session.implyBool(v, true) else session.implyIntAtLeast(v, fl + 1L)
                if (res is PropagationResult.Unsat) {
                    globalUnsat = true
                    return fixings
                }
                if (session.fixpointCancelled) break
                fixings++
            } else if (upInf) {
                val res = if (isBool) session.implyBool(v, false) else session.implyIntAtMost(v, fl)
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
            if (!hasAssumptions && !importedPeerClauses && session.decisionLevel == 0) {
                publishGlobalVarBounds(problem, session, params, lastPublishedLo, lastPublishedHi)
            }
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
        if (session.pendingClauseAttachments <= before && !session.explanationState.learned.unitsPending) {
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
            if (relaxation.colIsBool[col]) {
                when (session.boolValue(v)) {
                    true -> if (rootLpLo[col] < 1L) {
                        tightened.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(1L)))
                    }
                    false -> if (rootLpHi[col] > 0L) {
                        tightened.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(0L)))
                    }
                    null -> Unit
                }
            } else {
                val dom = session.intDomain(v)
                if (dom.min > rootLpLo[col]) {
                    tightened.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(dom.min)))
                }
                if (dom.max < rootLpHi[col]) {
                    tightened.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(dom.max)))
                }
            }
        }
        if (tightened.isEmpty()) return false
        if (!driver.popToRoot(stop)) return false
        pendingDriverRootPop = false
        driverCutoffDepth = Int.MAX_VALUE
        syncBindingRows(driver.lastSharedNodes, driver.syncedPathSize)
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
        allowGlobalExport: Boolean = !hasAssumptions,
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
        val structural = ArrayList<Cut>(structuralCap)
        for (sep in structuralSeparators) {
            if (stop() || round.workSpent || structural.size >= structuralCap) break
            val produced = sep.separate(ctx)
            round.candidates += produced.size
            for (cut in produced) {
                if (structural.size >= structuralCap) break
                if (cut.global && addToCutPool(cut, curRel, allowGlobalExport = allowGlobalExport)) {
                    structural.add(cut)
                }
            }
        }
        for (cut in structural) {
            cutToScopedRow(cut, takeCutRowId())?.let(round.rows::add)
        }
    }

    // Re-solve warm-started from the previous optimal basis (extended with new cut slacks).
    private fun resolveRootCuts(
        node: BnbNode,
        round: RootCutRound,
        warm: Basis?,
        stop: ExecutionControl,
        allowSharedPublish: Boolean = !hasAssumptions && !importedPeerDeductions,
    ): RootCutStep<BnbNodeLpResult>? {
        val appended = driver.solver.append(emptyList(), round.rows, scoped = false, token = stop)
        if (!appended || stop()) return null
        if (allowSharedPublish) {
            val globalRows = round.rows.filter { it.metadata.global }
            if (globalRows.isNotEmpty()) attachedSharedTree?.publishGlobalCuts(attachedSlotId, globalRows)
        }
        rootCutsAddedCount += round.rows.size
        rootCutRoundsRun++
        sink.lp.observeCuts(round.rows.size)
        sink.lp.observeCutAccounting(round.candidates, round.rows.size, round.totalCuts)

        sink.lp.observeSolve()
        val (term, floatRes) = driver.solveCurrentFloat(node, warm, stop)
        val metrics = driver.solver.lastMetrics
        sink.lp.observeEngineCost(LpRoute.ROOT, metrics)
        return when (val next = interpretLpResult(node, term, floatRes, metrics.pivots, stop)) {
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
        val cert = FloatDeductionCertificate.of(
            workingModel, result.duals, feasibilityTolerance = feasibilityTolerance,
        ) ?: return BnbPropagationOutcome.Consistent()
        val roundingMargin = reducedCostGapRoundingMargin(cutoff, objectiveConstant, cert.lowerBound)
        val gap = cutoff - objectiveConstant - cert.lowerBound + roundingMargin
        if (!gap.isFinite()) return BnbPropagationOutcome.Consistent()
        if (gap < -rcFixingTolerance) return BnbPropagationOutcome.Infeasible()
        val safeGap = maxOf(0.0, gap)
        val n = minOf(workingModel.n, relaxation.colVarId.size)
        var fixedAny = false
        val savedLevel = session.decisionLevel
        for (col in 0 until n) {
            // An interrupted pin leaves an unfinished domain mutation, which admits no further pin.
            if (session.fixpointCancelled) break
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0 || workingModel.fixed(col)) continue
            val rc = cert.reducedCost(col)
            if (!rc.isFinite() || abs(rc) <= rcFixingTolerance) continue
            val moveLimit = safeGap / abs(rc)
            if (!moveLimit.isFinite()) continue
            val intMove = floor(moveLimit.nextUp() + rcFixingSafety).toLong()
            if (intMove < 0L) continue
            when (applyReducedCostColumn(workingModel, col, v, rc, intMove)) {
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
        if (session.fixpointCancelled) {
            session.popToLevel(savedLevel)
            return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }
        if (!fixedAny) return BnbPropagationOutcome.Consistent()
        return commitReducedCostFixings(node, cutoff, savedLevel, stop)
    }

    // Returns 1 if a tighter bound was pinned, 0 if unchanged, or -1 if the reduced-cost bound conflicts.
    private fun applyReducedCostColumn(
        workingModel: LpModel,
        col: Int,
        v: Int,
        rc: Double,
        intMove: Long,
    ): Int {
        val bounds = workingModel.exactBounds(col)
        val shift = workingModel.exactShift(col)
        if (rc > 0.0) {
            val lowerSide = bounds.lower ?: return 0
            val endpoint = ExactLpNumber.of(shift + lowerSide.number.value).exactLong() ?: return 0
            val newMax = if (endpoint > Long.MAX_VALUE - intMove) Long.MAX_VALUE else endpoint + intMove
            if (relaxation.colIsBool[col]) {
                val cur = session.boolValue(v)
                if (newMax < 0L || (newMax == 0L && cur == true)) return -1
                if (newMax != 0L || cur != null) return 0
                return if (session.pinBool(v, false) is PropagationResult.Unsat) -1 else 1
            }
            val dom = session.intDomain(v)
            if (newMax < dom.min) return -1
            if (newMax >= dom.max) return 0
            return if (session.pinIntAtMost(v, newMax) is PropagationResult.Unsat) -1 else 1
        }
        val upperSide = bounds.upper ?: return 0
        val endpoint = ExactLpNumber.of(shift + upperSide.number.value).exactLong() ?: return 0
        val newMin = if (endpoint < Long.MIN_VALUE + intMove) Long.MIN_VALUE else endpoint - intMove
        if (relaxation.colIsBool[col]) {
            val cur = session.boolValue(v)
            if (newMin > 1L || (newMin == 1L && cur == false)) return -1
            if (newMin != 1L || cur != null) return 0
            return if (session.pinBool(v, true) is PropagationResult.Unsat) -1 else 1
        }
        val dom = session.intDomain(v)
        if (newMin > dom.max) return -1
        if (newMin <= dom.min) return 0
        return if (session.pinIntAtLeast(v, newMin) is PropagationResult.Unsat) -1 else 1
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
            if (newRows.isNotEmpty()) {
                for (index in newRows) {
                    isBinding[index] = true
                    bindingRows.add(index)
                }
                if (!cpNodeBindingRows.isEmpty()) {
                    cpNodeBindingRows[cpNodeBindingRows.size - 1] = bindingRows.size
                }
                if (node.depth == 0) rootBindingRowCount = bindingRows.size
            }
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
            return checkFixedLeaf(stop)
        }

        // Propagation or reduced-cost fixing may already have fixed every discrete variable in session,
        // even when the pre-fixing LP primal vector still has fractional entries.
        if (allDiscreteFixed()) {
            return checkFixedLeaf(if (hasReals) stop else params.cancellation, result)
        }

        val allLpDiscreteIntegral = isLpDiscreteIntegral(result.primal)
        if (allLpDiscreteIntegral) {
            val verifyStop = if (hasReals) stop else params.cancellation
            when (val outcome = tryVerifyRoundedPoint(result, verifyStop)) {
                is LeafOutcome.Feasible -> {
                    val fixedLeaf = allDiscreteFixed() && outcome.optimalCompletion
                    val numLpOptimal = numericalMode && outcome.optimalCompletion && result.objective.isFinite() &&
                        outcome.check.objective <= result.objective + objectiveClosureTolerance
                    return outcome.check.copy(canCloseLeaf = isSatisfactionComplete() || fixedLeaf || numLpOptimal)
                }
                LeafOutcome.Paused -> return BnbIncumbentCheck.Paused
                is LeafOutcome.Indeterminate -> return BnbIncumbentCheck.Indeterminate(outcome.reason)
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
        val bools = BooleanArray(problem.numBoolVars) { session.boolValue(it) ?: return null }
        val ints = LongArray(problem.numIntVars) {
            val d = session.intDomain(it)
            if (!d.isFixed) return null
            d.min
        }
        val discrete = Sample(bools, ints)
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
        val exactObj = (params.toleranceCheck as? FiniteSourceAcceptance)?.objective?.invoke(sample)
            ?: if (!numericalMode && integralObjective) exactIntegralObjective(obj, sample) else null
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
        stop: ExecutionControl,
        nodeLp: BnbNodeLpResult.Optimal? = null,
    ): BnbIncumbentCheck =
        when (val outcome = completeAndScoreSample(stop, nodeLp)) {
            is LeafOutcome.Feasible -> outcome.check.copy(canCloseLeaf = outcome.optimalCompletion)
            LeafOutcome.Infeasible -> BnbIncumbentCheck.Infeasible
            LeafOutcome.Paused -> BnbIncumbentCheck.Paused
            is LeafOutcome.Indeterminate -> BnbIncumbentCheck.Indeterminate(outcome.reason)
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

        fun adopt(candidate: BnbIncumbentCheck.Feasible?) {
            if (candidate != null && (best == null || candidate.objective < checkNotNull(best).objective)) {
                best = candidate
            }
        }

        if (guide != null && !stop()) {
            adopt(tryGuidedCrossover(result.primal, guide, stop))
            if (best != null && isSatisfactionComplete()) return best
        }

        val needsDive = best == null || (standingCutoff.isFinite() && checkNotNull(best).objective >= standingCutoff)
        val runRens = needsDive && !stop() &&
            (node.depth == 0 || rensAttempts++ % primalTuning.rensCadence == 0L)
        if (runRens) {
            adopt(tryLpRens(result, guide, minOf(best?.objective ?: Double.POSITIVE_INFINITY, standingCutoff), stop))
            if (best != null && isSatisfactionComplete()) return best
        }

        val stillNeedsDive = best == null ||
            (standingCutoff.isFinite() && checkNotNull(best).objective >= standingCutoff)
        val runDive = stillNeedsDive && !stop() &&
            (node.depth == 0 || divingAttempts++ % primalTuning.divingCadence == 0L)
        if (runDive) {
            adopt(tryLpDiving(result, guide, stop))
            if (best != null && isSatisfactionComplete()) return best
        }

        if (!isSatisfactionComplete()) {
            val rinsGuide = best?.witness as? Sample ?: guide
            val rinsCutoff = minOf(best?.objective ?: Double.POSITIVE_INFINITY, standingCutoff)
            val runRins = rinsGuide != null && !stop() &&
                (node.depth == 0 || rinsAttempts++ % primalTuning.rinsCadence == 0L)
            val beforeRins = best
            if (runRins) {
                adopt(tryLpRins(result, checkNotNull(rinsGuide), rinsCutoff, stop))
            }
            val lbGuide = best?.witness as? Sample ?: guide
            val lbCutoff = minOf(best?.objective ?: Double.POSITIVE_INFINITY, standingCutoff)
            val runLb = lbGuide != null && best === beforeRins && !stop() &&
                (localBranchingAttempts++ % primalTuning.localBranchingCadence == 0L)
            if (runLb) {
                adopt(tryLocalBranching(result, checkNotNull(lbGuide), lbCutoff, stop))
            }
        }

        val runPump = best == null && guide == null && !stop() && (
            (node.depth == 0 && !rootPumpAttempted) ||
                (node.depth > 0 && ++pumpAttempts % primalTuning.pumpPeriodicCadence == 0L)
            )
        if (runPump) {
            if (node.depth == 0) rootPumpAttempted = true
            adopt(tryRootFeasibilityPump(result.primal, stop))
        }
        return best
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
    ): BnbIncumbentCheck.Feasible? {
        val savedLevel = session.decisionLevel
        return try {
            session.withProbeInvocation(stop) {
                val leaf = pinGuidedCrossover(problem, session, relaxation, primal, guide, stop)
                if (leaf == null || stop() || session.fixpointCancelled || session.probeCancelled) {
                    null
                } else {
                    (completeAndScoreSample(stop) as? LeafOutcome.Feasible)?.check
                }
            }
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun trySingleRounding(
        primal: DoubleArray,
        mode: LpRoundingMode,
        guide: Sample?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val savedLevel = session.decisionLevel
        return try {
            session.withProbeInvocation(stop) {
                val leaf = pinTowardLp(
                    problem = problem,
                    session = session,
                    relaxation = relaxation,
                    rounding = mode,
                    guide = guide,
                    integralityTolerance = integralityTolerance,
                ) { col -> primal.getOrNull(col)?.takeIf { it.isFinite() } }
                if (leaf == null || stop() || session.fixpointCancelled || session.probeCancelled) {
                    null
                } else {
                    (completeAndScoreSample(stop) as? LeafOutcome.Feasible)?.check
                }
            }
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun tryLpDiving(
        result: BnbNodeLpResult.Optimal,
        guide: Sample?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (stop() || primalTuning.divingMaxSteps <= 0) return null
        val savedLevel = session.decisionLevel
        return try {
            session.withProbeInvocation(stop) {
                driver.withPrimalScope(result.basis, stop) { lpScope ->
                    runLpDiving(
                        problem = problem,
                        session = session,
                        relaxation = relaxation,
                        initialPrimal = result.primal,
                        guide = guide,
                        integralityTolerance = integralityTolerance,
                        maxSteps = primalTuning.divingMaxSteps,
                        stepIterations = primalTuning.divingStepIterations,
                        stop = stop,
                        resolveLp = { iterLimit, stepStop ->
                            lpScope.assertBoundsAndSolve(
                                collectTightenedCpBounds(),
                                probeSideWorkLimit,
                                iterLimit,
                                stepStop,
                            )
                        },
                        completeLeaf = { leafStop ->
                            (completeAndScoreSample(leafStop) as? LeafOutcome.Feasible)?.check
                        },
                    )
                }
            }
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun tryLpRins(
        result: BnbNodeLpResult.Optimal,
        guide: Sample,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (stop()) return null
        val savedLevel = session.decisionLevel
        return try {
            session.withProbeInvocation(stop) {
                driver.withPrimalScope(result.basis, stop) { lpScope ->
                    runLpRins(
                        problem = problem,
                        session = session,
                        relaxation = relaxation,
                        primal = result.primal,
                        guide = guide,
                        cutoff = cutoff,
                        objectiveConstant = objectiveConstant,
                        objectiveClosureTolerance = objectiveClosureTolerance,
                        agreementTolerance = rinsTolerance,
                        integralityTolerance = integralityTolerance,
                        tuning = primalTuning,
                        stop = stop,
                        resolveLp = { iterLimit, stepStop ->
                            lpScope.assertBoundsAndSolve(
                                collectTightenedCpBounds(),
                                probeSideWorkLimit,
                                iterLimit,
                                stepStop,
                            )
                        },
                        completeLeaf = { leafStop ->
                            (completeAndScoreSample(leafStop) as? LeafOutcome.Feasible)?.check
                        },
                    )
                }
            }
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun tryLpRens(
        result: BnbNodeLpResult.Optimal,
        guide: Sample?,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (stop()) return null
        val savedLevel = session.decisionLevel
        return try {
            session.withProbeInvocation(stop) {
                driver.withPrimalScope(result.basis, stop) { lpScope ->
                    runLpRens(
                        problem = problem,
                        session = session,
                        relaxation = relaxation,
                        primal = result.primal,
                        guide = guide,
                        cutoff = cutoff,
                        objectiveConstant = objectiveConstant,
                        objectiveClosureTolerance = objectiveClosureTolerance,
                        integralityTolerance = integralityTolerance,
                        tuning = primalTuning,
                        stop = stop,
                        resolveLp = { iterLimit, stepStop ->
                            lpScope.assertBoundsAndSolve(
                                collectTightenedCpBounds(),
                                probeSideWorkLimit,
                                iterLimit,
                                stepStop,
                            )
                        },
                        completeLeaf = { leafStop ->
                            (completeAndScoreSample(leafStop) as? LeafOutcome.Feasible)?.check
                        },
                    )
                }
            }
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun tryLocalBranching(
        result: BnbNodeLpResult.Optimal,
        guide: Sample,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (stop()) return null
        val savedLevel = session.decisionLevel
        return try {
            session.withProbeInvocation(stop) {
                driver.withPrimalScope(result.basis, stop) { lpScope ->
                    runLocalBranching(
                        problem = problem,
                        session = session,
                        relaxation = relaxation,
                        guide = guide,
                        cutoff = cutoff,
                        objectiveConstant = objectiveConstant,
                        objectiveClosureTolerance = objectiveClosureTolerance,
                        integralityTolerance = integralityTolerance,
                        tuning = primalTuning,
                        rowId = takeCutRowId(),
                        stop = stop,
                        resolveWithRow = { row, iterLimit, stepStop ->
                            lpScope.appendRowAndSolve(
                                row,
                                collectTightenedCpBounds(),
                                probeSideWorkLimit,
                                iterLimit,
                                stepStop,
                            )
                        },
                        resolveLp = { iterLimit, stepStop ->
                            lpScope.assertBoundsAndSolve(
                                collectTightenedCpBounds(),
                                probeSideWorkLimit,
                                iterLimit,
                                stepStop,
                            )
                        },
                        completeLeaf = { leafStop ->
                            (completeAndScoreSample(leafStop) as? LeafOutcome.Feasible)?.check
                        },
                    )
                }
            }
        } finally {
            session.popToLevel(savedLevel)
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
        val cols = IntArray(baseModel.n) { it }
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
            solveDistanceLp = { distance, stepStop ->
                solvePumpDistanceLp(baseModel, cols, distance, stepStop)
            },
            tryPinAndAccept = { rel, intTarget, boolTarget, stepStop ->
                val savedLevel = session.decisionLevel
                try {
                    session.withProbeInvocation(stepStop) {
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
                            else -> {
                                val feasible = (completeAndScoreSample(stepStop) as? LeafOutcome.Feasible)?.check
                                if (feasible != null) {
                                    PumpPinOutcome.Accepted(feasible)
                                } else {
                                    PumpPinOutcome.Continue
                                }
                            }
                        }
                    }
                } finally {
                    session.popToLevel(savedLevel)
                }
            },
        )
    }

    private fun solvePumpDistanceLp(
        baseModel: LpModel,
        cols: IntArray,
        distance: LinearObjective,
        stop: ExecutionControl,
    ): Pair<LpRelaxation, DoubleArray>? {
        if (stop()) return null
        val coeffs = LongArray(baseModel.n) { col ->
            val v = baseRelaxation.colVarId[col]
            when {
                v < 0 || baseRelaxation.colRealId[col] >= 0 -> 0L
                baseRelaxation.colIsBool[col] && baseRelaxation.boolColOf[v] == col ->
                    distance.boolWeightValues.getOrElse(v) { 0L }
                !baseRelaxation.colIsBool[col] && baseRelaxation.intColOf[v] == col ->
                    distance.intCoefficientValues.getOrElse(v) { 0L }
                else -> 0L
            }
        }
        val rebound = try {
            baseModel.withRowObjective(cols, coeffs)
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
        if (params.toleranceCheck?.invoke(candidate) != true) return null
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
        val bools = BooleanArray(problem.numBoolVars) { session.boolValue(it) ?: return LeafOutcome.Infeasible }
        val ints = LongArray(problem.numIntVars) {
            val d = session.intDomain(it)
            if (!d.isFixed) return LeafOutcome.Infeasible
            d.min
        }
        var sample = Sample(bools, ints)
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
        val exactObj = (params.toleranceCheck as? FiniteSourceAcceptance)?.objective?.invoke(sample)
            ?: if (!numericalMode && integralObjective) exactIntegralObjective(obj, sample) else null
        val objDouble = exactObj?.toDouble() ?: obj.evaluate(sample)
        if (!objDouble.isFinite()) return LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
        return LeafOutcome.Feasible(BnbIncumbentCheck.Feasible(objDouble, exactObj, sample), optimalCompletion)
    }

    private fun exactIntegralObjective(obj: LinearObjective, sample: Sample): BigFraction {
        var total = BigFraction.ofLong(obj.constant)
        val bw = obj.boolWeightValues
        for (i in bw.indices) {
            if (i < sample.bools.size && sample.bools[i] && bw[i] != 0L) {
                total += BigFraction.ofLong(bw[i])
            }
        }
        val ic = obj.intCoefficientValues
        for (i in ic.indices) {
            if (i < sample.ints.size && ic[i] != 0L && sample.ints[i] != 0L) {
                total += BigFraction.ofLong(ic[i]) * BigFraction.ofLong(sample.ints[i])
            }
        }
        return total
    }

    private fun allDiscreteFixed(): Boolean {
        for (b in 0 until problem.numBoolVars) {
            if (session.boolValue(b) == null) return false
        }
        for (i in 0 until problem.numIntVars) {
            if (!session.intDomain(i).isFixed) return false
        }
        return true
    }

    private fun boolBranch(id: Int, preferred: Boolean): BnbBranch {
        val col = relaxation.boolColOf[id]
        val children = listOf(false, true).map { value ->
            BnbBranchChild(
                boundChanges = if (col < 0) emptyList()
                else listOf(BnbBoundChange(col, upper = !value, ExactLpNumber.of(if (value) 1L else 0L))),
                adapterState = CpBranchAction.BoolPin(id, value),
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
                        adapterState = if (upper) CpBranchAction.IntAtMost(i, bound)
                        else CpBranchAction.IntAtLeast(i, bound),
                        preferred = upper,
                    )
                }
                return BnbBranch(listOf(child(upper = true), child(upper = false)), BnbBranchSource.ADAPTER, col)
            }
        }
        return null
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
    ): List<BnbBranchChild> = integerBranchChildren(
        column = column,
        floorValue = floorValue,
        fraction = value - floor(value),
        preferUpper = preferUpper,
        downEstimate = downEstimate,
        upEstimate = upEstimate,
    )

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
        if (plan.impliedBoundCuts) add(ImpliedBoundSeparator(maxCandidates = lpTuning.cut.maxImpliedBoundCandidates))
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

    private sealed interface CpBranchAction {
        data class BoolPin(val varId: Int, val value: Boolean) : CpBranchAction
        data class IntAtMost(val varId: Int, val bound: Long) : CpBranchAction
        data class IntAtLeast(val varId: Int, val bound: Long) : CpBranchAction
    }

    internal sealed interface OpenOutcome {
        data class Ready(val adapter: FiniteBnbAdapter) : OpenOutcome
        data object Infeasible : OpenOutcome
        data class ExhaustedByExternalCutoff(val cutoff: Double) : OpenOutcome
        data object Unsupported : OpenOutcome
    }

    companion object {
        // Attempt to open a `FiniteBnbAdapter` for `problem` + `objective`. Distinguishes proven root
        // infeasibility from models whose LP relaxation cannot be emitted.
        @Suppress("LongParameterList")
        fun open(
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
        ): OpenOutcome {
            if (params.componentFactory != null ||
                problem.requiresRealCompletionSearch() ||
                problem.statesRealChoices()
            ) {
                return OpenOutcome.Unsupported
            }
            val plan = LpAutoConfig.resolve(problem, lpConfig, params.lpPlan, objective, lpTuning)
            if (!plan.bounding) return OpenOutcome.Unsupported
            val session = PropagationSession(problem, stop)
            fun decline(outcome: OpenOutcome): OpenOutcome {
                if (outcome != OpenOutcome.Unsupported) {
                    params.variableSelector.onSessionCreated(session)
                }
                session.releaseRetainedState()
                return outcome
            }
            if (session.isUnsatAtRoot || session.seed(params.assumptions) is PropagationResult.Unsat) {
                return decline(OpenOutcome.Infeasible)
            }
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
                return decline(
                    if (rootUnsat && ext.isFinite()) OpenOutcome.ExhaustedByExternalCutoff(ext)
                    else OpenOutcome.Infeasible,
                )
            }
            if (!hasAssumptions && session.decisionLevel == 0) {
                publishGlobalVarBounds(problem, session, params, lastPublishedLo, lastPublishedHi)
            }
            val relaxer = CpToLpRelaxation(
                problem = problem,
                objective = objective,
                elementHull = plan.element,
                tableHull = plan.table,
                cumulative = plan.cumulative,
                diffn = plan.diffn,
                cumulativeTimeIndexed = plan.cumulativeTimeIndexed,
                nValueHull = plan.nValue,
                regularHull = plan.regular,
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
            val relaxation = try {
                relaxer.build(session, cancellation = stop)
            } catch (_: Throwable) {
                return decline(OpenOutcome.Unsupported)
            }
            if (relaxation.model.n == 0 || relaxation.model.m == 0) return decline(OpenOutcome.Unsupported)
            val exactModel = relaxation.model.authoritativeModel() ?: return decline(OpenOutcome.Unsupported)
            val conditionalRows = BnbConditionalRows.of(problem, relaxation, stop)
                ?: return decline(OpenOutcome.Unsupported)
            val pricing = LpPricingOptions()
            val scopedSolver = LpScopedSolver(
                initial = LpExactState(exactModel),
                cancellation = stop,
                context = solveContext,
                pricing = pricing,
            )
            val driver = BnbNodeLpDriver(scopedSolver, tuning)
            val createLeafSolver: (() -> LeafRealSolver)? = if (problem.numRealVars > 0) {
                { LeafRealSolver(problem, objective, sink.lp, solveContext, pricing) }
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
            return OpenOutcome.Ready(adapter)
        }

        private inline fun timed(params: BacktrackParams, channel: SharingChannel, block: () -> Unit) {
            val timer = params.sharingTimer ?: return block()
            val start = TimeSource.Monotonic.markNow()
            block()
            timer(channel, start.elapsedNow().inWholeNanoseconds)
        }

        private fun importGlobalVarBounds(
            problem: BakedProblem,
            session: PropagationSession,
            params: BacktrackParams,
            lastPublishedLo: LongArray,
            lastPublishedHi: LongArray,
            onUnsat: () -> Unit,
        ): Boolean {
            val lower = params.globalVarLowerSupplier ?: return false
            val upper = params.globalVarUpperSupplier ?: return false
            if (session.decisionLevel != 0) return false
            var tightened = false
            timed(params, SharingChannel.Bounds) {
                val used = params.globalVarImportSink
                for (v in 0 until problem.numIntVars) {
                    if (session.fixpointCancelled) break
                    val lo = lower(v)
                    if (lo != Long.MIN_VALUE && lo > session.intDomain(v).min) {
                        lastPublishedLo[v] = maxOf(lastPublishedLo[v], lo)
                        val res = session.implyIntAtLeast(v, lo)
                        used?.invoke(v, true)
                        tightened = true
                        if (res is PropagationResult.Unsat) {
                            onUnsat()
                            return@timed
                        }
                        if (session.fixpointCancelled) break
                    }
                    val hi = upper(v)
                    if (hi != Long.MAX_VALUE && hi < session.intDomain(v).max) {
                        lastPublishedHi[v] = minOf(lastPublishedHi[v], hi)
                        val res = session.implyIntAtMost(v, hi)
                        used?.invoke(v, false)
                        tightened = true
                        if (res is PropagationResult.Unsat) {
                            onUnsat()
                            return@timed
                        }
                    }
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
            timed(params, SharingChannel.Bounds) {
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
